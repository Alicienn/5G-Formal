import FiveG.Json
/-! HTTP messages, their exchanges, and what a capture tells about the inside of a node.

A packet with protocol `http` carries one whole message, deciphered in `plain` when it was protected, written as HTTP/1.1 writes it:
a first line, header lines, an empty line, the body. A message of HTTP/2 is rewritten so, with `:authority` as `Host`. The body is without transfer coding. -/
namespace FiveG.Http

/-- An absolute URI, cut at its slashes. `https://a.example/x/y` has the authority `a.example` and the path `["x", "y"]`.
From: none, IETF RFC 3986 defines it
Also: URI -/
structure Uri where
  authority : String
  path : List String
  query : Option String := none
deriving DecidableEq

/-- A request. The names of the headers are in lower case.
From: none, IETF RFC 9110 defines it
Also: HTTP request -/
structure Request where
  method : String
  path : List String
  query : Option String := none
  headers : List (String × String) := []
  body : List UInt8 := []

/-- A response. The names of the headers are in lower case.
From: none, IETF RFC 9110 defines it
Also: HTTP response -/
structure Response where
  status : Nat
  headers : List (String × String) := []
  body : List UInt8 := []

/-- The first header of this name, given in lower case. -/
def header (headers : List (String × String)) (name : String) : Option String := (headers.find? fun h => h.1 == name).map (·.2)

def lower (cs : List Char) : List Char := cs.map Char.toLower
def trim (cs : List Char) : List Char := ((cs.dropWhile (· = ' ')).reverse.dropWhile (· = ' ')).reverse

/-- The pieces between the separators. -/
def pieces (sep : Char) : List Char → (piece : List Char) → List String
  | [], piece => [String.ofList piece.reverse]
  | c :: r, piece => if c = sep then String.ofList piece.reverse :: pieces sep r [] else pieces sep r (c :: piece)

/-- The media type of a message, without its parameters: `application/json` for `application/json; charset=utf-8`. -/
def mediaType (headers : List (String × String)) : Option String :=
  (header headers "content-type").map fun v => String.ofList (lower (trim (v.toList.takeWhile (· ≠ ';'))))

/-- What the Content-Length header says. -/
def contentLength (headers : List (String × String)) : Option Nat :=
  (header headers "content-length").bind fun v => decimalNumber (trim v.toList)

/-- The name of the server in the Host header, in lower case, without the port that may follow. -/
def hostName (headers : List (String × String)) : Option String :=
  (header headers "host").map fun v => String.ofList (lower (trim (v.toList.takeWhile (· ≠ ':'))))

/-- Path and query of a target such as `/x/y?z`. -/
def target (cs : List Char) : List String × Option String :=
  let path := cs.takeWhile (· ≠ '?')
  let query := match cs.dropWhile (· ≠ '?') with | _ :: q => some (String.ofList q) | [] => none
  (pieces '/' (match path with | '/' :: r => r | r => r) [], query)

/-- An absolute `http` or `https` URI, `none` for anything else. -/
def Uri.read (s : String) : Option Uri :=
  let after := match s.toList with
    | 'h' :: 't' :: 't' :: 'p' :: 's' :: ':' :: '/' :: '/' :: r => r
    | 'h' :: 't' :: 't' :: 'p' :: ':' :: '/' :: '/' :: r => r
    | _ => []
  let authority := after.takeWhile fun c => c ≠ '/' && c ≠ '?'
  if authority.isEmpty then none else
  let (path, query) := target (after.drop authority.length)
  some ⟨String.ofList (lower authority), path, query⟩

/-- Where a request was sent. -/
def Request.uri (r : Request) : Uri := ⟨String.ofList (lower (((header r.headers "host").getD "").toList)), r.path, r.query⟩

/-- The JSON value in the body, `null` when the body is not JSON. -/
def Request.json (r : Request) : Json := (Json.read r.body).getD .null
def Response.json (r : Response) : Json := (Json.read r.body).getD .null

/-- A message of either kind.
From: none, IETF RFC 9110 defines it
Also: HTTP message -/
inductive Message where
  | request (r : Request)
  | response (r : Response)

/-- The lines before the first empty line, and the body after it. `none` if no empty line comes. -/
def cut : List UInt8 → (line : List UInt8) → (lines : List String) → Option (List String × List UInt8)
  | 13 :: 10 :: r, line, lines => if line.isEmpty then some (lines.reverse, r) else cut r [] (textOf line.reverse :: lines)
  | b :: r, line, lines => cut r (b :: line) lines
  | [], _, _ => none

def headerLine (s : String) : String × String :=
  let cs := s.toList
  (String.ofList (lower (cs.takeWhile (· ≠ ':'))), String.ofList (trim ((cs.dropWhile (· ≠ ':')).drop 1)))

def Message.read (bytes : List UInt8) : Option Message :=
  match cut bytes [] [] with
  | some (first :: lines, body) =>
    let headers := lines.map headerLine
    match pieces ' ' first.toList [] with
    | a :: b :: _ =>
      if a.toList.take 5 = "HTTP/".toList then (decimalNumber b.toList).map fun n => .response ⟨n, headers, body⟩
      else
        let (path, query) := match Uri.read b with | some u => (u.path, u.query) | none => target b.toList
        some (.request ⟨a, path, query, headers, body⟩)
    | _ => none
  | _ => none

/-- A message in a capture: its number, who sent it, to whom.
From: none, a view of the events of a capture -/
structure Sent where
  number : Nat
  src : String
  dst : String
  message : Message

def messages (es : List Event) : List Sent :=
  es.filterMap fun
    | .packet p => if p.proto == "http" then (Message.read (p.plain.getD p.data)).map (⟨p.number, p.src, p.dst, ·⟩) else none
    | _ => none

/-- A request and its final response, each with its number in the capture.
From: none, a view of the events of a capture -/
structure Exchange where
  number : Nat
  client : String
  server : String
  request : Request
  answer : Option (Nat × Response)

/-- The final response to a request: the next message between the two nodes that is not an interim response (1xx), if it is a response of the server. -/
def answerTo (client server : String) : List Sent → Option (Nat × Response)
  | [] => none
  | m :: rest =>
    if (m.src == server && m.dst == client) || (m.src == client && m.dst == server) then
      match m.message with
      | .response r => if m.src == server then (if r.status < 200 then answerTo client server rest else some (m.number, r)) else none
      | .request _ => none
    else answerTo client server rest

def exchangesOf : List Sent → List Exchange
  | [] => []
  | m :: rest => match m.message with
    | .request r => ⟨m.number, m.src, m.dst, r, answerTo m.src m.dst rest⟩ :: exchangesOf rest
    | .response _ => exchangesOf rest

def exchanges (es : List Event) : List Exchange := exchangesOf (messages es)

/-- Something that happened inside a node, told by the capture.
From: none, a view of the events of a capture -/
structure Note where
  number : Nat
  node : String
  what : String
  data : List UInt8

def notes (es : List Event) : List Note :=
  es.filterMap fun | .inside n _ node what data => some ⟨n, node, what, data⟩ | _ => none

/-- What a node noted between two events. -/
def notesBetween (es : List Event) (node : String) (first last : Nat) : List Note :=
  (notes es).filter fun n => n.node == node && first < n.number && n.number < last

/-- The capture tells what happens inside this node. If it does not, that nothing is told proves nothing. -/
def tells (es : List Event) (node : String) : Bool := (notes es).any (·.node == node)

/-- What a client noted just before a request: after its previous request, if any. -/
def notesBefore (es : List Event) (x : Exchange) : List Note :=
  let last := ((exchanges es).filter fun y => y.client == x.client && y.number < x.number).foldl (fun n y => max n y.number) 0
  (notes es).filter fun n => n.node == x.client && last < n.number && n.number < x.number

/-- The data of the last of these notes that says this. -/
def lastData (ns : List Note) (what : String) : Option (List UInt8) := ((ns.filter (·.what == what)).getLast?).map (·.data)

/-- A packet with an HTTP message that holds only ASCII characters, for a scenario written by hand. -/
def write (number : Nat) (src dst head body : String) : Event :=
  .packet ⟨number, number, "http", src, dst, ascii (head ++ "\r\n\r\n" ++ body), none⟩

end FiveG.Http
