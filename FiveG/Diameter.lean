import FiveG.Rule
/-! Diameter messages as bytes. A packet with protocol `diameter` carries one or several whole messages. -/
namespace FiveG.Diameter

/-- An attribute-value pair. `vendor` is there when the V bit is set; `data` is what the length covers, without the padding.
From: none, IETF RFC 6733 clause 4.1 defines it
Also: AVP -/
structure Avp where
  code : Nat
  vendor : Option Nat
  data : List UInt8

/-- A message: its command code, whether it is a request, the identifier that ties an answer to it, and its AVPs.
From: none, IETF RFC 6733 clause 3 defines it
Also: Diameter message
Differs: FiveG.Http.Message, another protocol -/
structure Message where
  command : Nat
  isRequest : Bool
  hopByHop : Nat
  avps : List Avp

/-- The number that these octets write, most significant first. -/
def number (bytes : List UInt8) : Nat := bytes.foldl (fun n b => n * 256 + b.toNat) 0

/-- The value of an AVP of type Unsigned32: four octets, most significant first. `none` for any other size. -/
def Avp.unsigned32 (a : Avp) : Option Nat := if a.data.length = 4 then some (number a.data) else none

/-- The AVPs written one after the other in these bytes. `fuel` bounds the work. Reading stops at what cannot be an AVP. -/
def readAvps : (fuel : Nat) → List UInt8 → List Avp
  | 0, _ => []
  | fuel + 1, bs =>
    let long := number (bs.take 8 |>.drop 5)
    let vendored := ((bs.drop 4).headD 0).toNat ≥ 128
    let head := if vendored then 12 else 8
    if bs.length < head ∨ long < head ∨ bs.length < long then [] else
    ⟨number (bs.take 4), if vendored then some (number (bs.drop 8 |>.take 4)) else none, (bs.take long).drop head⟩ :: readAvps fuel (bs.drop ((long + 3) / 4 * 4))

/-- The AVPs inside an AVP of type Grouped. -/
def Avp.inner (a : Avp) : List Avp := readAvps a.data.length a.data

def readMessages : (fuel : Nat) → List UInt8 → List Message
  | 0, _ => []
  | fuel + 1, bs =>
    let long := number (bs.take 4 |>.drop 1)
    if long < 20 ∨ bs.length < long then [] else
    let own := (bs.take long).drop 20
    ⟨number (bs.drop 5 |>.take 3), ((bs.drop 4).headD 0).toNat ≥ 128, number (bs.drop 12 |>.take 4), readAvps own.length own⟩ :: readMessages fuel (bs.drop long)

/-- A message in a capture: its number, who sent it, to whom.
From: none, a view of the events of a capture
Differs: FiveG.Http.Sent, another protocol -/
structure Sent where
  number : Nat
  src : String
  dst : String
  message : Message

def messages (es : List Event) : List Sent :=
  es.flatMap fun
    | .packet p => if p.proto == "diameter" then let bs := p.plain.getD p.data; (readMessages bs.length bs).map (⟨p.number, p.src, p.dst, ·⟩) else []
    | _ => []

/-- The AVPs of this code and vendor. -/
def pick (code : Nat) (vendor : Option Nat) (l : List Avp) : List Avp := l.filter fun a => a.code == code && a.vendor == vendor

/-- `size` octets that write a number. -/
def octets : (size : Nat) → Nat → List UInt8
  | 0, _ => []
  | size + 1, n => octets size (n / 256) ++ [(n % 256).toUInt8]

/-- The bytes of an AVP with the M bit, for a scenario written by hand. -/
def Avp.write (a : Avp) : List UInt8 :=
  let head := if a.vendor.isSome then 12 else 8
  octets 4 a.code ++ [if a.vendor.isSome then 0xc0 else 0x40] ++ octets 3 (head + a.data.length)
    ++ (match a.vendor with | some v => octets 4 v | none => []) ++ a.data ++ List.replicate ((4 - a.data.length % 4) % 4) 0

/-- A packet with one message of the application `application`, for a scenario written by hand. -/
def write (at_ : Nat) (src dst : String) (application : Nat) (m : Message) : Event :=
  let body := m.avps.flatMap Avp.write
  .packet ⟨at_, at_, "diameter", src, dst, [1] ++ octets 3 (20 + body.length) ++ [if m.isRequest then 0xc0 else 0x40] ++ octets 3 m.command
    ++ octets 4 application ++ octets 4 m.hopByHop ++ octets 4 m.hopByHop ++ body, none⟩

end FiveG.Diameter
