import FiveG.Gtpu.Transport

/-! What single clauses of 29.281, 38.414 and 38.415 ask besides, found when their rules were read again: IP routing of inner packets, GTP-U over NG-U, the use of the two transfer procedures, and the place of the padding. The acts are of a vocabulary of their own; they change no state: each says by itself all that it is judged on. -/
namespace FiveG.Gtpu
open FiveG.NrRlc (Octets octets)

/-! ## What a node says -/

/-- What can come at the end of a frame of the PDU Session user plane protocol: a future extension, padding.
From: 38.415 5.5.3.5 -/
inductive TailPiece where
  | futureExtension
  | padding
deriving DecidableEq
instance : Packs TailPiece := packsIn [.futureExtension, .padding] .futureExtension

/-- What a node says that it did.
From: 29.281 4.2.3, 38.414 5.2, 38.415 5.4.1.1, 38.415 5.4.2.1, 38.415 5.5.3.5 -/
inductive TunnelNote where
  /-- A core network tunnel endpoint handles an inner IP packet and could perform an IP routing function on it, such as a choice of route or a change of its header. `stated`: 29.281 itself asks for this function; `performed`: the endpoint performs it. -/
  | meetsAnInnerPacket (stated : Bool) (performed : Bool)
  /-- The node sends user plane data over NG-U towards the 5GC. `payload`: what is in the UDP datagram. -/
  | carriesOverNgU (payload : Octets)
  /-- A PDU Session user plane protocol instance has packets of its PDU session to transfer over its interface instance. `uplink`: the UL procedure is the one for this direction, otherwise the DL one; `invoked`: it invokes the Transfer of PDU Session Information for them. -/
  | hasPacketsOfASession (uplink : Bool) (invoked : Bool)
  /-- The node ends a PDU Session user plane protocol frame. `pieces`: what comes after the last field that the figure shows, in the order of sending. -/
  | endsItsFrame (pieces : List TailPiece)
deriving DecidableEq
instance : Said TunnelNote where
  words
    | .meetsAnInnerPacket .. => "User plane protocols: could route an inner packet"
    | .carriesOverNgU .. => "User plane protocols: carries user data over NG-U"
    | .hasPacketsOfASession .. => "User plane protocols: has packets of a PDU session"
    | .endsItsFrame .. => "User plane protocols: ends its frame"
  data
    | .meetsAnInnerPacket a0 a1 => join [pack a0, pack a1]
    | .carriesOverNgU a0 => join [pack a0]
    | .hasPacketsOfASession a0 a1 => join [pack a0, pack a1]
    | .endsItsFrame a0 => join [pack a0]
  ofWords w o := let l := partsOf o; match w with
    | "User plane protocols: could route an inner packet" => some (.meetsAnInnerPacket (part l 0) (part l 1))
    | "User plane protocols: carries user data over NG-U" => some (.carriesOverNgU (part l 0))
    | "User plane protocols: has packets of a PDU session" => some (.hasPacketsOfASession (part l 0) (part l 1))
    | "User plane protocols: ends its frame" => some (.endsItsFrame (part l 0))
    | _ => none
/-- What `f` finds in each of these acts, with the number of the event. -/
def observeTunnelNotes {α : Type} (f : TunnelNote → List α) (es : List Event) : List (Nat × α) := es.flatMap fun
  | .inside n _ _ what data => match (Said.ofWords what data : Option TunnelNote) with
    | some a => (f a).map (n, ·)
    | none => []
  | .packet _ => []

/-! ## The rules -/

/-- An IP routing function that a tunnel endpoint could perform on an inner IP packet. `core`: the endpoint is one of the core network, by the kind of node that its configuration gives; the act `TunnelNote.meetsAnInnerPacket` has the two other fields.
From: 29.281 4.2.3 -/
structure InnerRouting where
  core : Bool
  stated : Bool
  performed : Bool
deriving DecidableEq
/-- A core network tunnel endpoint does not need to perform any IP routing function on the inner IP packet, other than those that the text itself states. The endpoints of a RAN do not have this permission from here: this part of the clause is for the core network only. -/
abbrev mayLeaveOutRouting : Rule InnerRouting where
  sources := [⟨"29.281", "4.2.3"⟩]
  strength := .may
  actors := ["GTP-U entity"]
  applies x := x.core = true ∧ x.stated = false
  demands x := x.performed = false
  respected := ⟨true, false, false⟩
  broken := ⟨true, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Each such function that a configured node met, with the last configuration that the node told before. -/
def innerRoutings (es : List Event) : List (Nat × InnerRouting) := (es.foldl (fun (kinds, found) e => match e with
  | .inside n _ node what data => match GtpuAct.ofWords what data, (Said.ofWords what data : Option TunnelNote) with
    | some (.configured c), _ => ((node, c.kind) :: kinds, found)
    | _, some (.meetsAnInnerPacket s p) => match kinds.lookup node with
      | some k => (kinds, (n, (⟨k.inCore, s, p⟩ : InnerRouting)) :: found)
      | none => (kinds, found)
    | _, _ => (kinds, found)
  | .packet _ => (kinds, found)) (([] : List (String × GtpNodeKind)), ([] : List (Nat × InnerRouting)))).2.reverse
def mayLeaveOutRouting.watch : Watch mayLeaveOutRouting where read := innerRoutings

/-- What a node sends in a UDP datagram to carry user plane data over NG-U towards the 5GC.
From: 38.414 5.2 -/
structure NgUserData where
  payload : Octets
deriving DecidableEq
/-- User plane data goes over NG-U towards the 5GC in GTP-U messages: the datagram begins with the header of 29.281, with version 1 and protocol type 1, and has the 8 octets of the mandatory part and as many more as the Length says. -/
abbrev ngUserPlaneIsGtpU : Rule NgUserData where
  sources := [⟨"38.414", "5.2"⟩]
  strength := .must
  actors := ["GTP-U entity", "NG-RAN node"]
  applies _ := True
  demands x := 8 ≤ x.payload.length ∧ (x.payload.getD 0 0).toNat / 32 = 1 ∧ (x.payload.getD 0 0).toNat / 16 % 2 = 1 ∧ x.payload.length = 8 + (x.payload.getD 2 0).toNat * 256 + (x.payload.getD 3 0).toNat
  respected := ⟨[0x30, 255, 0, 2, 0, 0, 0, 5, 69, 0]⟩
  broken := ⟨[69, 0, 0, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngUserPlaneIsGtpU.watch : Watch ngUserPlaneIsGtpU where read := observeTunnelNotes fun
  | .carriesOverNgU p => [(⟨p⟩ : NgUserData)]
  | _ => []

/-- A user plane protocol instance has packets of its PDU session to transfer. The fields are those of `TunnelNote.hasPacketsOfASession`.
From: 38.415 5.4.1.1, 38.415 5.4.2.1 -/
structure TransferInvoked where
  uplink : Bool
  invoked : Bool
deriving DecidableEq
/-- The Transfer of DL PDU Session Information may be invoked each time that packets of the PDU session are to be transferred over the interface instance. -/
abbrev downlinkTransferMayBeInvoked : Rule TransferInvoked where
  sources := [⟨"38.415", "5.4.1.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.uplink = false
  demands x := x.invoked = true
  respected := ⟨false, true⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkTransferMayBeInvoked.watch : Watch downlinkTransferMayBeInvoked where read := observeTunnelNotes fun
  | .hasPacketsOfASession u i => [(⟨u, i⟩ : TransferInvoked)]
  | _ => []

/-- The Transfer of UL PDU Session Information may be invoked each time that packets of the PDU session are to be transferred over the interface instance. -/
abbrev uplinkTransferMayBeInvoked : Rule TransferInvoked where
  sources := [⟨"38.415", "5.4.2.1"⟩]
  strength := .may
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := x.uplink = true
  demands x := x.invoked = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkTransferMayBeInvoked.watch : Watch uplinkTransferMayBeInvoked where read := observeTunnelNotes fun
  | .hasPacketsOfASession u i => [(⟨u, i⟩ : TransferInvoked)]
  | _ => []

/-- What comes at the end of a frame, in the order of sending.
From: 38.415 5.5.3.5 -/
structure FrameTail where
  pieces : List TailPiece
deriving DecidableEq
/-- When a frame has a future extension and padding, the padding should come after every future extension. -/
abbrev paddingShouldComeLast : Rule FrameTail where
  sources := [⟨"38.415", "5.5.3.5"⟩]
  strength := .should
  actors := ["GTP-U entity", "NG-RAN node", "UPF"]
  applies x := .futureExtension ∈ x.pieces ∧ .padding ∈ x.pieces
  demands x := .futureExtension ∉ x.pieces.dropWhile (· ≠ .padding)
  respected := ⟨[.futureExtension, .padding]⟩
  broken := ⟨[.padding, .futureExtension]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def paddingShouldComeLast.watch : Watch paddingShouldComeLast where read := observeTunnelNotes fun
  | .endsItsFrame l => [(⟨l⟩ : FrameTail)]
  | _ => []

/-! ## C-TEIDs of a session -/

/-- What a node says that it did, for the rule below. A vocabulary apart from `TunnelNote`, so that the rules on that one keep their meaning.
From: 29.281 4.2.6.2 -/
inductive TunnelDetail where
  /-- The source tunnel endpoint has allocated what one MBMS bearer service or one MBS session needs for its IP multicast transport. `cteids`: the C-TEIDs that it allocated for it. -/
  | hasCteidsForASession (cteids : List Nat)
deriving DecidableEq
instance : Said TunnelDetail where
  words
    | .hasCteidsForASession .. => "User plane protocol detail: has the C-TEIDs of a session"
  data
    | .hasCteidsForASession a0 => join [pack a0]
  ofWords w o := let l := partsOf o; match w with
    | "User plane protocol detail: has the C-TEIDs of a session" => some (.hasCteidsForASession (part l 0))
    | _ => none
/-- The C-TEIDs that the source tunnel endpoint allocated for one MBMS bearer service or one MBS session.
From: 29.281 4.2.6.2 -/
structure CteidsOfASession where
  cteids : List Nat
deriving DecidableEq
/-- An MBMS bearer service or MBS session has one C-TEID, neither none nor several. The text counts the C-TEIDs of a session, and does not say that one C-TEID is for one session only. -/
abbrev sessionHasOneCteid : Rule CteidsOfASession where
  sources := [⟨"29.281", "4.2.6.2"⟩]
  strength := .must
  actors := ["GTP-U entity"]
  applies _ := True
  demands x := x.cteids.length = 1
  respected := ⟨[7]⟩
  broken := ⟨[7, 8]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionHasOneCteid.watch : Watch sessionHasOneCteid where read := fun es => es.flatMap fun
  | .inside n _ _ what data => match (Said.ofWords what data : Option TunnelDetail) with
    | some (.hasCteidsForASession l) => [(n, (⟨l⟩ : CteidsOfASession))]
    | none => []
  | .packet _ => []

/-! ## The subject -/

def tunnelNote (node : String) (a : TunnelNote) (n : Nat) : Event := say n n node a

/-- Each rule meets each of its cases once, and is followed. -/
def tunnelAdditionCourse : List Event := [
  say 0 0 "upf" (GtpuAct.configured { kind := .upf }),
  tunnelNote "upf" (.meetsAnInnerPacket false false) 1, tunnelNote "gnb" (.carriesOverNgU [0x30, 255, 0, 2, 0, 0, 0, 5, 69, 0]) 2,
  tunnelNote "upf" (.hasPacketsOfASession false true) 3, tunnelNote "gnb" (.hasPacketsOfASession true true) 4,
  tunnelNote "upf" (.endsItsFrame [.futureExtension, .futureExtension, .padding]) 5, say 6 6 "mb-upf" (TunnelDetail.hasCteidsForASession [7])]

def tunnelAdditionSubject : Subject where
  title := "GTP-U and the PDU Session user plane protocol: what single clauses ask besides"
  members := [⟨mayLeaveOutRouting.watch⟩, ⟨ngUserPlaneIsGtpU.watch⟩, ⟨downlinkTransferMayBeInvoked.watch⟩, ⟨uplinkTransferMayBeInvoked.watch⟩, ⟨paddingShouldComeLast.watch⟩, ⟨sessionHasOneCteid.watch⟩]
  scenario := tunnelAdditionCourse
  together := Or.inr (by decide +kernel)

-- a RAN node does not have the permission to leave these functions out
example : mayLeaveOutRouting.watch.judge [say 0 0 "gnb" (GtpuAct.configured { kind := .gnb }), tunnelNote "gnb" (.meetsAnInnerPacket false true) 1] = [] := by decide +kernel

/-! ## Pairs -/

theorem downlinkTransfer_uplinkTransfer : Apart downlinkTransferMayBeInvoked uplinkTransferMayBeInvoked := ⟨fun x h k => by simp_all⟩

end FiveG.Gtpu
