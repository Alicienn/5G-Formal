import FiveG.Security.Packets

/-! What the packets tell of the clauses 33.501 6.12 and 6.16, beside what `FiveG/Security/Packets.lean` and `FiveG/Security/Events.lean` read in them: the SUCI in a registration or in the answer to an identification, and the protection of a CONTROL PLANE SERVICE REQUEST with small data. Such an occasion touches nothing that is under way. -/
namespace FiveG.Security
open FiveG.NrRlc (Octets)
open FiveG.Nas (octetAt)

/-- What the UE that sends this NAS message does. `sent`: the octets as they were sent, `plain`: the message in the clear.
* REGISTRATION REQUEST: whether its identity is a SUCI, type 1. The registration type tells an initial registration, 1, from the other types, 4 being the one for emergency services.
* IDENTITY RESPONSE with a SUCI.
* CONTROL PLANE SERVICE REQUEST with a CIoT small data container (IEI 6F): the security header tells whether its integrity is protected. It is sent in idle mode. -/
def toldBySmallClauses (number : Nat) (sent plain : Octets) : List Occurrence :=
  let piece (occasion : String) (facts deeds : List (String × Bool)) : List Occurrence := [{ number := number, roles := ["UE"], occasion := occasion, facts := facts, deeds := deeds.map fun (d, b) => (number, d, b) }]
  let header := octetAt sent 1 % 16; let m : Nas.Message := plain
  let kind (initial response emergency : Bool) : List (String × Bool) := [("it is a Registration Request of type initial registration", initial), ("it is an Identity Response to a request for the permanent identifier", response),
    ("it is a De-Registration Request during an initial registration whose accept with a 5G-GUTI did not come", false), ("it is a Registration Request for emergency services", emergency)]
  if header != 0 && sent == plain then [] else match m.type with
  | some 0x41 => let t := octetAt m 3 % 8; piece "sends a 5G NAS message" (kind (t == 1) false (t == 4)) [("includes a SUCI", octetAt m.entire.identity 0 % 8 == 1)]
  | some 0x5c => if octetAt m 5 % 8 == 1 then piece "sends a 5G NAS message" (kind false true false) [("includes a SUCI", true)] else []
  | some 0x4f => if (m.ie 0x6f).isSome then piece "has small user data or an SMS to send by the Control Plane CIoT 5GS Optimisation" [("it is in CM-CONNECTED mode", false)]
      [("sends a Control Plane Service Request with a container for the data", true), ("protects the integrity of the message with the current 5G NAS security context of the NAS connection", [1, 2, 3, 4].contains header)] else []
  | _ => []

/-- The situations of this occasion, as `onOccasion` has them, and those that these packets tell. -/
def onSeenOccasion (occasion : String) (cases : List SecurityCase) (es : List Event) : List (Nat × SecurityStep occasion) :=
  let deeds := (cases.flatMap (·.deeds)).eraseDups
  onOccasion occasion cases es ++ (es.flatMap fun e => match e with
    | .packet p => if p.proto == "nas-5gs" || p.proto == "nas-5gs-n3gpp" then toldBySmallClauses p.number p.data (p.plain.getD p.data) else []
    | _ => []).flatMap fun p => if p.occasion != occasion then [] else
      p.deeds.filterMap fun (n, d, b) => if deeds.contains d then some (n, { roles := p.roles, facts := p.facts, deed := d, done := b }) else none

/-! A mobility registration update with a SUCI, and a CONTROL PLANE SERVICE REQUEST with two octets of data and integrity protection. -/
example : ((toldBySmallClauses 1 [0x7e, 0, 0x41, 2, 0, 3, 1, 0, 0] [0x7e, 0, 0x41, 2, 0, 3, 1, 0, 0]).map fun p => (p.facts.map (·.2), p.deeds.map (·.2.2))) = [([false, false, false, false], [true])] := by decide +kernel
example : ((toldBySmallClauses 1 [0x7e, 1, 0, 0, 0, 0, 0, 0x7e, 0, 0x4f, 1, 0x6f, 2, 9, 9] [0x7e, 0, 0x4f, 1, 0x6f, 2, 9, 9]).map fun p => p.deeds.map (·.2.2)) = [[true, true]] := by decide +kernel

end FiveG.Security
