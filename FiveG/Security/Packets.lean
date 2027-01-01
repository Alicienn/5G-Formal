import FiveG.Security.Events
import FiveG.Ngap.Events

/-! What more the packets tell of security: the protection of a NAS message, seen in its security header, and the security that four NGAP messages carry.
The rules on 33.501 6.4 to 6.9 read a course of events with `onProtectedOccasion`, which adds these occasions to those of `onOccasion` (`FiveG/Security/Events.lean`). An occasion told by a packet touches nothing that is under way. -/
namespace FiveG.Security
open FiveG.NrRlc (Octets)
open FiveG.Nas (octetAt)

/-- What the sender of this NAS message does, as far as the message and its security header show it. `sent`: the octets as they were sent, `plain`: the message in the clear. The second octet of `sent` is the security header type (24.501 9.3.1): 0 for none, 1 and 3 for integrity protection, 2 and 4 for integrity protection and ciphering.
* SECURITY MODE COMMAND: its protection, the algorithms, the ngKSI and the capabilities that it gives back.
* SECURITY MODE COMPLETE: its protection. REGISTRATION REQUEST: whether it is ciphered as a whole.
* REGISTRATION ACCEPT, SERVICE ACCEPT: the protection of an answer to an initial NAS message; both suppose that NAS security is established.
* UL and DL NAS TRANSPORT with an SMS (payload container type 2): its protection; both suppose that NAS security is active.
A protected message whose content in the clear is not known tells nothing. -/
def toldByProtection (number : Nat) (sent plain : Octets) : List Occurrence :=
  let header := octetAt sent 1 % 16; let whole := [1, 2, 3, 4].contains header; let ciphered := [2, 4].contains header
  let piece (role occasion : String) (facts deeds : List (String × Bool)) : List Occurrence := [{ number := number, roles := [role], occasion := occasion, facts := facts, deeds := deeds.map fun (d, b) => (number, d, b) }]
  let answer := piece "AMF" "answers an initial NAS message" [("NAS security is established with the UE", true)] [("sends its response", true), ("ciphers the response", ciphered), ("protects the integrity of the response", whole)]
  let sms (role : String) := if octetAt plain 3 % 16 != 2 then [] else piece role "sends an SMS in a NAS TRANSPORT message" [("NAS security is active between the UE and the AMF", true)]
    [("ciphers the message with the NAS security context", ciphered), ("protects the integrity of the message with the NAS security context", whole)]
  if header != 0 && sent == plain then [] else match Nas.Message.type plain with
  | some 0x5d => piece "AMF" "sends a NAS SECURITY MODE COMMAND" [] [("gives the replayed UE security capabilities", octetAt plain 5 ≥ 2), ("gives the selected NAS algorithms", plain.length > 3), ("gives the ngKSI", octetAt plain 4 % 8 != 7), ("protects the integrity of the command", whole), ("ciphers the command", ciphered)]
  | some 0x5e => piece "UE" "accepts a NAS SECURITY MODE COMMAND" [] [("sends a NAS SECURITY MODE COMPLETE", true), ("ciphers the NAS SECURITY MODE COMPLETE", ciphered), ("protects the integrity of the NAS SECURITY MODE COMPLETE", whole)]
  | some 0x41 => piece "UE" "sends a REGISTRATION REQUEST" [] [("ciphers the REGISTRATION REQUEST", ciphered)]
  | some 0x42 | some 0x4e => answer
  | some 0x67 => sms "UE"
  | some 0x68 => sms "AMF"
  | _ => []

/-- What the sender of this NGAP message gives in it. `data`: the number of the UE, then the message, as `FiveG/Ngap/Events.lean` writes them. An IE that is absent tells that it is not given. -/
def toldByNgap (number : Nat) (data : Octets) : List Occurrence :=
  match (Ngap.getNat data).bind fun (_, o) => Ngap.Message.ofOctets o with
  | none => []
  | some m =>
    let gives (ie : String) : Bool := m.ies.any (·.name == ie)
    let piece (role occasion : String) (deeds : List (String × Bool)) : List Occurrence := [{ number := number, roles := [role], occasion := occasion, deeds := deeds.map fun (d, b) => (number, d, b) }]
    if m.name == "INITIAL CONTEXT SETUP REQUEST" then piece "AMF" "has an AS security context established for a UE in an NG-RAN node" [("sends the UE 5G security capabilities to the node", gives "UE Security Capabilities")]
    else if m.name == "HANDOVER REQUEST" then piece "AMF" "sends a NGAP HANDOVER REQUEST" [("gives the UE 5G security capabilities", gives "UE Security Capabilities")]
    else if m.name == "PATH SWITCH REQUEST" then piece "NG-RAN" "sends a NGAP PATH SWITCH REQUEST" [("gives the UE 5G security capabilities", gives "UE Security Capabilities")]
    else if m.name == "PATH SWITCH REQUEST ACKNOWLEDGE" then piece "AMF" "answers a NGAP PATH SWITCH REQUEST" [("gives a {NH, NCC} pair in the acknowledgement", gives "Security Context")]
    else []

/-- The occasions that the packets alone tell, by the protection of a NAS message or by an NGAP message. -/
def packetOccurrences (es : List Event) : List Occurrence := es.flatMap fun e => match e with
  | .packet p =>
    if p.proto == "nas-5gs" || p.proto == "nas-5gs-n3gpp" then toldByProtection p.number p.data (p.plain.getD p.data)
    else if p.proto == "ngap-ies" then toldByNgap p.number p.data else []
  | _ => []

/-- The situations of this occasion, as `onOccasion` has them, and those that the packets alone tell. -/
def onProtectedOccasion (occasion : String) (cases : List SecurityCase) (es : List Event) : List (Nat × SecurityStep occasion) :=
  let deeds := (cases.flatMap (·.deeds)).eraseDups
  onOccasion occasion cases es ++ (packetOccurrences es).flatMap fun p => if p.occasion != occasion then [] else
    p.deeds.filterMap fun (n, d, b) => if deeds.contains d then some (n, { roles := p.roles, facts := p.facts, deed := d, done := b }) else none

end FiveG.Security
