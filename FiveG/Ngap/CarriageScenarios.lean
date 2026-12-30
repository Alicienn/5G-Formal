import FiveG.Ngap.Scenarios
import FiveG.Ngap.ContextScenarios
import FiveG.Ngap.WireRules

/-! Courses of events in which the rules about the code of NGAP (38.413 9.4 and 9.5), about what carries it (38.410, 38.411, 38.412) and about non-3GPP access (29.413) are at work. -/
namespace FiveG.Ngap

/-! ## The code -/

/-- A message on the wire, then the same with its names. -/
def wired (source target name : String) (octets : List UInt8) (ies : List Ie) : List (Nat → Event) := [fun n => onTheWire n n source target octets, msg source target name ies]
/-- A DOWNLINK NAS TRANSPORT with the NAS message 010203, and with the UE Aggregate Maximum Bit Rate if it is asked for. -/
def downlinkOctets : List UInt8 := [0x00, 0x04, 0x40, 0x17, 0x00, 0x00, 0x03, 0x00, 0x0a, 0x00, 0x02, 0x00, 0x46, 0x00, 0x55, 0x00, 0x02, 0x00, 0x05, 0x00, 0x26, 0x00, 0x04, 0x03, 0x01, 0x02, 0x03]
/-- A UE CONTEXT RELEASE REQUEST of the same UE, because it is inactive. -/
def releaseRequestOctets : List UInt8 := [0x00, 0x2a, 0x40, 0x15, 0x00, 0x00, 0x03, 0x00, 0x0a, 0x00, 0x02, 0x00, 0x46, 0x00, 0x55, 0x00, 0x02, 0x00, 0x05, 0x00, 0x0f, 0x40, 0x02, 0x05, 0x00]
/-- An AMF STATUS INDICATION whose only item has an extension: the GUAMI Type, 442. -/
def statusOctets : List UInt8 := [0x00, 0x01, 0x40, 0x16, 0x00, 0x00, 0x01, 0x00, 0x78, 0x00, 0x0f, 0x00, 0x10, 0xf0, 0xbf, 0xa3, 0x69, 0x6f, 0x23, 0x00, 0x00, 0x01, 0xba, 0x40, 0x01, 0x00]

/-- Three messages as they are sent; a reset whose list has one kind of item; a message that is badly constructed; and three features of a vendor. -/
def codeScenario : List Event := inOrder (theNodes [] [] [] ++
  wired "AMF1" "gNB" downlinkNas downlinkOctets (ids ++ [raw "NAS-PDU" [1, 2, 3]]) ++ wired "gNB" "AMF1" releaseRequest releaseRequestOctets (ids ++ [word "Cause" "User inactivity"]) ++ [fun n => onTheWire n n "AMF1" "gNB" statusOctets] ++
  amf [.constructsList "UE-associated Logical NG-connection List" ["UE-associated Logical NG-connection Item", "UE-associated Logical NG-connection Item"], .detects "IE in wrong order" 38, .treatsAs "IE in wrong order" "Abstract Syntax Error", .handlesErrorBy "IE in wrong order" "10.3.6",
    .providesFeature "special feature of an operator or a vendor" true false, .providesFeature "research of a vendor" true false, .providesFeature "basic functionality" false true])

/-! ## What carries NGAP -/

/-- The gNB and its interface 100 with AMF1: first one association, then a second one that AMF1 asks for, on a dynamic port, and a third one that the gNB adds. The UE 1 moves to the second one when the first one is removed. -/
def carriageScenario : List Event := inOrder (theNodes [] [] [] ++
  inNode "gNB" 100 ([.connectedThrough "NG", .hasInterfaces "NG access points" 2, .hasInterfaces "NG-C interfaces" 2, .hasInterfaces "NG-U interfaces" 2, .preventsTechnique "layer 1" "point-to-multipoint" false, .preventsTechnique "data link layer" "Ethernet" false,
    .foresees "performance monitoring", .foresees "alarm status reporting", .foresees "synchronisation source management"] ++ ngSeries.map (.pointFulfils 1 ·) ++ transportOptions.map (.supportsTransport ·) ++
    [.startsAssociation "AMF1" 1 38412, .reservesStreams [(1, 0), (2, 0)] [(1, 1), (1, 2), (2, 1)], .selectsAssociation, .ipTransmission, .carriedOn 1 0]) ++ [msg "gNB" "AMF1" setupNg [num "Global RAN Node ID" 1] [] 100] ++
  inNode "AMF1" 100 [.asksAssociations true, .restrictsAssociation 1 ["UE-associated", "non UE-associated"]] ++
  inNode "gNB" 100 [.startsAssociation "AMF1" 2 50000 true true, .startsAssociation "AMF1" 3 38412 false true, .carriedOn 3 0] ++ [msg "gNB" "AMF1" ranUpdate [num "Global RAN Node ID" 1] [] 100] ++
  inNode "AMF1" 100 [.bindsAssociation 3 (num "Global RAN Node ID" 1)] ++
  -- the UE 1
  ran [.interfaceSelected "NG-C" "NAS Node Selection function", .interfaceSelected "NG-U" "5GC" "AMF", .usesStreams [(1, 1)], .usesStreams [(1, 1)], .carriedOn 2 1] ++ [toAmf uplinkNas [raw "NAS-PDU" [1]]] ++
  amf [.carriedOn 2 1] ++ [toRan downlinkNas [raw "NAS-PDU" [2]]] ++ ran [.freesStream "association removed", .usesStreams [(2, 1)]] ++
  inNode "AMF1" 100 [.asksAssociations false, .carriedOn 2 0 [0, 0, 0, 66] "DTLS", .carriedOn 1 0] ++ [msg "AMF1" "gNB" "OVERLOAD STOP" [] [] 100] ++
  -- redundancy and congestion
  inNode "gNB" 100 [.multiHomed, .sendsInitAgain 2] ++ inNode "AMF1" 100 [.handlesInit 2, .congestionMakes "reduce the signalling traffic at the source", .congestionMakes "prioritise certain messages"])

/-- AMF1 supports one association with the gNB, and no more: it asks for no other. -/
def oneAssociationScenario : List Event := inOrder (theNodes [] [] [] ++ inNode "gNB" 100 [.startsAssociation "AMF1" 1 38412] ++
  inNode "AMF1" 100 [.supportsTransport "SCTP", .supportsTransport "a single SCTP association with each peer", .supportsTransport "several SCTP endpoints with each peer" false, .settled])

/-! ## Non-3GPP access -/

/-- The four nodes of non-3GPP access. -/
def theAccessNodes : List (Nat → Event) := [("n3iwf", "N3IWF"), ("tngf", "TNGF"), ("twif", "TWIF"), ("wagf", "W-AGF")].flatMap fun (n, k) => [fun i => nodeIs i n "NG-RAN node", fun i => nodeAccess i n k]
/-- An act about the meaning of an IE: the first meaning of the list for this message, this IE and this access. -/
def meaningOf (message ie access : String) : String := ((accessMeanings.find? fun c => c.message == message && c.ie == ie && c.access.contains access).map (·.fact)).getD ""
def initialOf (node access location : String) (others : List (String × Ie)) : List (Nat → Event) :=
  let l := [("RRC Establishment Cause", word "RRC Establishment Cause" "mo-Data"), ("Selected PLMN Identity", num "Selected PLMN Identity" 20895)] ++ others
  inNode node 1 (l.map fun (n, _) => .means n (meaningOf initialUe n access)) ++
  [msg node "AMF1" initialUe ([num "RAN UE NGAP ID" 5, raw "NAS-PDU" [1], group "User Location Information" [group location [num "IP Address" 1]]] ++ l.map (·.2))]
def overloadOf (node : String) : List (Nat → Event) := [msg "AMF1" node "OVERLOAD START" [group "AMF Overload Response" [word "Overload Action" "Permit Emergency Sessions and mobile terminated services only"]] [] 100]

/-- The N3IWF sets up its interface; the UE 1 comes by it, gets a context, and passes to AMF2, which is a new AMF for the N3IWF. -/
def n3iwfScenario : List Event := inOrder (theNodes [] [] [] ++ [fun n => nodeIs n "AMF2" "AMF"] ++ theAccessNodes ++
  inNode "n3iwf" 100 [.actsAsRanNode setupNg, .readsUuAs "Y2"] ++ [msg "n3iwf" "AMF1" setupNg [group "Global RAN Node ID" [group "Global N3IWF ID" [num "N3IWF ID" 1]], word "Default Paging DRX" "128"] [] 100] ++ inNode "AMF1" 100 [.ignoresIe ["Default Paging DRX"]] ++
  overloadOf "n3iwf" ++ inNode "n3iwf" 100 [.understands "AMF Overload Response" (meaningOf "OVERLOAD START" "AMF Overload Response" "N3IWF")] ++
  initialOf "n3iwf" "N3IWF" "N3IWF user location information with port number" [("Selected NID", num "Selected NID" 7)] ++ inNode "n3iwf" 1 [.connection 5 70] ++
  amf [.securityKeyIs "KN3IWF"] ++ [msg "AMF1" "n3iwf" contextSetup.request (ids ++ [raw "Security Key" [1], num "Trace Activation" 1, num "UE Aggregate Maximum Bit Rate" 5, num "UE Security Capabilities" 1, num "Mobility Restriction List" 1])] ++
  inNode "n3iwf" 1 [.securityKeyIs "KN3IWF", .ignoresIe ["Trace Activation"] false, .ignoresIe ["UE Aggregate Maximum Bit Rate"] false, .ignoresIe ["UE Security Capabilities"], .ignoresIe ["Mobility Restriction List"]] ++
  [msg "n3iwf" "AMF1" contextSetup.response ids] ++
  [msg "AMF2" "n3iwf" modifyContext [num "AMF UE NGAP ID" 71, num "RAN UE NGAP ID" 5, num "New AMF UE NGAP ID" 71]] ++
  inNode "n3iwf" 1 [.takesOver "identifies the old AMF and the UE" "RAN UE NGAP ID", .takesOver "releases the connection to the old AMF", .takesOver "creates a connection to the new AMF"])

/-- Messages that are not for this access come to the N3IWF: one to reject, one to ignore. -/
def unlistedScenario : List Event := inOrder (theNodes [] [] [] ++ theAccessNodes ++
  [msg "AMF1" "n3iwf" handoverRequest [num "AMF UE NGAP ID" 72] [] 2] ++ inNode "n3iwf" 2 [.reacts "executes functional requests of the message" false] ++
  [msg "n3iwf" "AMF1" "ERROR INDICATION" [group "Criticality Diagnostics" [num "Procedure Code" 13, word "Triggering Message" "initiating message", word "Procedure Criticality" "reject"]] [] 2] ++ inNode "n3iwf" 2 [.settled] ++
  [msg "AMF1" "n3iwf" "PAGING" [num "UE Paging Identity" 1] [] 3] ++ inNode "n3iwf" 3 [.settled])

/-- The W-AGF: the UE 1 is an FN-RG behind it. -/
def wagfScenario : List Event := inOrder (theNodes [] [] [] ++ theAccessNodes ++
  [msg "wagf" "AMF1" setupNg [group "Global RAN Node ID" [group "Global W-AGF ID" [num "W-AGF ID" 1]]] [] 100] ++ inNode "wagf" 100 [.actsAsRanNode setupNg, .readsUuAs "Y2"] ++
  initialOf "wagf" "W-AGF" "W-AGF user location information" [("Authenticated Indication", word "Authenticated Indication" "true"), ("Selected NID", num "Selected NID" 7), ("AUN3 Device Access Information", num "AUN3 Device Access Information" 1)] ++ inNode "wagf" 1 [.connection 5 70] ++
  amf [.securityKeyIs "KWAGF"] ++ [msg "AMF1" "wagf" contextSetup.request (ids ++ [raw "Security Key" [1], num "Trace Activation" 1, num "UE Aggregate Maximum Bit Rate" 5, raw "RG Level Wireline Access Characteristics" [9]])] ++
  inNode "wagf" 1 [.securityKeyIs "KWAGF", .ignoresIe ["Trace Activation"], .ignoresIe ["UE Aggregate Maximum Bit Rate"], .holds (raw "RG Level Wireline Access Characteristics" [9]), .means "W-AGF Identity Information" (meaningOf uplinkNas "W-AGF Identity Information" "W-AGF")] ++
  [msg "wagf" "AMF1" uplinkNas (ids ++ [raw "NAS-PDU" [2], group "User Location Information" [group "W-AGF user location information" [num "Global Line ID" 1]], num "W-AGF Identity Information" 1])])

end FiveG.Ngap
