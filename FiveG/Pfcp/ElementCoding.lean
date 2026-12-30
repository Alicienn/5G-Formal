import FiveG.Pfcp.ElementLayouts

/-! How a sender writes the information elements of 29.244 clause 8: the format of 8.1.1, the lengths of Table 8.1.2-1, the figures of 8.2, the spare bits, and the values that the text demands, advises or allows, as tables of tests. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 8.1 Format and types -/

/-- The length of the element fits the third and fourth columns of Table 8.1.2-1: exactly the fixed octets for a type of fixed length, at least as many for the others. -/
def lengthFits (x : IeSeen) : Bool := match ieTypeOf x.type with
  | some ⟨_, _, .fixed, _, some k⟩ => x.content.length == k
  | some ⟨_, _, _, _, some k⟩ => k ≤ x.content.length
  | _ => true

/-- An element that is not empty has the length that Table 8.1.2-1 gives for its type: the number of fixed octets if its length is fixed, at least this number if it is variable or extendable. -/
abbrev lengthFollowsTheTypeTable : Rule IeSeen where
  sources := [⟨"29.244", "8.1.2"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.figure = "" ∧ x.content ≠ [] ∧ x.type < 32768
  demands x := lengthFits x = true
  respected := { type := 19, content := [1] }
  broken := { type := 19, content := [1, 0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lengthFollowsTheTypeTable.watch : Watch lengthFollowsTheTypeTable where read := observe elementsSeen

/-- A vendor-specific element, of a type from 32768 on, begins with the Enterprise ID of the vendor, on two octets, and this ID is not 10415. -/
abbrev vendorElementsNameTheirVendor : Rule IeSeen where
  sources := [⟨"29.244", "8.1.1"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.figure = "" ∧ x.content ≠ [] ∧ 32768 ≤ x.type
  demands x := 2 ≤ x.content.length ∧ number (x.content.take 2) ≠ 10415
  respected := { type := 32770, content := [0, 9, 1] }
  broken := { type := 32770, content := [0x28, 0xAF, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vendorElementsNameTheirVendor.watch : Watch vendorElementsNameTheirVendor where read := observe elementsSeen

/-! ## 8.2 Figures -/

/-- An element of 8.2 that is not empty is laid out as its figure shows: each field in its place, with its size, there when what it depends on says so and not otherwise.
For the figures of fields inside an element (the instances of (S)RTP Multiplexed Media Identification Information and the additional PFD contents), the same holds of the content of each field.
Octets after the last field are allowed: they are those that later releases add. -/
abbrev elementsFollowTheirFigure : Rule IeSeen where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.2"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.4"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.6"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.8"⟩, ⟨"29.244", "8.2.9"⟩, ⟨"29.244", "8.2.10"⟩, ⟨"29.244", "8.2.11"⟩, ⟨"29.244", "8.2.12"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.14"⟩, ⟨"29.244", "8.2.15"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.17"⟩, ⟨"29.244", "8.2.18"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.22"⟩, ⟨"29.244", "8.2.23"⟩, ⟨"29.244", "8.2.24"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.27"⟩, ⟨"29.244", "8.2.28"⟩, ⟨"29.244", "8.2.29"⟩, ⟨"29.244", "8.2.30"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.32"⟩, ⟨"29.244", "8.2.33"⟩, ⟨"29.244", "8.2.34"⟩, ⟨"29.244", "8.2.35"⟩, ⟨"29.244", "8.2.36"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.42"⟩, ⟨"29.244", "8.2.43"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.45"⟩, ⟨"29.244", "8.2.46"⟩, ⟨"29.244", "8.2.47"⟩, ⟨"29.244", "8.2.48"⟩, ⟨"29.244", "8.2.49"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.51"⟩, ⟨"29.244", "8.2.52"⟩, ⟨"29.244", "8.2.53"⟩, ⟨"29.244", "8.2.54"⟩, ⟨"29.244", "8.2.55"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.57"⟩, ⟨"29.244", "8.2.58"⟩, ⟨"29.244", "8.2.59"⟩, ⟨"29.244", "8.2.60"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.64"⟩, ⟨"29.244", "8.2.65"⟩, ⟨"29.244", "8.2.66"⟩, ⟨"29.244", "8.2.67"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.70"⟩, ⟨"29.244", "8.2.71"⟩, ⟨"29.244", "8.2.72"⟩, ⟨"29.244", "8.2.73"⟩, ⟨"29.244", "8.2.74"⟩, ⟨"29.244", "8.2.75"⟩]
  strength := .must
  actors := ["sender"]
  applies x := (layoutOf x.type x.figure).isSome = true ∧ x.content ≠ []
  demands x := x.read.isSome = true
  respected := { type := 21, content := [1, 0, 0, 0, 5, 10, 0, 0, 1] }
  broken := { type := 21, content := [3, 0, 0, 0, 5, 10, 0, 0, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsFollowTheirFigure.watch : Watch elementsFollowTheirFigure where read := observe elementsSeen

/-- The figures with spare bits. -/
def spareClauses : List String :=
  ((ieLayouts.filter fun l => l.fields.any fun f => match f.piece with | .bits ps => ps.any (·.1 == "spare") | _ => false).map (·.clause)).foldl (fun l c => if l.contains c then l else l ++ [c]) []

/-- The spare bits of an element are sent as 0. -/
abbrev spareBitsOfElementsAreZero : Rule IeSeen where
  sources := [⟨"29.244", "8.1.2"⟩, ⟨"29.244", "8.2.2"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.24"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.27"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.32"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.43"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.49"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.59"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.64"⟩, ⟨"29.244", "8.2.66"⟩, ⟨"29.244", "8.2.67"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.70"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.read.isSome = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := { type := 20, content := [1] }
  broken := { type := 20, content := [0x11] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spareBitsOfElementsAreZero.watch : Watch spareBitsOfElementsAreZero where read := observe elementsSeen

/-! ## 8.2 Values -/

/-- What the text demands, advises or allows of the values of an element of a type, or of a field with a figure of its own: when `given` holds, `holds` does too.
From: 29.244 8.2.1 -/
structure IeValueRow where
  clause : String
  type : Nat
  figure : String := ""
  given : IeTest := .yes
  holds : IeTest
deriving DecidableEq

/-- An element that follows its figure, with a row of a table, demanded, advised or allowed.
From: 29.244 8.2.1 -/
structure IeChecked (strength : Strength) where
  seen : IeSeen
  row : IeValueRow
deriving DecidableEq

def IeChecked.given {k : Strength} (x : IeChecked k) : Bool := x.row.given.holds x.seen x.seen.got false
def IeChecked.holds {k : Strength} (x : IeChecked k) : Bool := x.row.holds.holds x.seen x.seen.got false
/-- The rows of the table for each element of the message that is not empty and follows its figure. -/
def checkedBy (k : Strength) (rows : List IeValueRow) (s : PfcpStep) : List (IeChecked k) :=
  (elementsSeen s).flatMap fun x => if x.content.isEmpty || x.read.isNone then [] else (rows.filter fun r => r.type == x.type && r.figure == x.figure).map (⟨x, ·⟩)
def clausesOfRows (rows : List IeValueRow) : List Source := ((rows.map (·.clause)).foldl (fun l c => if l.contains c then l else l ++ [c]) []).map (⟨"29.244", ·⟩)

/-- One at least of these flags is 1. -/
def someOf (fs : List String) : IeTest := .setCount fs 1 fs.length
def trigger19 : List String := ["LIUSA", "DROTH", "STOPT", "START", "QUHTI", "TIMTH", "VOLTH", "PERIO", "QUVTI", "IPMJL", "EVEQU", "EVETH", "MACAR", "ENVCL", "TIMQU", "VOLQU", "UPINT", "REEMR"]
def trigger41 : List String := ["IMMER", "DROTH", "STOPT", "START", "QUHTI", "TIMTH", "VOLTH", "PERIO", "EVETH", "MACAR", "ENVCL", "MONIT", "TERMR", "LIUSA", "TIMQU", "VOLQU",
  "UPINT", "EMRRE", "QUVTI", "IPMJL", "TEBUR", "EVEQU"]
def volumeFlags : List String := ["TOVOL", "ULVOL", "DLVOL"]
def measuredFlags : List String := ["TOVOL", "ULVOL", "DLVOL", "TONOP", "ULNOP", "DLNOP"]
def reportFlags : List String := ["UISR", "SESR", "TMIR", "UPIR", "ERIR", "USAR", "DLDR"]
def methodFlags : List String := ["EVENT", "VOLUM", "DURAT"]
def informationFlags : List String := ["CIAM", "ASPOC", "SSPOC", "MNOP", "ISTM", "RADI", "INAM", "MBQE"]
def nodeReportFlags : List String := ["N6DR", "VSR", "PURR", "GPQR", "CKDR", "UPRR", "UPFR"]
def creationBits : List String := ["5/1", "5/2", "5/3", "5/4", "5/5", "5/6", "5/7", "5/8", "6/1", "6/2", "6/3"]
/-- The actions of the Apply Action of which one and only one is asked for, FSSM and MBSU counting as one. -/
def oneAction : IeTest := .or (.and (.setCount ["DROP", "FORW", "BUFF", "IPMA", "IPMD"] 1 1) (.not (.or (.set "FSSM") (.set "MBSU"))))
  (.and (.setCount ["DROP", "FORW", "BUFF", "IPMA", "IPMD"] 0 0) (.or (.set "FSSM") (.set "MBSU")))
/-- Neither the Payload Type nor the RTCP Packet Type: the instance is for both RTP and RTCP. -/
def forBoth : IeTest := .not (.or (.set "PTPI") (.set "RPTPI"))

/-- What the text demands of the values. -/
def ieMustRows : List IeValueRow := [
  -- the Cause value 0 is reserved and is not sent
  { clause := "8.2.1", type := 19, holds := .not (.is "Cause value" 0) },
  -- an F-TEID has V4, V6 or both; CHID only with CH; CH and CHID only from the CP function
  { clause := "8.2.3", type := 21, holds := someOf ["V4", "V6"] },
  { clause := "8.2.3", type := 21, given := .set "CHID", holds := .set "CH" },
  { clause := "8.2.3", type := 21, given := .or (.set "CH") (.set "CHID"), holds := .sentBy .cp },
  -- an SDF Filter with SMMII has at least one instance
  { clause := "8.2.5", type := 23, given := .set "SMMII", holds := .atLeast "Number of instances" 1 },
  -- in an instance: RHIDMPI when MIDPI is set and RPTPI is not; a payload type of at most 127; an extension ID of 1 at least
  { clause := "8.2.5", type := 23, figure := "8.2.5-2", given := .and (.set "MIDPI") (.not (.set "RPTPI")), holds := .set "RHIDMPI" },
  { clause := "8.2.5", type := 23, figure := "8.2.5-2", given := .set "PTPI", holds := .atMost "Payload Type" 127 },
  { clause := "8.2.5", type := 23, figure := "8.2.5-2", given := .set "RHIDMPI", holds := .atLeast "RTP SDES Header Extension ID for MID" 1 },
  -- for both RTP and RTCP: the SSRC, or the tag with the extension ID; for RTCP only: one of the SSRC and the tag
  { clause := "8.2.5", type := 23, figure := "8.2.5-2", given := forBoth, holds := .or (.set "SSRCPI") (.and (.set "MIDPI") (.set "RHIDMPI")) },
  { clause := "8.2.5", type := 23, figure := "8.2.5-2", given := .and (.set "RPTPI") (.not (.set "PTPI")), holds := .or (.set "SSRCPI") (.set "MIDPI") },
  -- the gates are open or closed: 2 and 3 are not sent
  { clause := "8.2.7", type := 25, holds := .and (.atMost "UL Gate" 1) (.atMost "DL Gate" 1) },
  -- the mask of a Transport Level Marking is 0xFC
  { clause := "8.2.12", type := 30, holds := .is "ToS/Traffic Class mask" 0xFC },
  -- one flag at least, in the elements that say so
  { clause := "8.2.13", type := 31, holds := someOf volumeFlags },
  { clause := "8.2.16", type := 34, holds := someOf volumeFlags },
  { clause := "8.2.19", type := 37, holds := someOf trigger19 },
  { clause := "8.2.21", type := 39, holds := someOf reportFlags },
  { clause := "8.2.40", type := 62, holds := someOf methodFlags },
  { clause := "8.2.41", type := 63, holds := someOf trigger41 },
  { clause := "8.2.44", type := 66, holds := someOf measuredFlags },
  { clause := "8.2.50", type := 73, holds := someOf volumeFlags },
  { clause := "8.2.56", type := 84, holds := someOf creationBits },
  { clause := "8.2.63", type := 94, holds := someOf ["APRC", "DLPR", "ULPR"] },
  { clause := "8.2.68", type := 100, holds := someOf informationFlags },
  { clause := "8.2.69", type := 101, holds := someOf nodeReportFlags },
  -- a redirection to a port, alone or with addresses, only to a UP function that announced RATP; for the port alone no server address, with addresses one
  { clause := "8.2.20", type := 38, given := .among "Redirect Address Type" [5, 6, 7, 8], holds := .upHas 7 5 },
  { clause := "8.2.20", type := 38, given := .is "Redirect Address Type" 5, holds := .is "Redirect Server Address" 0 },
  { clause := "8.2.20", type := 38, given := .among "Redirect Address Type" [6, 7, 8], holds := .atLeast "Redirect Server Address" 1 },
  -- a UP function that supports SSET or MPAS supports UEIP
  { clause := "8.2.25", type := 43, given := .or (.bit "Supported-Features" 3 4) (.bit "Supported-Features" 4 1), holds := .bit "Supported-Features" 3 3 },
  -- the Apply Action asks for one action; NOCP and BDPN only with BUFF; DFRT only with FORW
  { clause := "8.2.26", type := 44, holds := oneAction },
  { clause := "8.2.26", type := 44, given := .or (.set "NOCP") (.set "BDPN"), holds := .set "BUFF" },
  { clause := "8.2.26", type := 44, given := .set "DFRT", holds := .set "FORW" },
  -- the suggested packet count is on one or two octets
  { clause := "8.2.30", type := 48, holds := .size 1 2 },
  -- SUMPC and RUMUC are not both set
  { clause := "8.2.31", type := 49, holds := .not (.and (.set "SUMPC") (.set "RUMUC")) },
  -- an F-SEID has V4, V6 or both
  { clause := "8.2.37", type := 57, holds := someOf ["V4", "V6"] },
  -- an FQDN in a Node ID is written in labels, without the zero at the end
  { clause := "8.2.38", type := 60, given := .is "Node ID Type" 2, holds := .labels "Node ID value" },
  -- with DNP, the Domain Name is there too
  { clause := "8.2.39", type := 61, given := .set "DNP", holds := .set "DN" },
  -- several CSIDs only in a PFCP Session Deletion Request; none only in a PFCP Session Modification Request, with the Node-ID Type and Node-Address at zero
  { clause := "8.2.43", type := 65, given := .atLeast "Number of CSIDs" 2, holds := .inMessage [54] },
  { clause := "8.2.43", type := 65, given := .is "Number of CSIDs" 0, holds := .all [.inMessage [52], .is "FQ-CSID Node-ID Type" 0, .is "Node-Address" 0] },
  -- with Low Layer SSM and C-TEID, no TEID, address or port: none of the bits that ask for them
  { clause := "8.2.56", type := 84, given := .set "6/3", holds := .setCount ["5/1", "5/2", "5/3", "5/4", "5/5", "5/6"] 0 0 },
  -- the flow direction is one of the four defined values
  { clause := "8.2.61", type := 92, holds := .atMost "Flow Direction" 3 },
  -- a UE IP Address does not have V4 with CHV4, nor V6 with CHV6; CHV4 and CHV6 only from the CP function
  { clause := "8.2.62", type := 93, given := .set "V4", holds := .not (.set "CHV4") },
  { clause := "8.2.62", type := 93, given := .set "V6", holds := .not (.set "CHV6") },
  { clause := "8.2.62", type := 93, given := .or (.set "CHV4") (.set "CHV6"), holds := .sentBy .cp },
  -- S/D is 0 outside a PDI
  { clause := "8.2.62", type := 93, given := .not (.inside [2]), holds := .not (.set "S/D") },
  -- IPv6D only in a PDI, a Create or Update Traffic Endpoint, with V6 or CHV6
  { clause := "8.2.62", type := 93, given := .set "IPv6D", holds := .and (.inside [2, 127, 129]) (.or (.set "V6") (.set "CHV6")) },
  -- IP6PL only with V6 or CHV6, without IPv6D, for another prefix than /64, to a UP function that announced IP6PL
  { clause := "8.2.62", type := 93, given := .set "IP6PL", holds := .all [.or (.set "V6") (.set "CHV6"), .not (.set "IPv6D"), .not (.is "IPv6 Prefix Length" 64), .upHas 4 6] },
  -- a Remote GTP-U Peer has V4 or V6
  { clause := "8.2.70", type := 103, holds := .setCount ["V4", "V6"] 1 1 }]

/-- What the text advises. -/
def ieShouldRows : List IeValueRow := [
  -- a UP function announces PDIU
  { clause := "8.2.25", type := 43, given := .sentBy .up, holds := .bit "Supported-Features" 2 2 }]

/-- What the text allows. -/
def ieMayRows : List IeValueRow := [
  -- a Network Instance may be a domain name or an APN, in labels
  { clause := "8.2.4", type := 22, holds := .labels "Network Instance" },
  -- both V4 and V6 in an F-TEID, an F-SEID
  { clause := "8.2.3", type := 21, holds := .and (.set "V4") (.set "V6") },
  { clause := "8.2.37", type := 57, holds := .and (.set "V4") (.set "V6") },
  -- the mask of an SDF Filter may select the DSCP, the ECN bits or both
  { clause := "8.2.5", type := 23, given := .set "TTC", holds := .among "ToS/Traffic Class mask" [0xFC, 0x03, 0xFF] },
  -- several flags at once
  { clause := "8.2.13", type := 31, holds := .setCount volumeFlags 2 3 },
  { clause := "8.2.16", type := 34, holds := .setCount volumeFlags 2 3 },
  { clause := "8.2.19", type := 37, holds := .setCount trigger19 2 18 },
  { clause := "8.2.21", type := 39, holds := .setCount reportFlags 2 7 },
  { clause := "8.2.40", type := 62, holds := .setCount methodFlags 2 3 },
  { clause := "8.2.41", type := 63, holds := .setCount trigger41 2 22 },
  { clause := "8.2.44", type := 66, holds := .setCount measuredFlags 2 6 },
  { clause := "8.2.50", type := 73, holds := .setCount volumeFlags 2 3 },
  { clause := "8.2.63", type := 94, holds := .setCount ["APRC", "DLPR", "ULPR"] 2 3 },
  { clause := "8.2.68", type := 100, holds := .setCount informationFlags 2 8 },
  { clause := "8.2.69", type := 101, holds := .setCount nodeReportFlags 2 7 },
  -- a redirection to a port, to a UP function that announced RATP
  { clause := "8.2.20", type := 38, given := .upHas 7 5, holds := .among "Redirect Address Type" [5, 6, 7, 8] },
  -- FSSM with MBSU; DUPL with DROP, FORW, BUFF or NOCP; EDRT with FORW; DDPN with DROP or BUFF
  { clause := "8.2.26", type := 44, holds := .and (.set "FSSM") (.set "MBSU") },
  { clause := "8.2.26", type := 44, holds := .and (.set "DUPL") (someOf ["DROP", "FORW", "BUFF", "NOCP"]) },
  { clause := "8.2.26", type := 44, given := .set "FORW", holds := .set "EDRT" },
  { clause := "8.2.26", type := 44, holds := .and (.set "DDPN") (someOf ["DROP", "BUFF"]) },
  -- a metric from 0 to 100
  { clause := "8.2.34", type := 53, holds := .atMost "Metric" 100 },
  -- GTP-U over IPv4 and over IPv6 at once; C-TAG, S-TAG or both
  { clause := "8.2.56", type := 84, holds := .and (.set "5/1") (.set "5/2") },
  { clause := "8.2.56", type := 84, holds := .or (.set "5/7") (.set "5/8") }]

/-- The values of an element are as the text demands: the Cause value is not 0; an F-TEID, an F-SEID and a Remote GTP-U Peer have an address flag, the CHOOSE flags come from the CP function, CHID only with CH; flags of which one at least is set are so;
the gates are open or closed, the flow direction is one of four, the Transport Level Marking mask is 0xFC; a port redirection is sent only to a UP function that announced it, without a server address for the port alone and with one otherwise;
the Apply Action asks for one action, NOCP and BDPN only with BUFF and DFRT only with FORW; the instances of (S)RTP Multiplexed Media Identification Information have what they need; SUMPC and RUMUC are not both set; an FQDN is in labels;
DNP comes with DN; the number of CSIDs fits the message; Low Layer SSM comes without address bits; the UE IP Address flags fit each other, the element around it and the features of the UP function. -/
abbrev valuesAreAsTheTextWants : Rule (IeChecked .must) where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.12"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.30"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.43"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.70"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.row ∈ ieMustRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ type := 44, content := [2, 0] }, { clause := "8.2.26", type := 44, holds := oneAction }⟩
  broken := ⟨{ type := 44, content := [6, 0] }, { clause := "8.2.26", type := 44, holds := oneAction }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesAreAsTheTextWants.watch : Watch valuesAreAsTheTextWants where read := observe (checkedBy .must ieMustRows)

/-- A UP function should announce PDIU, the optimised signalling of PDIs. -/
abbrev valuesShouldBeAsAdvised : Rule (IeChecked .should) where
  sources := [⟨"29.244", "8.2.25"⟩]
  strength := .should
  actors := ["UP function"]
  applies x := x.row ∈ ieShouldRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ side := some .up, type := 43, content := [0, 2] }, { clause := "8.2.25", type := 43, given := .sentBy .up, holds := .bit "Supported-Features" 2 2 }⟩
  broken := ⟨{ side := some .up, type := 43, content := [0, 0] }, { clause := "8.2.25", type := 43, given := .sentBy .up, holds := .bit "Supported-Features" 2 2 }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesShouldBeAsAdvised.watch : Watch valuesShouldBeAsAdvised where read := observe (checkedBy .should ieShouldRows)

/-- A sender may write a Network Instance in labels; set both V4 and V6 in an F-TEID or an F-SEID; give an SDF Filter a mask for the DSCP, the ECN bits or both; set several flags where the text allows it;
redirect to a port with a UP function that announced it; combine FSSM with MBSU, DUPL with DROP, FORW, BUFF or NOCP, EDRT with FORW, DDPN with DROP or BUFF; send a metric from 0 to 100;
ask for GTP-U over IPv4 and IPv6 at once, and for a C-TAG, an S-TAG or both. -/
abbrev valuesMayBeSo : Rule (IeChecked .may) where
  sources := [⟨"29.244", "8.2.4"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.34"⟩, ⟨"29.244", "8.2.56"⟩]
  strength := .may
  actors := ["sender"]
  applies x := x.row ∈ ieMayRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ type := 44, content := [0x12, 0] }, { clause := "8.2.26", type := 44, holds := .and (.set "DUPL") (someOf ["DROP", "FORW", "BUFF", "NOCP"]) }⟩
  broken := ⟨{ type := 44, content := [0x02, 0] }, { clause := "8.2.26", type := 44, holds := .and (.set "DUPL") (someOf ["DROP", "FORW", "BUFF", "NOCP"]) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesMayBeSo.watch : Watch valuesMayBeSo where read := observe (checkedBy .may ieMayRows)

end FiveG.Pfcp
