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
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.2"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.4"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.6"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.8"⟩, ⟨"29.244", "8.2.9"⟩, ⟨"29.244", "8.2.10"⟩, ⟨"29.244", "8.2.11"⟩, ⟨"29.244", "8.2.12"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.14"⟩, ⟨"29.244", "8.2.15"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.17"⟩, ⟨"29.244", "8.2.18"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.22"⟩, ⟨"29.244", "8.2.23"⟩, ⟨"29.244", "8.2.24"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.27"⟩, ⟨"29.244", "8.2.28"⟩, ⟨"29.244", "8.2.29"⟩, ⟨"29.244", "8.2.30"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.32"⟩, ⟨"29.244", "8.2.33"⟩, ⟨"29.244", "8.2.34"⟩, ⟨"29.244", "8.2.35"⟩, ⟨"29.244", "8.2.36"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.42"⟩, ⟨"29.244", "8.2.43"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.45"⟩, ⟨"29.244", "8.2.46"⟩, ⟨"29.244", "8.2.47"⟩, ⟨"29.244", "8.2.48"⟩, ⟨"29.244", "8.2.49"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.51"⟩, ⟨"29.244", "8.2.52"⟩, ⟨"29.244", "8.2.53"⟩, ⟨"29.244", "8.2.54"⟩, ⟨"29.244", "8.2.55"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.57"⟩, ⟨"29.244", "8.2.58"⟩, ⟨"29.244", "8.2.59"⟩, ⟨"29.244", "8.2.60"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.64"⟩, ⟨"29.244", "8.2.65"⟩, ⟨"29.244", "8.2.66"⟩, ⟨"29.244", "8.2.67"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.70"⟩, ⟨"29.244", "8.2.71"⟩, ⟨"29.244", "8.2.72"⟩, ⟨"29.244", "8.2.73"⟩, ⟨"29.244", "8.2.74"⟩, ⟨"29.244", "8.2.75"⟩,
    ⟨"29.244", "8.2.76"⟩, ⟨"29.244", "8.2.77"⟩, ⟨"29.244", "8.2.78"⟩, ⟨"29.244", "8.2.79"⟩, ⟨"29.244", "8.2.80"⟩, ⟨"29.244", "8.2.81"⟩, ⟨"29.244", "8.2.83"⟩, ⟨"29.244", "8.2.84"⟩, ⟨"29.244", "8.2.85"⟩, ⟨"29.244", "8.2.86"⟩, ⟨"29.244", "8.2.87"⟩, ⟨"29.244", "8.2.88"⟩, ⟨"29.244", "8.2.89"⟩, ⟨"29.244", "8.2.90"⟩, ⟨"29.244", "8.2.91"⟩, ⟨"29.244", "8.2.92"⟩, ⟨"29.244", "8.2.93"⟩, ⟨"29.244", "8.2.94"⟩, ⟨"29.244", "8.2.95"⟩, ⟨"29.244", "8.2.96"⟩, ⟨"29.244", "8.2.97"⟩, ⟨"29.244", "8.2.98"⟩, ⟨"29.244", "8.2.99"⟩, ⟨"29.244", "8.2.100"⟩, ⟨"29.244", "8.2.101"⟩, ⟨"29.244", "8.2.102"⟩, ⟨"29.244", "8.2.103"⟩, ⟨"29.244", "8.2.104"⟩, ⟨"29.244", "8.2.105"⟩, ⟨"29.244", "8.2.106"⟩, ⟨"29.244", "8.2.107"⟩, ⟨"29.244", "8.2.108"⟩, ⟨"29.244", "8.2.109"⟩, ⟨"29.244", "8.2.110"⟩, ⟨"29.244", "8.2.111"⟩, ⟨"29.244", "8.2.112"⟩, ⟨"29.244", "8.2.113"⟩, ⟨"29.244", "8.2.114"⟩, ⟨"29.244", "8.2.115"⟩, ⟨"29.244", "8.2.116"⟩, ⟨"29.244", "8.2.117"⟩, ⟨"29.244", "8.2.118"⟩, ⟨"29.244", "8.2.119"⟩, ⟨"29.244", "8.2.120"⟩, ⟨"29.244", "8.2.121"⟩, ⟨"29.244", "8.2.122"⟩, ⟨"29.244", "8.2.123"⟩, ⟨"29.244", "8.2.124"⟩, ⟨"29.244", "8.2.125"⟩, ⟨"29.244", "8.2.126"⟩, ⟨"29.244", "8.2.127"⟩, ⟨"29.244", "8.2.128"⟩, ⟨"29.244", "8.2.129"⟩, ⟨"29.244", "8.2.130"⟩, ⟨"29.244", "8.2.131"⟩, ⟨"29.244", "8.2.132"⟩, ⟨"29.244", "8.2.133"⟩, ⟨"29.244", "8.2.134"⟩, ⟨"29.244", "8.2.135"⟩, ⟨"29.244", "8.2.136"⟩, ⟨"29.244", "8.2.137"⟩, ⟨"29.244", "8.2.138"⟩, ⟨"29.244", "8.2.139"⟩, ⟨"29.244", "8.2.140"⟩, ⟨"29.244", "8.2.141"⟩, ⟨"29.244", "8.2.142"⟩, ⟨"29.244", "8.2.143"⟩, ⟨"29.244", "8.2.144"⟩, ⟨"29.244", "8.2.145"⟩, ⟨"29.244", "8.2.146"⟩, ⟨"29.244", "8.2.147"⟩, ⟨"29.244", "8.2.148"⟩, ⟨"29.244", "8.2.149"⟩, ⟨"29.244", "8.2.150"⟩, ⟨"29.244", "8.2.151"⟩, ⟨"29.244", "8.2.152"⟩, ⟨"29.244", "8.2.153"⟩, ⟨"29.244", "8.2.154"⟩, ⟨"29.244", "8.2.155"⟩, ⟨"29.244", "8.2.156"⟩, ⟨"29.244", "8.2.157"⟩, ⟨"29.244", "8.2.158"⟩, ⟨"29.244", "8.2.159"⟩, ⟨"29.244", "8.2.160"⟩, ⟨"29.244", "8.2.161"⟩, ⟨"29.244", "8.2.162"⟩, ⟨"29.244", "8.2.163"⟩, ⟨"29.244", "8.2.164"⟩, ⟨"29.244", "8.2.165"⟩, ⟨"29.244", "8.2.166"⟩, ⟨"29.244", "8.2.167"⟩, ⟨"29.244", "8.2.168"⟩, ⟨"29.244", "8.2.169"⟩, ⟨"29.244", "8.2.170"⟩, ⟨"29.244", "8.2.171"⟩, ⟨"29.244", "8.2.172"⟩, ⟨"29.244", "8.2.173"⟩, ⟨"29.244", "8.2.174"⟩, ⟨"29.244", "8.2.175"⟩, ⟨"29.244", "8.2.176"⟩, ⟨"29.244", "8.2.177"⟩, ⟨"29.244", "8.2.178"⟩, ⟨"29.244", "8.2.179"⟩, ⟨"29.244", "8.2.180"⟩, ⟨"29.244", "8.2.181"⟩, ⟨"29.244", "8.2.182"⟩, ⟨"29.244", "8.2.183"⟩, ⟨"29.244", "8.2.184"⟩, ⟨"29.244", "8.2.185"⟩, ⟨"29.244", "8.2.186"⟩, ⟨"29.244", "8.2.187"⟩, ⟨"29.244", "8.2.188"⟩, ⟨"29.244", "8.2.189"⟩, ⟨"29.244", "8.2.190"⟩, ⟨"29.244", "8.2.191"⟩, ⟨"29.244", "8.2.192"⟩, ⟨"29.244", "8.2.193"⟩, ⟨"29.244", "8.2.194"⟩, ⟨"29.244", "8.2.195"⟩, ⟨"29.244", "8.2.196"⟩, ⟨"29.244", "8.2.197"⟩, ⟨"29.244", "8.2.198"⟩, ⟨"29.244", "8.2.199"⟩, ⟨"29.244", "8.2.200"⟩, ⟨"29.244", "8.2.201"⟩, ⟨"29.244", "8.2.202"⟩, ⟨"29.244", "8.2.203"⟩, ⟨"29.244", "8.2.204"⟩, ⟨"29.244", "8.2.205"⟩, ⟨"29.244", "8.2.206"⟩, ⟨"29.244", "8.2.207"⟩, ⟨"29.244", "8.2.208"⟩, ⟨"29.244", "8.2.209"⟩, ⟨"29.244", "8.2.210"⟩, ⟨"29.244", "8.2.211"⟩, ⟨"29.244", "8.2.212"⟩, ⟨"29.244", "8.2.213"⟩, ⟨"29.244", "8.2.214"⟩, ⟨"29.244", "8.2.215"⟩, ⟨"29.244", "8.2.216"⟩, ⟨"29.244", "8.2.217"⟩, ⟨"29.244", "8.2.218"⟩, ⟨"29.244", "8.2.219"⟩, ⟨"29.244", "8.2.220"⟩, ⟨"29.244", "8.2.221"⟩, ⟨"29.244", "8.2.222"⟩, ⟨"29.244", "8.2.223"⟩, ⟨"29.244", "8.2.224"⟩, ⟨"29.244", "8.2.225"⟩, ⟨"29.244", "8.2.226"⟩, ⟨"29.244", "8.2.227"⟩, ⟨"29.244", "8.2.229"⟩, ⟨"29.244", "8.2.230"⟩, ⟨"29.244", "8.2.231"⟩, ⟨"29.244", "8.2.232"⟩, ⟨"29.244", "8.2.233"⟩, ⟨"29.244", "8.2.234"⟩, ⟨"29.244", "8.2.235"⟩, ⟨"29.244", "8.2.236"⟩, ⟨"29.244", "8.2.237"⟩, ⟨"29.244", "8.2.238"⟩, ⟨"29.244", "8.2.239"⟩, ⟨"29.244", "8.2.240"⟩, ⟨"29.244", "8.2.241"⟩, ⟨"29.244", "8.2.242"⟩, ⟨"29.244", "8.2.243"⟩, ⟨"29.244", "8.2.244"⟩, ⟨"29.244", "8.2.245"⟩, ⟨"29.244", "8.2.246"⟩, ⟨"29.244", "8.2.247"⟩, ⟨"29.244", "8.2.248"⟩, ⟨"29.244", "8.2.249"⟩, ⟨"29.244", "8.2.250"⟩, ⟨"29.244", "8.2.251"⟩, ⟨"29.244", "8.2.252"⟩, ⟨"29.244", "8.2.253"⟩, ⟨"29.244", "8.2.254"⟩, ⟨"29.244", "8.2.255"⟩, ⟨"29.244", "8.2.256"⟩, ⟨"29.244", "8.2.257"⟩, ⟨"29.244", "8.2.258"⟩, ⟨"29.244", "8.2.259"⟩, ⟨"29.244", "8.2.260"⟩, ⟨"29.244", "8.2.261"⟩, ⟨"29.244", "8.2.262"⟩, ⟨"29.244", "8.2.263"⟩, ⟨"29.244", "8.2.264"⟩, ⟨"29.244", "8.2.265"⟩, ⟨"29.244", "8.2.266"⟩, ⟨"29.244", "8.2.267"⟩, ⟨"29.244", "8.2.268"⟩, ⟨"29.244", "8.2.269"⟩, ⟨"29.244", "8.2.270"⟩, ⟨"29.244", "8.2.271"⟩, ⟨"29.244", "8.2.272"⟩, ⟨"29.244", "8.2.273"⟩, ⟨"29.244", "8.2.274"⟩, ⟨"29.244", "8.2.275"⟩, ⟨"29.244", "8.2.276"⟩, ⟨"29.244", "8.2.277"⟩, ⟨"29.244", "8.2.278"⟩, ⟨"29.244", "8.2.279"⟩, ⟨"29.244", "8.2.280"⟩, ⟨"29.244", "8.2.281"⟩, ⟨"29.244", "8.2.282"⟩]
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
  sources := [⟨"29.244", "8.1.2"⟩, ⟨"29.244", "8.2.2"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.24"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.27"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.32"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.43"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.49"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.59"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.64"⟩, ⟨"29.244", "8.2.66"⟩, ⟨"29.244", "8.2.67"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.70"⟩,
    ⟨"29.244", "8.2.76"⟩, ⟨"29.244", "8.2.77"⟩, ⟨"29.244", "8.2.79"⟩, ⟨"29.244", "8.2.80"⟩, ⟨"29.244", "8.2.81"⟩, ⟨"29.244", "8.2.88"⟩, ⟨"29.244", "8.2.89"⟩, ⟨"29.244", "8.2.93"⟩, ⟨"29.244", "8.2.94"⟩, ⟨"29.244", "8.2.95"⟩, ⟨"29.244", "8.2.97"⟩, ⟨"29.244", "8.2.99"⟩, ⟨"29.244", "8.2.101"⟩, ⟨"29.244", "8.2.102"⟩, ⟨"29.244", "8.2.103"⟩, ⟨"29.244", "8.2.104"⟩, ⟨"29.244", "8.2.116"⟩, ⟨"29.244", "8.2.118"⟩, ⟨"29.244", "8.2.119"⟩, ⟨"29.244", "8.2.120"⟩, ⟨"29.244", "8.2.124"⟩, ⟨"29.244", "8.2.125"⟩, ⟨"29.244", "8.2.127"⟩, ⟨"29.244", "8.2.129"⟩, ⟨"29.244", "8.2.130"⟩, ⟨"29.244", "8.2.131"⟩, ⟨"29.244", "8.2.134"⟩, ⟨"29.244", "8.2.135"⟩, ⟨"29.244", "8.2.136"⟩, ⟨"29.244", "8.2.137"⟩, ⟨"29.244", "8.2.138"⟩, ⟨"29.244", "8.2.139"⟩, ⟨"29.244", "8.2.140"⟩, ⟨"29.244", "8.2.143"⟩, ⟨"29.244", "8.2.145"⟩, ⟨"29.244", "8.2.152"⟩, ⟨"29.244", "8.2.153"⟩, ⟨"29.244", "8.2.154"⟩, ⟨"29.244", "8.2.155"⟩, ⟨"29.244", "8.2.156"⟩, ⟨"29.244", "8.2.157"⟩, ⟨"29.244", "8.2.158"⟩, ⟨"29.244", "8.2.159"⟩, ⟨"29.244", "8.2.160"⟩, ⟨"29.244", "8.2.165"⟩, ⟨"29.244", "8.2.166"⟩, ⟨"29.244", "8.2.167"⟩, ⟨"29.244", "8.2.168"⟩, ⟨"29.244", "8.2.169"⟩, ⟨"29.244", "8.2.172"⟩, ⟨"29.244", "8.2.174"⟩, ⟨"29.244", "8.2.177"⟩, ⟨"29.244", "8.2.178"⟩, ⟨"29.244", "8.2.179"⟩, ⟨"29.244", "8.2.180"⟩, ⟨"29.244", "8.2.181"⟩, ⟨"29.244", "8.2.183"⟩, ⟨"29.244", "8.2.187"⟩, ⟨"29.244", "8.2.192"⟩, ⟨"29.244", "8.2.196"⟩, ⟨"29.244", "8.2.197"⟩, ⟨"29.244", "8.2.199"⟩, ⟨"29.244", "8.2.200"⟩, ⟨"29.244", "8.2.204"⟩, ⟨"29.244", "8.2.206"⟩, ⟨"29.244", "8.2.207"⟩, ⟨"29.244", "8.2.208"⟩, ⟨"29.244", "8.2.209"⟩, ⟨"29.244", "8.2.211"⟩, ⟨"29.244", "8.2.214"⟩, ⟨"29.244", "8.2.215"⟩, ⟨"29.244", "8.2.216"⟩, ⟨"29.244", "8.2.218"⟩, ⟨"29.244", "8.2.220"⟩, ⟨"29.244", "8.2.221"⟩, ⟨"29.244", "8.2.222"⟩, ⟨"29.244", "8.2.223"⟩, ⟨"29.244", "8.2.224"⟩, ⟨"29.244", "8.2.225"⟩, ⟨"29.244", "8.2.226"⟩, ⟨"29.244", "8.2.227"⟩, ⟨"29.244", "8.2.229"⟩, ⟨"29.244", "8.2.231"⟩, ⟨"29.244", "8.2.233"⟩, ⟨"29.244", "8.2.238"⟩, ⟨"29.244", "8.2.239"⟩, ⟨"29.244", "8.2.240"⟩, ⟨"29.244", "8.2.241"⟩, ⟨"29.244", "8.2.242"⟩, ⟨"29.244", "8.2.243"⟩, ⟨"29.244", "8.2.246"⟩, ⟨"29.244", "8.2.247"⟩, ⟨"29.244", "8.2.248"⟩, ⟨"29.244", "8.2.250"⟩, ⟨"29.244", "8.2.255"⟩, ⟨"29.244", "8.2.258"⟩, ⟨"29.244", "8.2.261"⟩, ⟨"29.244", "8.2.262"⟩, ⟨"29.244", "8.2.266"⟩, ⟨"29.244", "8.2.267"⟩, ⟨"29.244", "8.2.269"⟩, ⟨"29.244", "8.2.270"⟩, ⟨"29.244", "8.2.271"⟩, ⟨"29.244", "8.2.272"⟩, ⟨"29.244", "8.2.273"⟩, ⟨"29.244", "8.2.277"⟩, ⟨"29.244", "8.2.278"⟩, ⟨"29.244", "8.2.279"⟩, ⟨"29.244", "8.2.280"⟩, ⟨"29.244", "8.2.282"⟩]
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

def tagFlags : List String := ["PCP", "DEI", "VID"]
def qosRequestFlags : List String := ["ULDR", "DLDR", "ULCI", "DLCI", "GTPUPM", "RPPD", "ULPD", "DLPD", "ULAB", "DLAB"]
def qosMeasureFlags : List String := ["ULDR", "DLDR", "ULCI", "DLCI", "PLMF", "RPPD", "ULPD", "DLPD"]
def userIdFlags : List String := ["PEIF", "GPSIF", "SUPIF", "NAIF", "MSISDNF", "IMEIF", "IMSIF"]
def psiFlags : List String := (List.range 16).map fun k => "PSI" ++ toString k
def n6Protocols : List String := ["OTHER", "STAMP", "OWAMP", "TWAMP"]
/-- Each address of an SSM is of type 0 with 4 octets, or of type 1 with 16. -/
def ssmTypesFit : IeTest := .all (["Distribution", "Source"].map fun d =>
  .or (.and (.is (d ++ " Address Type") 0) (.is (d ++ " Address Length") 4)) (.and (.is (d ++ " Address Type") 1) (.is (d ++ " Address Length") 16)))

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
  -- C-TAG, S-TAG or both
  { clause := "8.2.56", type := 84, holds := .or (.set "5/7") (.set "5/8") }]

/-- What the text demands of the values of the elements of 8.2.76 to 8.2.282. -/
def ieMustRowsNext : List IeValueRow := [
  -- the PDN Type and the Rule ID Type take only the values of their tables
  { clause := "8.2.79", type := 113, holds := .among "PDN Type" [1, 2, 3, 4, 5] },
  { clause := "8.2.80", type := 114, holds := .atMost "Rule ID Type" 6 },
  -- with AURI, the number of additional reports is zero
  { clause := "8.2.91", type := 126, given := .set "AURI", holds := .and (.is "Number of Additional Usage Reports high bits" 0) (.is "Number of Additional Usage Reports low octet" 0) },
  -- one flag at least, in the elements that say so
  { clause := "8.2.86", type := 121, holds := someOf volumeFlags },
  { clause := "8.2.94", type := 134, holds := someOf tagFlags },
  { clause := "8.2.95", type := 135, holds := someOf tagFlags },
  { clause := "8.2.103", type := 144, figure := "C-TAG", holds := someOf tagFlags },
  { clause := "8.2.103", type := 144, figure := "S-TAG", holds := someOf tagFlags },
  { clause := "8.2.104", type := 145, figure := "C-TAG", holds := someOf tagFlags },
  { clause := "8.2.104", type := 145, figure := "S-TAG", holds := someOf tagFlags },
  { clause := "8.2.102", type := 142, holds := .set "ETHI" },
  { clause := "8.2.129", type := 178, holds := someOf ["V4", "V6"] },
  { clause := "8.2.135", type := 185, holds := someOf ["V4", "V6"] },
  { clause := "8.2.145", type := 204, holds := someOf ["RRCR", "RRTO"] },
  { clause := "8.2.152", type := 217, holds := .set "RRCA" },
  { clause := "8.2.167", type := 243, holds := someOf qosRequestFlags },
  { clause := "8.2.168", type := 244, holds := someOf ["PERIO", "EVETT"] },
  { clause := "8.2.169", type := 245, holds := someOf ["RP", "UL", "DL"] },
  { clause := "8.2.171", type := 248, holds := someOf qosMeasureFlags },
  { clause := "8.2.177", type := 258, holds := someOf ["V4", "V6"] },
  { clause := "8.2.196", type := 288, holds := someOf ["PLR", "RTT"] },
  { clause := "8.2.199", type := 292, holds := someOf ["V4", "V6"] },
  { clause := "8.2.225", type := 330, holds := someOf ["CETH", "CIP", "CUDP"] },
  { clause := "8.2.240", type := 348, holds := someOf ["ULDR", "DLDR", "ULCI", "DLCI"] },
  { clause := "8.2.248", type := 358, holds := someOf ["V4", "V6"] },
  { clause := "8.2.262", type := 375, holds := someOf ["IRE", "EVT", "PER"] },
  { clause := "8.2.268", type := 384, holds := someOf psiFlags },
  { clause := "8.2.270", type := 387, holds := someOf ["V4", "V6"] },
  -- the digits of a PLMN are decimal; the third MNC digit is 1111 when the MNC has two digits; the address of the collection entity is IPv4 or IPv6
  { clause := "8.2.108", type := 152, holds := .all [.atMost "MCC digit 1" 9, .atMost "MCC digit 2" 9, .atMost "MCC digit 3" 9, .atMost "MNC digit 1" 9, .atMost "MNC digit 2" 9,
      .or (.atMost "MNC digit 3" 9) (.is "MNC digit 3" 15)] },
  { clause := "8.2.108", type := 152, holds := .among "IP Address of Trace Collection Entity" [4, 16] },
  -- an APN or DNN, an FQDN of an SMF set, are in labels
  { clause := "8.2.117", type := 159, holds := .labels "APN/DNN" },
  { clause := "8.2.131", type := 180, holds := .labels "FQDN" },
  -- the number of reports is not 0
  { clause := "8.2.133", type := 182, holds := .atLeast "Number of Reports" 1 },
  -- an IP Multicast Address has one of V6, V4 and A; R only with V4 or V6
  { clause := "8.2.137", type := 191, holds := .setCount ["V6", "V4", "A"] 1 1 },
  { clause := "8.2.137", type := 191, given := .set "R", holds := someOf ["V4", "V6"] },
  -- with PQPM, a list of QFIs; each QFI keeps its two spare bits at 0
  { clause := "8.2.156", type := 224, given := .set "PQPM", holds := .atLeast "Number of QFI" 1 },
  { clause := "8.2.156", type := 224, holds := .eachAtMost "value of QFI" 63 },
  -- the reserved bit is 0
  { clause := "8.2.168", type := 244, holds := .not (.set "Reserved") },
  -- a failure of delay measurement comes without delays; congestion levels are at most 100.00 %
  { clause := "8.2.171", type := 248, given := .set "PLMF", holds := .setCount ["RPPD", "ULPD", "DLPD"] 0 0 },
  { clause := "8.2.171", type := 248, given := .set "DLCI", holds := .atMost "Downlink Congestion information" 10000 },
  { clause := "8.2.171", type := 248, given := .set "ULCI", holds := .atMost "Uplink Congestion information" 10000 },
  { clause := "8.2.240", type := 348, given := .set "DLCI", holds := .atMost "DL Congestion information threshold" 10000 },
  { clause := "8.2.240", type := 348, given := .set "ULCI", holds := .atMost "UL Congestion information threshold" 10000 },
  -- an NF Instance ID is a UUID of version 4: version bits 0100, variant bits 10
  { clause := "8.2.175", type := 253, holds := .all [.not (.bit "NF Instance ID" 7 8), .bit "NF Instance ID" 7 7, .not (.bit "NF Instance ID" 7 6), .not (.bit "NF Instance ID" 7 5),
      .bit "NF Instance ID" 9 8, .not (.bit "NF Instance ID" 9 7)] },
  -- the flags that each proxy authentication type needs
  { clause := "8.2.187", type := 278, given := .is "Proxy Authen Type Value" 1, holds := .and (.set "PAN") (.set "PAR") },
  { clause := "8.2.187", type := 278, given := .is "Proxy Authen Type Value" 2, holds := .all [.set "PAN", .set "PAC", .set "PAR", .set "PAI"] },
  { clause := "8.2.187", type := 278, given := .is "Proxy Authen Type Value" 3, holds := .all [.set "PAN", .set "PAR", .set "PAI"] },
  { clause := "8.2.187", type := 278, given := .is "Proxy Authen Type Value" 5, holds := .all [.set "PAN", .set "PAC", .set "PAR", .set "PAI"] },
  -- an LNS address has 4 or 16 octets
  { clause := "8.2.188", type := 280, holds := .or (.size 4 4) (.size 16 16) },
  -- ALBI and UEAI are not both set
  { clause := "8.2.197", type := 289, holds := .not (.and (.set "ALBI") (.set "UEAI")) },
  -- without UMN6RS an address at least; with it, no address nor port
  { clause := "8.2.200", type := 293, given := .not (.set "UMN6RS"), holds := someOf ["DIPV4", "DIPV6", "SIPV4", "SIPV6"] },
  { clause := "8.2.200", type := 293, given := .set "UMN6RS", holds := .setCount ["DIPV4", "DIPV6", "DPN", "SIPV4", "SIPV6", "SPN"] 0 0 },
  -- the addresses of an SSM: type 0 with 4 octets or type 1 with 16; the last half octet of a NID is 0
  { clause := "8.2.206", type := 305, given := .set "SSMI", holds := ssmTypesFit },
  { clause := "8.2.206", type := 305, given := .set "NIDI", holds := .all [.not (.bit "NID" 6 4), .not (.bit "NID" 6 3), .not (.bit "NID" 6 2), .not (.bit "NID" 6 1)] },
  { clause := "8.2.207", type := 306, holds := ssmTypesFit },
  -- a Local Ingress Tunnel has V4 or V6, not both; CH only from the CP function
  { clause := "8.2.209", type := 308, holds := .setCount ["V4", "V6"] 1 1 },
  { clause := "8.2.209", type := 308, given := .set "CH", holds := .sentBy .cp },
  -- at most 63 DSCP values, each with its two spare bits at 0
  { clause := "8.2.214", type := 317, holds := .and (.atMost "DSCP Values" 63) (.eachAtMost "DSCP Values" 63) },
  -- a vendor-specific node report type sets one bit at least
  { clause := "8.2.217", type := 320, holds := .or (.set "Report Types of octet 7") (.not (.eachAtMost "Report Types of the next octets" 0)) },
  -- metadata are base64 characters
  { clause := "8.2.219", type := 322, holds := .base64 "Metadata" },
  -- an RTP header extension ID from 1, a payload type up to 127
  { clause := "8.2.235", type := 343, holds := .atLeast "RTP Header Extension ID" 1 },
  { clause := "8.2.236", type := 344, holds := .atMost "Payload Type" 127 },
  -- a field whose flag is 0 is all zero
  { clause := "8.2.241", type := 349, given := .not (.set "FI"), holds := .is "Format" 0 },
  { clause := "8.2.241", type := 349, given := .not (.set "PSSAI"), holds := .is "PSSA" 0 },
  { clause := "8.2.241", type := 349, given := .not (.set "NPDSI"), holds := .is "NPDS" 0 },
  -- a Mapped N6 IP Address does not have V4 with CHV4; CHV4 only from the CP function
  { clause := "8.2.242", type := 350, given := .set "V4", holds := .not (.set "CHV4") },
  { clause := "8.2.242", type := 350, given := .set "CHV4", holds := .sentBy .cp },
  -- the SMF names one protocol of N6 delay measurement
  { clause := "8.2.246", type := 354, given := .sentBy .cp, holds := .setCount n6Protocols 1 1 },
  -- periodic and event reporting exclude each other
  { clause := "8.2.262", type := 375, holds := .not (.and (.set "PER") (.set "EVT")) },
  -- a Key ID of at most 80 octets, not padded with zeros
  { clause := "8.2.276", type := 393, holds := .and (.atMost "Key ID" 80) (.lastNonZero "Key ID") },
  -- TRUE or FALSE
  { clause := "8.2.278", type := 395, holds := .setCount ["TRUE", "FALSE"] 1 1 },
  -- a PSI from 1 to 15
  { clause := "8.2.282", type := 403, holds := .atLeast "PSI value" 1 }]

/-- What the text allows of the values of the elements of 8.2.76 to 8.2.282. -/
def ieMayRowsNext : List IeValueRow := [
  -- several flags at once
  { clause := "8.2.86", type := 121, holds := .setCount volumeFlags 2 3 },
  { clause := "8.2.94", type := 134, holds := .setCount tagFlags 2 3 },
  { clause := "8.2.95", type := 135, holds := .setCount tagFlags 2 3 },
  { clause := "8.2.101", type := 141, holds := .setCount userIdFlags 1 7 },
  { clause := "8.2.145", type := 204, holds := .setCount ["RRCR", "RRTO"] 2 2 },
  { clause := "8.2.167", type := 243, holds := .setCount qosRequestFlags 2 10 },
  { clause := "8.2.168", type := 244, holds := .and (.set "PERIO") (.set "EVETT") },
  { clause := "8.2.169", type := 245, holds := .setCount ["RP", "UL", "DL"] 2 3 },
  { clause := "8.2.171", type := 248, holds := .setCount qosMeasureFlags 2 8 },
  { clause := "8.2.196", type := 288, holds := .and (.set "PLR") (.set "RTT") },
  { clause := "8.2.225", type := 330, holds := .setCount ["CETH", "CIP", "CUDP"] 2 3 },
  { clause := "8.2.240", type := 348, holds := .setCount ["ULDR", "DLDR", "ULCI", "DLCI"] 2 4 },
  { clause := "8.2.246", type := 354, given := .sentBy .up, holds := .setCount n6Protocols 2 4 },
  { clause := "8.2.250", type := 360, holds := .setCount ["DPID", "MACD", "IPBD"] 2 3 },
  { clause := "8.2.268", type := 384, holds := .setCount psiFlags 2 16 },
  { clause := "8.2.262", type := 375, holds := .and (.set "PER") (.set "IRE") },
  { clause := "8.2.262", type := 375, holds := .and (.set "EVT") (.set "IRE") },
  -- both address families
  { clause := "8.2.129", type := 178, holds := .and (.set "V4") (.set "V6") },
  { clause := "8.2.135", type := 185, holds := .and (.set "V4") (.set "V6") },
  { clause := "8.2.177", type := 258, holds := .and (.set "V4") (.set "V6") },
  { clause := "8.2.199", type := 292, holds := .and (.set "V4") (.set "V6") },
  { clause := "8.2.270", type := 387, holds := .and (.set "V4") (.set "V6") },
  -- a range of multicast addresses
  { clause := "8.2.137", type := 191, holds := .and (.set "R") (someOf ["V4", "V6"]) },
  -- a loss rate as a percentage
  { clause := "8.2.196", type := 288, given := .set "PLR", holds := .atMost "Packet Loss Rate value" 100 },
  -- No Standby
  { clause := "8.2.127", type := 174, holds := .is "Priority Value" 2 }]

def allMustRows : List IeValueRow := ieMustRows ++ ieMustRowsNext
def allMayRows : List IeValueRow := ieMayRows ++ ieMayRowsNext

/-- The values of an element are as the text demands: the Cause value is not 0; an F-TEID, an F-SEID and a Remote GTP-U Peer have an address flag, the CHOOSE flags come from the CP function, CHID only with CH; flags of which one at least is set are so;
the gates are open or closed, the flow direction is one of four, the Transport Level Marking mask is 0xFC; a port redirection is sent only to a UP function that announced it, without a server address for the port alone and with one otherwise;
the Apply Action asks for one action, NOCP and BDPN only with BUFF and DFRT only with FORW; the instances of (S)RTP Multiplexed Media Identification Information have what they need; SUMPC and RUMUC are not both set; an FQDN is in labels;
DNP comes with DN; the number of CSIDs fits the message; Low Layer SSM comes without address bits; the UE IP Address flags fit each other, the element around it and the features of the UP function. -/
abbrev valuesAreAsTheTextWants : Rule (IeChecked .must) where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.12"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.30"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.43"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.70"⟩,
    ⟨"29.244", "8.2.79"⟩, ⟨"29.244", "8.2.80"⟩, ⟨"29.244", "8.2.86"⟩, ⟨"29.244", "8.2.91"⟩, ⟨"29.244", "8.2.94"⟩, ⟨"29.244", "8.2.95"⟩, ⟨"29.244", "8.2.102"⟩, ⟨"29.244", "8.2.103"⟩, ⟨"29.244", "8.2.104"⟩, ⟨"29.244", "8.2.108"⟩, ⟨"29.244", "8.2.117"⟩, ⟨"29.244", "8.2.129"⟩, ⟨"29.244", "8.2.131"⟩, ⟨"29.244", "8.2.133"⟩, ⟨"29.244", "8.2.135"⟩, ⟨"29.244", "8.2.137"⟩, ⟨"29.244", "8.2.145"⟩, ⟨"29.244", "8.2.152"⟩, ⟨"29.244", "8.2.156"⟩, ⟨"29.244", "8.2.167"⟩, ⟨"29.244", "8.2.168"⟩, ⟨"29.244", "8.2.169"⟩, ⟨"29.244", "8.2.171"⟩, ⟨"29.244", "8.2.175"⟩, ⟨"29.244", "8.2.177"⟩, ⟨"29.244", "8.2.187"⟩, ⟨"29.244", "8.2.188"⟩, ⟨"29.244", "8.2.196"⟩, ⟨"29.244", "8.2.197"⟩, ⟨"29.244", "8.2.199"⟩, ⟨"29.244", "8.2.200"⟩, ⟨"29.244", "8.2.206"⟩, ⟨"29.244", "8.2.207"⟩, ⟨"29.244", "8.2.209"⟩, ⟨"29.244", "8.2.214"⟩, ⟨"29.244", "8.2.217"⟩, ⟨"29.244", "8.2.219"⟩, ⟨"29.244", "8.2.225"⟩, ⟨"29.244", "8.2.235"⟩, ⟨"29.244", "8.2.236"⟩, ⟨"29.244", "8.2.240"⟩, ⟨"29.244", "8.2.241"⟩, ⟨"29.244", "8.2.242"⟩, ⟨"29.244", "8.2.246"⟩, ⟨"29.244", "8.2.248"⟩, ⟨"29.244", "8.2.262"⟩, ⟨"29.244", "8.2.268"⟩, ⟨"29.244", "8.2.270"⟩, ⟨"29.244", "8.2.276"⟩, ⟨"29.244", "8.2.278"⟩, ⟨"29.244", "8.2.282"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.row ∈ allMustRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ type := 44, content := [2, 0] }, { clause := "8.2.26", type := 44, holds := oneAction }⟩
  broken := ⟨{ type := 44, content := [6, 0] }, { clause := "8.2.26", type := 44, holds := oneAction }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesAreAsTheTextWants.watch : Watch valuesAreAsTheTextWants where read := observe (checkedBy .must allMustRows)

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
redirect to a port with a UP function that announced it; combine FSSM with MBSU, DUPL with DROP, FORW, BUFF or NOCP, EDRT with FORW, DDPN with DROP or BUFF; send a metric from 0 to 100; ask for a C-TAG, an S-TAG or both.
GTP-U over IPv4 and IPv6 at once has its own condition, in `bothGtpuFamiliesMayBeAsked`; the range of a weight is a duty, in `furtherValuesAreAsTheTextWants`. -/
abbrev valuesMayBeSo : Rule (IeChecked .may) where
  sources := [⟨"29.244", "8.2.4"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.34"⟩, ⟨"29.244", "8.2.56"⟩,
    ⟨"29.244", "8.2.86"⟩, ⟨"29.244", "8.2.94"⟩, ⟨"29.244", "8.2.95"⟩, ⟨"29.244", "8.2.101"⟩, ⟨"29.244", "8.2.127"⟩, ⟨"29.244", "8.2.129"⟩, ⟨"29.244", "8.2.135"⟩, ⟨"29.244", "8.2.137"⟩, ⟨"29.244", "8.2.145"⟩, ⟨"29.244", "8.2.167"⟩, ⟨"29.244", "8.2.168"⟩, ⟨"29.244", "8.2.169"⟩, ⟨"29.244", "8.2.171"⟩, ⟨"29.244", "8.2.177"⟩, ⟨"29.244", "8.2.196"⟩, ⟨"29.244", "8.2.199"⟩, ⟨"29.244", "8.2.225"⟩, ⟨"29.244", "8.2.240"⟩, ⟨"29.244", "8.2.246"⟩, ⟨"29.244", "8.2.250"⟩, ⟨"29.244", "8.2.262"⟩, ⟨"29.244", "8.2.268"⟩, ⟨"29.244", "8.2.270"⟩]
  strength := .may
  actors := ["sender"]
  applies x := x.row ∈ allMayRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ type := 44, content := [0x12, 0] }, { clause := "8.2.26", type := 44, holds := .and (.set "DUPL") (someOf ["DROP", "FORW", "BUFF", "NOCP"]) }⟩
  broken := ⟨{ type := 44, content := [0x02, 0] }, { clause := "8.2.26", type := 44, holds := .and (.set "DUPL") (someOf ["DROP", "FORW", "BUFF", "NOCP"]) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesMayBeSo.watch : Watch valuesMayBeSo where read := observe (checkedBy .may allMayRows)

end FiveG.Pfcp
