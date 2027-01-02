import FiveG.Nas.State.Policy

/-! More demands on the coding of elements (24.501 9.11.3.51, 9.11.3.54, 9.11.3.86, D.6.8) -/
namespace FiveG.Nas

def writesDnnCriterion := genCause "the network writes a SOR-CMCI rule whose criterion type is DNN"
def dnnWithoutIei := genDeed "codes the criterion value as a DNN element of 9.11.2.1B without its first octet: the length, then the value"
def sendsCapabilityToUe := genCause "the AMF sends to the UE the UE security capability that it holds for it"
def lateOctetsCame := fact "having received some of octets 7 to 10 in the UE security capability"
def givesLateOctetsBack := genDeed "includes these octets of 7 to 10 with the values received"
def readsCapability := genCause "a node reads the algorithms in a UE security capability"
def capabilityWithoutEutra := fact "reading the capability of a UE without any algorithm for AS security over E-UTRA connected to 5GCN"
def capabilityWithEutra := fact "reading the capability of a UE with some algorithm for AS security over E-UTRA connected to 5GCN"
def readsFromOctet5 := genDeed "takes the bits of octets 5 to 10 into account"
def readsFromOctet7 := genDeed "takes the bits of octets 7 to 10 into account"
def writesCagEntry := genCause "the network writes an entry of the Extended CAG information list"
def entryWithoutCagId := fact "writing the entry of a PLMN for which no CAG-ID is allowed"
def entryWithPlainCagId := fact "writing the entry of a PLMN with CAG-IDs that have no additional information"
def entryLengthFour := genDeed "sets the length of entry contents to 4"
def cagIdAsIn23003 := genDeed "codes each of these CAG-IDs on 32 bits, as the CAG-Identifier of 23.003"
def writesMccPair := genCause "the PCF writes an MCC pair in a VPS URSP configuration"
def mccDigitsInBcd := genDeed "codes each digit of the two MCCs as a decimal digit from 0 to 9 on its four bits, as annex A of E.212 says"

def dnnCriterionCodingCases : List StepCase :=
  [([], [], [dnnWithoutIei])]

/-- The criterion value of a SOR-CMCI rule for a DNN has the coding of the DNN element of 9.11.2.1B, IEI left out. -/
abbrev dnnCriterionCoding : Rule (Step writesDnnCriterion) where
  sources := [⟨"24.501", "9.11.3.51"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase dnnCriterionCodingCases
  demands x := x.done = true
  respected := { facts := [], deed := dnnWithoutIei, done := true }
  broken := { facts := [], deed := dnnWithoutIei, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnCriterionCoding.watch : Watch dnnCriterionCoding where read := fun es => onlyAbout (dnnCriterionCodingCases.flatMap (·.2.2)) (networkSteps writesDnnCriterion .whole es)

def lateOctetsGoBackCases : List StepCase :=
  [([lateOctetsCame], [], [givesLateOctetsBack])]

/-- The AMF that was given octets 7 to 10 of the UE security capability, or some of them, sends them to the UE as they came. -/
abbrev lateOctetsGoBack : Rule (Step sendsCapabilityToUe) where
  sources := [⟨"24.501", "9.11.3.54"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase lateOctetsGoBackCases
  demands x := x.done = true
  respected := { facts := [(lateOctetsCame, true)], deed := givesLateOctetsBack, done := true }
  broken := { facts := [(lateOctetsCame, true)], deed := givesLateOctetsBack, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateOctetsGoBack.watch : Watch lateOctetsGoBack where read := fun es => onlyAbout (lateOctetsGoBackCases.flatMap (·.2.2)) (networkSteps sendsCapabilityToUe .whole es)

def spareCapabilityIgnoredCases : List StepCase :=
  [([capabilityWithoutEutra], [], [readsFromOctet5]),
   ([capabilityWithEutra], [], [readsFromOctet7])]

/-- A receiver ignores the spare octets of a UE security capability: from octet 5 on for a UE without an algorithm for E-UTRA connected to 5GCN, from octet 7 on for another. -/
abbrev spareCapabilityIgnored : Rule (Step readsCapability) where
  sources := [⟨"24.501", "9.11.3.54"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.inCase spareCapabilityIgnoredCases
  demands x := x.done = false
  respected := { facts := [(capabilityWithoutEutra, true)], deed := readsFromOctet5, done := false }
  broken := { facts := [(capabilityWithoutEutra, true)], deed := readsFromOctet5, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spareCapabilityIgnored.watch : Watch spareCapabilityIgnored where read := fun es => onlyAbout (spareCapabilityIgnoredCases.flatMap (·.2.2)) (ueSteps readsCapability .whole es ++ networkSteps readsCapability .whole es)

def cagEntryCodingCases : List StepCase :=
  [([entryWithoutCagId], [], [entryLengthFour]),
   ([entryWithPlainCagId], [], [cagIdAsIn23003])]

/-- An entry without an allowed CAG-ID has 4 as its length, and a CAG-ID without additional information has the coding that 23.003 gives to a CAG-Identifier. -/
abbrev cagEntryCoding : Rule (Step writesCagEntry) where
  sources := [⟨"24.501", "9.11.3.86"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase cagEntryCodingCases
  demands x := x.done = true
  respected := { facts := [(entryWithoutCagId, true)], deed := entryLengthFour, done := true }
  broken := { facts := [(entryWithoutCagId, true)], deed := entryLengthFour, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagEntryCoding.watch : Watch cagEntryCoding where read := fun es => onlyAbout (cagEntryCodingCases.flatMap (·.2.2)) (networkSteps writesCagEntry .whole es)

def mccPairCodingCases : List StepCase :=
  [([], [], [mccDigitsInBcd])]

/-- The two MCCs of an MCC pair are coded as E.212 says: each half octet is a decimal digit. -/
abbrev mccPairCoding : Rule (Step writesMccPair) where
  sources := [⟨"24.501", "D.6.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase mccPairCodingCases
  demands x := x.done = true
  respected := { facts := [], deed := mccDigitsInBcd, done := true }
  broken := { facts := [], deed := mccDigitsInBcd, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mccPairCoding.watch : Watch mccPairCoding where read := fun es => onlyAbout (mccPairCodingCases.flatMap (·.2.2)) (pcfSteps writesMccPair .whole es)

end FiveG.Nas
