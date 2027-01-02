import FiveG.Amf.Communication

/-! What the values of the communication service of the AMF mean: the flags, the enumerations, the causes that are numbers, and attributes that are not there (29.518 6.1.6.2, 6.1.6.3). Each table gives two rules: the sender writes the value that has the meaning, and the receiver takes this meaning from the value. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (meantIn saysWhatIsWanted meaningsRead meaningsIn)

/-! ## Flags -/

/-- The sender who wants to say something with a flag on a transfer, on a notification or on N2 information writes the value that means it (`flagMeanings transferFlags`). Most of these flags are false when they are absent. -/
abbrev flagsOfMessagesAreWrittenWithTheirMeaning : Rule (CommonValue "flags of messages are written with their meaning") where
  sources := [⟨"29.518", "6.1.6.2.8"⟩, ⟨"29.518", "6.1.6.2.14"⟩, ⟨"29.518", "6.1.6.2.16"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.20"⟩, ⟨"29.518", "6.1.6.2.29"⟩, ⟨"29.518", "6.1.6.2.52"⟩, ⟨"29.518", "6.1.6.2.69"⟩,
    ⟨"29.518", "6.1.6.2.70"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (flagMeanings transferFlags) x).isEmpty
  demands x := saysWhatIsWanted (flagMeanings transferFlags) x
  respected := { type := "N1N2MessageTransferReqData", value := readJson "{\"skipInd\":true}", known := [("meaning of skipInd", "the N1 message is not sent to an idle UE")] }
  broken := { type := "N1N2MessageTransferReqData", value := readJson "{}", known := [("meaning of skipInd", "the N1 message is not sent to an idle UE")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfMessagesAreWrittenWithTheirMeaning.watch : Watch flagsOfMessagesAreWrittenWithTheirMeaning where read := commValues "flags of messages are written with their meaning"

/-- The receiver takes from a flag on a transfer, on a notification or on N2 information what the table says (`flagMeanings transferFlags`). Most of these flags are false when they are absent. -/
abbrev flagsOfMessagesAreReadWithTheirMeaning : Rule (CommonConclusion "flags of messages are read with their meaning") where
  sources := [⟨"29.518", "6.1.6.2.8"⟩, ⟨"29.518", "6.1.6.2.14"⟩, ⟨"29.518", "6.1.6.2.16"⟩, ⟨"29.518", "6.1.6.2.18"⟩, ⟨"29.518", "6.1.6.2.20"⟩, ⟨"29.518", "6.1.6.2.29"⟩, ⟨"29.518", "6.1.6.2.52"⟩, ⟨"29.518", "6.1.6.2.69"⟩,
    ⟨"29.518", "6.1.6.2.70"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (flagMeanings transferFlags) x).isEmpty
  demands x := (meaningsRead (flagMeanings transferFlags) x).any fun m => x.result == m.says
  respected := { type := "N1N2MessageTransferReqData", value := readJson "{}", field := "extBufSupport", result := "extended buffering does not apply" }
  broken := { type := "N1N2MessageTransferReqData", value := readJson "{}", field := "extBufSupport", result := "extended buffering applies" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfMessagesAreReadWithTheirMeaning.watch : Watch flagsOfMessagesAreReadWithTheirMeaning where read := commonConclusions "flags of messages are read with their meaning"

/-- The sender who wants to say something with a flag in the context of a UE writes the value that means it (`flagMeanings contextFlags`). -/
abbrev flagsOfContextsAreWrittenWithTheirMeaning : Rule (CommonValue "flags of contexts are written with their meaning") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.64"⟩, ⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meantIn (flagMeanings contextFlags) x).isEmpty
  demands x := saysWhatIsWanted (flagMeanings contextFlags) x
  respected := { type := "PduSessionContext", value := readJson "{\"maPduSession\":true}", known := [("meaning of maPduSession", "the PDU session is a multi-access one")] }
  broken := { type := "PduSessionContext", value := readJson "{\"maPduSession\":false}", known := [("meaning of maPduSession", "the PDU session is a multi-access one")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfContextsAreWrittenWithTheirMeaning.watch : Watch flagsOfContextsAreWrittenWithTheirMeaning where read := commValues "flags of contexts are written with their meaning"

/-- The receiver takes from a flag in the context of a UE what the table says (`flagMeanings contextFlags`). -/
abbrev flagsOfContextsAreReadWithTheirMeaning : Rule (CommonConclusion "flags of contexts are read with their meaning") where
  sources := [⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.34"⟩, ⟨"29.518", "6.1.6.2.37"⟩, ⟨"29.518", "6.1.6.2.64"⟩, ⟨"29.518", "6.1.6.2.65"⟩, ⟨"29.518", "6.1.6.2.66"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meaningsRead (flagMeanings contextFlags) x).isEmpty
  demands x := (meaningsRead (flagMeanings contextFlags) x).any fun m => x.result == m.says
  respected := { type := "EcRestrictionDataWb", value := readJson "{\"ecModeBRestricted\":true}", field := "ecModeARestricted", result := "enhanced coverage mode A is not restricted" }
  broken := { type := "EcRestrictionDataWb", value := readJson "{\"ecModeBRestricted\":true}", field := "ecModeARestricted", result := "enhanced coverage mode A is restricted" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfContextsAreReadWithTheirMeaning.watch : Watch flagsOfContextsAreReadWithTheirMeaning where read := commonConclusions "flags of contexts are read with their meaning"

/-! ## Enumerations -/

/-- The sender who wants to say something with a value of an enumeration on messages, transfers and notifications writes the value that means it (`meaningsIn messageEnumerations`). -/
abbrev valuesOfMessagesAreWrittenWithTheirMeaning : Rule (CommonValue "values of messages are written with their meaning") where
  sources := [⟨"29.518", "6.1.6.3.3"⟩, ⟨"29.518", "6.1.6.3.4"⟩, ⟨"29.518", "6.1.6.3.5"⟩, ⟨"29.518", "6.1.6.3.6"⟩, ⟨"29.518", "6.1.6.3.7"⟩, ⟨"29.518", "6.1.6.3.8"⟩, ⟨"29.518", "6.1.6.3.16"⟩, ⟨"29.518", "6.1.6.3.17"⟩,
    ⟨"29.518", "6.1.6.3.18"⟩, ⟨"29.518", "6.1.6.3.26"⟩, ⟨"29.518", "6.1.6.3.28"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (meaningsIn messageEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn messageEnumerations) x
  respected := { type := "RatSelector", value := readJson "\"NR\"", known := [("meaning", "only gNBs are to be reached")] }
  broken := { type := "RatSelector", value := readJson "\"E-UTRA\"", known := [("meaning", "only gNBs are to be reached")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfMessagesAreWrittenWithTheirMeaning.watch : Watch valuesOfMessagesAreWrittenWithTheirMeaning where read := commValues "values of messages are written with their meaning"

/-- The receiver takes from a value of an enumeration on messages, transfers and notifications what the table says (`meaningsIn messageEnumerations`). -/
abbrev valuesOfMessagesAreReadWithTheirMeaning : Rule (CommonConclusion "values of messages are read with their meaning") where
  sources := [⟨"29.518", "6.1.6.3.3"⟩, ⟨"29.518", "6.1.6.3.4"⟩, ⟨"29.518", "6.1.6.3.5"⟩, ⟨"29.518", "6.1.6.3.6"⟩, ⟨"29.518", "6.1.6.3.7"⟩, ⟨"29.518", "6.1.6.3.8"⟩, ⟨"29.518", "6.1.6.3.16"⟩, ⟨"29.518", "6.1.6.3.17"⟩,
    ⟨"29.518", "6.1.6.3.18"⟩, ⟨"29.518", "6.1.6.3.26"⟩, ⟨"29.518", "6.1.6.3.28"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (meaningsIn messageEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn messageEnumerations) x).any fun m => x.result == m.says
  respected := { type := "N2InfoNotifyReason", value := readJson "\"HANDOVER_COMPLETED\"", field := "", result := "the handover was completed with success" }
  broken := { type := "N2InfoNotifyReason", value := readJson "\"HANDOVER_COMPLETED\"", field := "", result := "the handover failed" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfMessagesAreReadWithTheirMeaning.watch : Watch valuesOfMessagesAreReadWithTheirMeaning where read := commonConclusions "values of messages are read with their meaning"

/-- A value of an enumeration on messages, transfers and notifications is one of those in its table (`messageEnumerations`). -/
abbrev valuesOfMessagesAreInTheirTable : Rule (CommonValue "values of messages are in their table") where
  sources := [⟨"29.518", "6.1.6.3.3"⟩, ⟨"29.518", "6.1.6.3.4"⟩, ⟨"29.518", "6.1.6.3.5"⟩, ⟨"29.518", "6.1.6.3.6"⟩, ⟨"29.518", "6.1.6.3.7"⟩, ⟨"29.518", "6.1.6.3.8"⟩, ⟨"29.518", "6.1.6.3.16"⟩, ⟨"29.518", "6.1.6.3.17"⟩,
    ⟨"29.518", "6.1.6.3.18"⟩, ⟨"29.518", "6.1.6.3.26"⟩, ⟨"29.518", "6.1.6.3.28"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := messageEnumerations.any fun e => e.name == x.type
  demands x := commBook.fitsType x.type x.value
  respected := { type := "N1MessageClass", value := readJson "\"UPP-CM\"" }
  broken := { type := "N1MessageClass", value := readJson "\"RRC\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfMessagesAreInTheirTable.watch : Watch valuesOfMessagesAreInTheirTable where read := commValues "values of messages are in their table"

/-- The sender who wants to say something with a value of an enumeration on the context of a UE writes the value that means it (`meaningsIn contextEnumerations`). -/
abbrev valuesOfContextsAreWrittenWithTheirMeaning : Rule (CommonValue "values of contexts are written with their meaning") where
  sources := [⟨"29.518", "6.1.6.3.9"⟩, ⟨"29.518", "6.1.6.3.10"⟩, ⟨"29.518", "6.1.6.3.12"⟩, ⟨"29.518", "6.1.6.3.13"⟩, ⟨"29.518", "6.1.6.3.14"⟩, ⟨"29.518", "6.1.6.3.15"⟩, ⟨"29.518", "6.1.6.3.19"⟩, ⟨"29.518", "6.1.6.3.20"⟩,
    ⟨"29.518", "6.1.6.3.21"⟩, ⟨"29.518", "6.1.6.3.22"⟩, ⟨"29.518", "6.1.6.3.23"⟩, ⟨"29.518", "6.1.6.3.24"⟩, ⟨"29.518", "6.1.6.3.25"⟩, ⟨"29.518", "6.1.6.3.27"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meantIn (meaningsIn contextEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn contextEnumerations) x
  respected := { type := "ScType", value := readJson "\"MAPPED\"", known := [("meaning", "a mapped security context")] }
  broken := { type := "ScType", value := readJson "\"NATIVE\"", known := [("meaning", "a mapped security context")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfContextsAreWrittenWithTheirMeaning.watch : Watch valuesOfContextsAreWrittenWithTheirMeaning where read := commValues "values of contexts are written with their meaning"

/-- The receiver takes from a value of an enumeration on the context of a UE what the table says (`meaningsIn contextEnumerations`). -/
abbrev valuesOfContextsAreReadWithTheirMeaning : Rule (CommonConclusion "values of contexts are read with their meaning") where
  sources := [⟨"29.518", "6.1.6.3.9"⟩, ⟨"29.518", "6.1.6.3.10"⟩, ⟨"29.518", "6.1.6.3.12"⟩, ⟨"29.518", "6.1.6.3.13"⟩, ⟨"29.518", "6.1.6.3.14"⟩, ⟨"29.518", "6.1.6.3.15"⟩, ⟨"29.518", "6.1.6.3.19"⟩, ⟨"29.518", "6.1.6.3.20"⟩,
    ⟨"29.518", "6.1.6.3.21"⟩, ⟨"29.518", "6.1.6.3.22"⟩, ⟨"29.518", "6.1.6.3.23"⟩, ⟨"29.518", "6.1.6.3.24"⟩, ⟨"29.518", "6.1.6.3.25"⟩, ⟨"29.518", "6.1.6.3.27"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !(meaningsRead (meaningsIn contextEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn contextEnumerations) x).any fun m => x.result == m.says
  respected := { type := "CipheringAlgorithm", value := readJson "\"NEA0\"", field := "", result := "no ciphering" }
  broken := { type := "CipheringAlgorithm", value := readJson "\"NEA0\"", field := "", result := "ciphering with AES of 128 bits" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfContextsAreReadWithTheirMeaning.watch : Watch valuesOfContextsAreReadWithTheirMeaning where read := commonConclusions "values of contexts are read with their meaning"

/-- A value of an enumeration on the context of a UE is one of those in its table (`contextEnumerations`). -/
abbrev valuesOfContextsAreInTheirTable : Rule (CommonValue "values of contexts are in their table") where
  sources := [⟨"29.518", "6.1.6.3.9"⟩, ⟨"29.518", "6.1.6.3.10"⟩, ⟨"29.518", "6.1.6.3.12"⟩, ⟨"29.518", "6.1.6.3.13"⟩, ⟨"29.518", "6.1.6.3.14"⟩, ⟨"29.518", "6.1.6.3.15"⟩, ⟨"29.518", "6.1.6.3.19"⟩, ⟨"29.518", "6.1.6.3.20"⟩,
    ⟨"29.518", "6.1.6.3.21"⟩, ⟨"29.518", "6.1.6.3.22"⟩, ⟨"29.518", "6.1.6.3.23"⟩, ⟨"29.518", "6.1.6.3.24"⟩, ⟨"29.518", "6.1.6.3.25"⟩, ⟨"29.518", "6.1.6.3.27"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := contextEnumerations.any fun e => e.name == x.type
  demands x := commBook.fitsType x.type x.value
  respected := { type := "KeyAmfType", value := readJson "\"KPRIMEAMF\"" }
  broken := { type := "KeyAmfType", value := readJson "\"KGNB\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfContextsAreInTheirTable.watch : Watch valuesOfContextsAreInTheirTable where read := commValues "values of contexts are in their table"

/-! ## Causes and absent attributes -/

/-- The sender who wants to say something with an attribute that it leaves out, or with the cause of an error on a warning message writes the value that means it (`otherMeanings`). No list of GUAMIs: every GUAMI of the AMF; no restriction data: enhanced coverage is not restricted in WB-N1 mode; no time of validity: the parameters do not expire. -/
abbrev absencesAndCausesAreWrittenWithTheirMeaning : Rule (CommonValue "absences and causes are written with their meaning") where
  sources := [⟨"29.518", "6.1.6.2.2"⟩, ⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.47"⟩, ⟨"29.518", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meantIn (otherMeanings) x).isEmpty
  demands x := saysWhatIsWanted (otherMeanings) x
  respected := { type := "PWSErrorData", value := readJson "{\"namfCause\":4}", known := [("meaning of namfCause", "the tracking area is not valid")] }
  broken := { type := "PWSErrorData", value := readJson "{\"namfCause\":5}", known := [("meaning of namfCause", "the tracking area is not valid")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absencesAndCausesAreWrittenWithTheirMeaning.watch : Watch absencesAndCausesAreWrittenWithTheirMeaning where read := commValues "absences and causes are written with their meaning"

/-- The receiver takes from an attribute that it leaves out, or with the cause of an error on a warning message what the table says (`otherMeanings`). No list of GUAMIs: every GUAMI of the AMF; no restriction data: enhanced coverage is not restricted in WB-N1 mode; no time of validity: the parameters do not expire. -/
abbrev absencesAndCausesAreReadWithTheirMeaning : Rule (CommonConclusion "absences and causes are read with their meaning") where
  sources := [⟨"29.518", "6.1.6.2.2"⟩, ⟨"29.518", "6.1.6.2.25"⟩, ⟨"29.518", "6.1.6.2.47"⟩, ⟨"29.518", "6.1.6.2.68"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !(meaningsRead (otherMeanings) x).isEmpty
  demands x := (meaningsRead (otherMeanings) x).any fun m => x.result == m.says
  respected := { type := "SubscriptionData", value := readJson "{\"amfStatusUri\":\"https://smf1.example.com/n\"}", field := "guamiList", result := "the status of every GUAMI of the AMF is subscribed to" }
  broken := { type := "SubscriptionData", value := readJson "{\"amfStatusUri\":\"https://smf1.example.com/n\"}", field := "guamiList", result := "no status is subscribed to" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absencesAndCausesAreReadWithTheirMeaning.watch : Watch absencesAndCausesAreReadWithTheirMeaning where read := commonConclusions "absences and causes are read with their meaning"

/-- A value of a simple type of the service has the form of its table (`commSimpleTypes`): numbers within their bounds, an identity of an OMC of 1 to 20 characters, and base64 for the types that carry information elements of 24.501. -/
abbrev simpleTypesHaveTheirForm : Rule (CommonValue "simple types have their form") where
  sources := [⟨"29.518", "6.1.6.3.1"⟩, ⟨"29.518", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := commSimpleTypes.any fun (t, _) => t == x.type
  demands x := commBook.fitsType x.type x.value
  respected := { type := "Ppi", value := readJson "7" }
  broken := { type := "Ppi", value := readJson "8" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def simpleTypesHaveTheirForm.watch : Watch simpleTypesHaveTheirForm where read := commValues "simple types have their form"

/-- A value of a type that carries an information element of 24.501 has the octets of this element in base64, as `encodedElements` names it: those of the capability, of the DRX parameters, of the classmark, of the codecs or of the UE policy container. Octets start at the first octet of the element. -/
abbrev encodedElementsAreThoseOfTheirType : Rule (CommonValue "encoded elements are those of their type") where
  sources := [⟨"29.518", "6.1.6.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := encodedElements.any (fun (t, n, _) => t == x.type && !(x.knows n).isEmpty)
  demands x := encodedElements.any fun (t, n, _) => t == x.type && (x.knows n).contains (x.text)
  respected := { type := "DrxParameter", value := readJson "\"UQEC\"", known := [("5GS DRX Parameters", "UQEC")] }
  broken := { type := "DrxParameter", value := readJson "\"UQED\"", known := [("5GS DRX Parameters", "UQEC")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encodedElementsAreThoseOfTheirType.watch : Watch encodedElementsAreThoseOfTheirType where read := commValues "encoded elements are those of their type"

end FiveG.Amf
