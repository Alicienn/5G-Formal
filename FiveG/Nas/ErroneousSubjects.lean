import FiveG.Nas.Subjects
import FiveG.Nas.ErroneousData

/-! The subjects of the unknown, unforeseen and erroneous protocol data (24.501 7): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- UEs that receive a message too short or with a wrong identity. -/
def erroneousUeIdentityScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ on (receives .gpp ([0x7e, 0x00])) [ignores theMessage] [appliesHandling "7.3.1", appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xcb 5 255))) [ignores theMessage] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc2 5 0))) [ignores theMessage] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 4000 "UE4" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xd3 0 1))) [ignores theMessage] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xd3 16 1))) [ignores theMessage] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 6000 "UE6" (know [isUe, repeatsAccepted] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xcb 5 1))) [sends .gpp (ulTransport (sessionMessage 0xcc 5 1))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 7000 "UE7" (know [isUe, repeatsRejected] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xcb 5 1))) [sends .gpp (ulTransport (sessionMessage 0xcd 5 1 [26]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 8000 "UE8" (know [isUe] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xcb 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 9000 "UE9" (know [isUe, repeatsAccepted] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xd3 5 1 [36]))) [sends .gpp (ulTransport (sessionMessage 0xd4 5 1))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 10000 "UE10" (know [isUe] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xd3 5 1 [36]))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 11000 "UE11" (know [isUe] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xca 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 12000 "UE12" (know [isUe] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xd2 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 13000 "UE13" (know [isUe] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc2 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 14000 "UE14" (know [isUe] ++ lack [ptiInUse]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc3 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 15000 "UE15" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [81]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 16000 "UE16" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc7 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [81]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 17000 "UE17" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xd8 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 1 [81]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 18000 "UE18" (know [isUe, sessionInactive]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0) ([0x12, 5]))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [43]) ([0x12, 5]))] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)

def erroneousUeIdentitySubject : Subject where
  title := "NAS: erroneous messages, the UE, length and identities"
  members := [⟨checksInOrder.watch⟩, ⟨ueIgnoresMessage.watch⟩, ⟨ueAnswersIdentities.watch⟩]
  scenario := erroneousUeIdentityScenario
  together := Or.inr (by decide +kernel)

/-- UEs that receive a message of an unknown type, or with a wrong mandatory information element. -/
def erroneousUeTypeScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xff 5 0))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [97]) ([0x12, 5]))] [appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ on (receives .gpp (otherMessage 0x7f)) [sends .gpp (mmStatus 97)] [appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 3000 "UE3" (know [isUe, hasFault wrongState]
    ++ on (receives .gpp (registrationAccept 1)) [sends .gpp (mmStatus 98)] [appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 4000 "UE4" (know [isUe, hasFault missingMandatory]
    ++ on (receives .gpp (registrationAccept 1)) [sends .gpp (mmStatus 96)] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 5000 "UE5" (know [isUe, hasFault missingMandatory]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [96]) ([0x12, 5]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 6000 "UE6" (know [isUe, hasFault incorrectMandatory]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc2 5 1))) [sends .gpp (ulTransport (sessionMessage 0xd1 5 2 [0x59, 96]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 7000 "UE7" (know [isUe, hasFault incorrectMandatory]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xd3 5 1 [36]))) [sends .gpp (ulTransport (sessionMessage 0xd4 5 1 [0x59, 96]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 8000 "UE8" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc3 5 0))) [ignores theMessage] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 9000 "UE9" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xca 5 0))) [ignores theMessage] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 10000 "UE10" (know [isUe]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xd2 5 0))) [ignores theMessage] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 11000 "UE11" (know [isUe, hasFault wrongState]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [98]) ([0x12, 5]))] [appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 12000 "UE12" (know [isUe, hasFault imperativeError]
    ++ on (receives .gpp (registrationAccept 1)) [sends .gpp (mmStatus 96)] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 13000 "UE13" (know [isUe, hasFault imperativeError]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [96]) ([0x12, 5]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 14000 "UE14" (know [isUe, hasFault incorrectMandatory]
    ++ on (receives .gpp (registrationAccept 1)) [sends .gpp (mmStatus 96)] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 15000 "UE15" (know [isUe, hasFault incorrectMandatory]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [96]) ([0x12, 5]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 16000 "UE16" (know [isUe, hasFault unknownComprehension]
    ++ on (receives .gpp (registrationAccept 1)) [sends .gpp (mmStatus 96)] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 17000 "UE17" (know [isUe, hasFault unknownComprehension]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [96]) ([0x12, 5]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 18000 "UE18" (know [isUe, hasFault outOfSequenceComprehension]
    ++ on (receives .gpp (registrationAccept 1)) [sends .gpp (mmStatus 96)] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 19000 "UE19" (know [isUe, hasFault outOfSequenceComprehension]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [96]) ([0x12, 5]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)

def erroneousUeTypeSubject : Subject where
  title := "NAS: erroneous messages, the UE, type and mandatory part"
  members := [⟨ueReturnsStatus.watch⟩, ⟨ueAnswersMandatoryFault.watch⟩]
  scenario := erroneousUeTypeScenario
  together := Or.inr (by decide +kernel)

/-- UEs that receive a message with another fault of clause 7. -/
def erroneousUeContentScenario : List Event :=
  story 1000 "UE1" (know [isUe, hasFault missingConditional]
    ++ on (receives .gpp (registrationAccept 1)) [ignores theMessage, sends .gpp (mmStatus 100)] [appliesHandling "7.8"] ++ ends)
  ++ story 2000 "UE2" (know [isUe, hasFault missingConditional]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [ignores theMessage, sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [100]) ([0x12, 5]))] [appliesHandling "7.8"] ++ ends)
  ++ story 3000 "UE3" (know [isUe, hasFault (inContainer unexpectedConditional)]
    ++ on (receives .gpp (registrationAccept 1)) [ignores theMessage, sends .gpp (mmStatus 100)] [appliesHandling "7.8"] ++ ends)
  ++ story 4000 "UE4" (know [isUe, hasFault (inContainer unexpectedConditional)]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [ignores theMessage, sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [100]) ([0x12, 5]))] [appliesHandling "7.8"] ++ ends)
  ++ story 5000 "UE5" (know [isUe, hasFault semanticFault]
    ++ on (receives .gpp (registrationAccept 1)) [ignores theMessage, sends .gpp (mmStatus 95)] ++ ends)
  ++ story 6000 "UE6" (know [isUe, hasFault semanticFault]
    ++ on (receives .gpp (dlTransport (sessionMessage 0xc5 5 0))) [ignores theMessage, sends .gpp (ulTransport (sessionMessage 0xd6 5 0 [95]) ([0x12, 5]))] ++ ends)
  ++ story 7000 "UE7" (know [isUe, hasFault semanticFault, reactionForeseen]
    ++ on (receives .gpp (registrationAccept 1)) [reactsAsForeseen] ++ ends)
  ++ story 8000 "UE8" (know [isUe, hasFault unknownIe, hasFault outOfSequenceIe, hasFault incorrectOptional, hasFault repeatedIe, hasFault specifiedRepetition, hasFault beyondLimit]
    ++ on (receives .gpp (registrationAccept 1)) [ignores (ieOf unknownIe), ignores (ieOf outOfSequenceIe), treatsAsAbsent incorrectOptional, handlesOnly firstOccurrence, ignores laterRepetitions, handlesOnly specifiedRepetitions, handlesOnly upToLimit, ignores excessRepetitions] ++ ends)
  ++ story 9000 "UE9" (know [isUe, hasFault (inContainer unknownIe), hasFault (inContainer outOfSequenceIe), hasFault (inContainer incorrectOptional), hasFault (inContainer repeatedIe), hasFault (inContainer specifiedRepetition), hasFault (inContainer beyondLimit)]
    ++ on (receives .gpp (registrationAccept 1)) [ignores (ieOf (inContainer unknownIe)), ignores (ieOf (inContainer outOfSequenceIe)), treatsAsAbsent (inContainer incorrectOptional), handlesOnly firstOccurrence, ignores laterRepetitions, handlesOnly specifiedRepetitions, handlesOnly upToLimit, ignores excessRepetitions] ++ ends)

def erroneousUeContentSubject : Subject where
  title := "NAS: erroneous messages, the UE, contents"
  members := [⟨ueIgnoresMessage.watch⟩, ⟨ueReturnsStatus.watch⟩, ⟨ueReactsAsForeseen.watch⟩, ⟨ueIgnoresElements.watch⟩, ⟨mayReportError.watch⟩]
  scenario := erroneousUeContentScenario
  together := Or.inr (by decide +kernel)

/-- AMFs that receive a message too short or with a wrong identity. -/
def erroneousNetworkIdentityScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork]
    ++ on (receives .gpp ([0x7e, 0x00])) [ignores theMessage] [appliesHandling "7.3.1", appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc1 5 255))) [ignores theMessage] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 3000 "AMF3" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc6 16 0))) [ignores theMessage] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 4000 "AMF4" (know [isNetwork] ++ lack [sessionExists]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc6 5 0))) [ignores theMessage] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 5000 "AMF5" (know [isNetwork] ++ lack [ptiInUse]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xcc 5 1))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 6000 "AMF6" (know [isNetwork] ++ lack [ptiInUse]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xcc 5 0))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 0 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 7000 "AMF7" (know [isNetwork] ++ lack [ptiInUse]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xd4 5 1))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 8000 "AMF8" (know [isNetwork] ++ lack [ptiInUse]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xd4 5 0))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 0 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 9000 "AMF9" (know [isNetwork] ++ lack [ptiInUse]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xcd 5 1))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 1 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 10000 "AMF10" (know [isNetwork] ++ lack [ptiInUse]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xcd 5 0))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 0 [47]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 11000 "AMF11" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc6 5 1))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 1 [81]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 12000 "AMF12" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xd9 5 1))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 1 [81]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 13000 "AMF13" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc1 5 0))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 0 [81]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 14000 "AMF14" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc9 5 0))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 0 [81]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 15000 "AMF15" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xd1 5 0))) [sends .gpp (dlTransport (sessionMessage 0xd6 5 0 [81]) ([0x12, 5]))] [appliesHandling "7.3.2", appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 16000 "AMF16" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc9 0 1))) [sends .gpp (dlTransport (sessionMessage 0xca 0 1 [43]) ([0x12, 0]))] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 17000 "AMF17" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc9 16 1))) [sends .gpp (dlTransport (sessionMessage 0xca 16 1 [43]) ([0x12, 16]))] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 18000 "AMF18" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xd1 0 1))) [sends .gpp (dlTransport (sessionMessage 0xd2 0 1 [43]) ([0x12, 0]))] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 19000 "AMF19" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xd1 16 1))) [sends .gpp (dlTransport (sessionMessage 0xd2 16 1 [43]) ([0x12, 16]))] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 20000 "AMF20" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc1 1 1) ([0x12, 0]))) [sends .gpp (dlTransport [] [0x58, 90])] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 21000 "AMF21" (know [isNetwork]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc1 1 1) ([0x12, 16]))) [sends .gpp (dlTransport [] [0x58, 90])] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 22000 "AMF22" (know [isNetwork] ++ lack [sessionExists]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xcc 5 1) ([0x12, 5]))) [ignores theMessage, sends .gpp (dlTransport [] [0x58, 90])] [appliesHandling "7.4", appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)

def erroneousNetworkIdentitySubject : Subject where
  title := "NAS: erroneous messages, the network, length and identities"
  members := [⟨checksInOrder.watch⟩, ⟨networkIgnoresMessage.watch⟩, ⟨networkAnswersIdentities.watch⟩]
  scenario := erroneousNetworkIdentityScenario
  together := Or.inr (by decide +kernel)

/-- AMFs that receive a message of an unknown type, or with a wrong mandatory information element. -/
def erroneousNetworkTypeScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork] ++ lack [unsolicited]
    ++ on (receives .gpp (otherMessage 0x7f)) [ignores theMessage, sends .gpp (mmStatus 97)] [appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork] ++ lack [unsolicited]
    ++ on (receives .gpp (sessionMessage 0xff 5 0)) [ignores theMessage, sends .gpp (dlTransport (sessionMessage 0xd6 5 0 [97]) ([0x12, 5]))] [appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 3000 "AMF3" (know [isNetwork, unsolicited]
    ++ on (receives .gpp (otherMessage 0x7f)) [reactsItsWay] [appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 4000 "AMF4" (know [isNetwork, hasFault wrongState]
    ++ on (receives .gpp (otherMessage 0x43)) [reactsItsWay] [appliesHandling "7.5", appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 5000 "AMF5" (know [isNetwork, hasFault missingMandatory]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc1 5 1))) [sends .gpp (dlTransport (sessionMessage 0xc3 5 1 [96]) ([0x12, 5]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 6000 "AMF6" (know [isNetwork, hasFault missingMandatory]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xc9 5 1))) [sends .gpp (dlTransport (sessionMessage 0xca 5 1 [96]) ([0x12, 5]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 7000 "AMF7" (know [isNetwork, hasFault missingMandatory]
    ++ on (receives .gpp (ulTransport (sessionMessage 0xd1 5 1))) [sends .gpp (dlTransport (sessionMessage 0xd2 5 1 [96]) ([0x12, 5]))] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 8000 "AMF8" (know [isNetwork, hasFault missingConditional, thresholdReached]
    ++ on (receives .gpp (registrationRequest 2 suciExample)) [triesToTreat, reactsItsWay] ++ ends)
  ++ story 9000 "AMF9" (know [isNetwork, hasFault missingMandatory]
    ++ on (receives .gpp (otherMessage 0x43)) [triesToTreat] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)
  ++ story 10000 "AMF10" (know [isNetwork, hasFault missingMandatory]
    ++ on (receives .gpp (otherMessage 0x43)) [ignores theMessage, sends .gpp (mmStatus 96)] [appliesHandling "7.6", appliesHandling "7.7", appliesHandling "7.8"] ++ ends)

def erroneousNetworkTypeSubject : Subject where
  title := "NAS: erroneous messages, the network, type and mandatory part"
  members := [⟨networkMayReactItsWay.watch⟩, ⟨networkIgnoresMessage.watch⟩, ⟨networkAnswersMandatoryFault.watch⟩, ⟨networkTreatsOrIgnores.watch⟩, ⟨networkShouldReturnStatus.watch⟩]
  scenario := erroneousNetworkTypeScenario
  together := Or.inr (by decide +kernel)

/-- AMFs that receive a message with another fault of clause 7. -/
def erroneousNetworkContentScenario : List Event :=
  story 1000 "AMF1" (know [isNetwork, hasFault missingConditional]
    ++ on (receives .gpp (otherMessage 0x43)) [ignores theMessage, sends .gpp (mmStatus 100)] [appliesHandling "7.8"] ++ ends)
  ++ story 2000 "AMF2" (know [isNetwork, hasFault semanticFault]
    ++ on (receives .gpp (otherMessage 0x43)) [ignores theMessage] ++ ends)
  ++ story 3000 "AMF3" (know [isNetwork, hasFault semanticFault, reactionForeseen]
    ++ on (receives .gpp (otherMessage 0x43)) [reactsAsForeseen] ++ ends)
  ++ story 4000 "AMF4" (know [isNetwork]
    ++ on (receives .gpp (registrationRequest 2 suciExample)) [] [diagnosesContainer] ++ ends)
  ++ story 5000 "AMF5" (know [isNetwork, hasFault unknownIe, hasFault outOfSequenceIe, hasFault incorrectOptional, hasFault repeatedIe, hasFault specifiedRepetition, hasFault beyondLimit]
    ++ on (receives .gpp (otherMessage 0x43)) [ignores (ieOf unknownIe), ignores (ieOf outOfSequenceIe), treatsAsAbsent incorrectOptional, handlesOnly firstOccurrence, ignores laterRepetitions, handlesOnly specifiedRepetitions, handlesOnly upToLimit, ignores excessRepetitions] ++ ends)
  ++ story 6000 "AMF6" (know [isNetwork, hasFault (inContainer unknownIe), hasFault (inContainer outOfSequenceIe), hasFault (inContainer incorrectOptional), hasFault (inContainer repeatedIe), hasFault (inContainer specifiedRepetition), hasFault (inContainer beyondLimit)]
    ++ on (receives .gpp (otherMessage 0x43)) [ignores (ieOf (inContainer unknownIe)), ignores (ieOf (inContainer outOfSequenceIe)), treatsAsAbsent (inContainer incorrectOptional), handlesOnly firstOccurrence, ignores laterRepetitions, handlesOnly specifiedRepetitions, handlesOnly upToLimit, ignores excessRepetitions] ++ ends)

def erroneousNetworkContentSubject : Subject where
  title := "NAS: erroneous messages, the network, contents"
  members := [⟨networkTreatsOrIgnores.watch⟩, ⟨networkShouldReturnStatus.watch⟩, ⟨networkShouldFollow.watch⟩, ⟨networkReturnsNoStatus.watch⟩, ⟨diagnosesNoContainer.watch⟩,
    ⟨networkIgnoresElements.watch⟩, ⟨networkShouldIgnoreElements.watch⟩, ⟨mayReportError.watch⟩]
  scenario := erroneousNetworkContentScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
