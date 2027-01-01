import FiveG.Nas.Mobility.Vocabulary

/-! More on service gap control, unavailability and LP-WUSPS (24.501 5.3.17, 5.3.26, 5.3.27.3) -/
namespace FiveG.Nas

def updatesSgc := mmCause "the network initiates the generic UE configuration update for a UE that supports service gap control"
def newT3447Value := mmDeed "gives a new T3447 value, for the next start of the timer"
def stopsT3447OfUe := mmDeed "has T3447 stopped in the UE, if it runs"
def connectionGone := mmCause "the N1 NAS signalling connection of the UE ends, as far as service gap control is concerned"
def openedForPaging := fact "one whose connection was for paging"
def openedForInitialNoFollowOn := fact "one whose connection was for an initial registration without follow-on request pending"
def openedForUpdateNoFollowOn := fact "one whose connection was for a mobility and periodic registration update without follow-on request pending and without the Uplink data status IE"
def openedForEmergency := fact "one whose connection was for requests for emergency services"
def openedForExceptionData := fact "one whose connection was for requests for exception data reporting"
def startsGapTimer := mmDeed "starts T3447"
def unavailabilityGivenInRegistration := mmCause "the AMF handles a registration in which the UE gave unavailability information"
def weighsPeriod := mmDeed "takes the duration and the start of the unavailability period given by the UE into account"
def fitsTimersToPeriod := mmDeed "determines the negotiated extended DRX parameters, T3324 and T3512 from the discontinuous coverage maximum time offset, the unavailability period duration and its start"
def lpWuspsRequest := mmCause "the UE fills the Requested LP-WUSPS assistance information IE of a REGISTRATION REQUEST"
def saysLpWuspsSupported := fact "one that says that it supports LP-WUSPS assistance information"
def putsPagingProbability := mmDeed "includes its UE paging probability information"

def mayUpdateT3447Cases : List StepCase :=
  [([], [], [newT3447Value]),
   ([], [], [stopsT3447OfUe])]

/-- By the generic UE configuration update, the network may give the UE a new T3447 value or stop its T3447. -/
abbrev mayUpdateT3447 : Rule (Step updatesSgc) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayUpdateT3447Cases
  demands x := x.done = true
  respected := { facts := [], deed := newT3447Value, done := true }
  broken := { facts := [], deed := newT3447Value, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUpdateT3447.watch : Watch mayUpdateT3447 where read := fun es => onlyAbout (mayUpdateT3447Cases.flatMap (·.2.2)) (networkSteps updatesSgc .whole es)

def ueSparesT3447Cases : List StepCase :=
  [([openedForPaging], [], [startsGapTimer]),
   ([openedForInitialNoFollowOn], [], [startsGapTimer]),
   ([openedForUpdateNoFollowOn], [], [startsGapTimer]),
   ([openedForEmergency], [], [startsGapTimer]),
   ([openedForExceptionData], [], [startsGapTimer])]

/-- The UE does not start T3447 at the release of a connection that was for paging, an initial registration without follow-on request, a mobility and periodic registration update without follow-on request and without Uplink data status IE, emergency services or exception data reporting. -/
abbrev ueSparesT3447 : Rule (Step connectionGone) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSparesT3447Cases
  demands x := x.done = false
  respected := { facts := [(openedForPaging, true)], deed := startsGapTimer, done := false }
  broken := { facts := [(openedForPaging, true)], deed := startsGapTimer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSparesT3447.watch : Watch ueSparesT3447 where read := fun es => onlyAbout (ueSparesT3447Cases.flatMap (·.2.2)) (ueSteps connectionGone .whole es)

/-- The network does not start T3447 when the UE returns to 5GMM-IDLE mode after a connection that was for one of these five reasons. -/
abbrev networkSparesT3447 : Rule (Step connectionGone) where
  sources := [⟨"24.501", "5.3.17"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ueSparesT3447Cases
  demands x := x.done = false
  respected := { facts := [(openedForPaging, true)], deed := startsGapTimer, done := false }
  broken := { facts := [(openedForPaging, true)], deed := startsGapTimer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkSparesT3447.watch : Watch networkSparesT3447 where read := fun es => onlyAbout (ueSparesT3447Cases.flatMap (·.2.2)) (networkSteps connectionGone .whole es)

def mayFitToUnavailabilityCases : List StepCase :=
  [([], [], [weighsPeriod, fitsTimersToPeriod])]

/-- The AMF may take the duration and the start of the unavailability period given by the UE into account, and may determine the extended DRX parameters, T3324 and T3512 that it gives from the maximum time offset, the duration and the start. -/
abbrev mayFitToUnavailability : Rule (Step unavailabilityGivenInRegistration) where
  sources := [⟨"24.501", "5.3.26"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayFitToUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [], deed := weighsPeriod, done := true }
  broken := { facts := [], deed := weighsPeriod, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayFitToUnavailability.watch : Watch mayFitToUnavailability where read := fun es => onlyAbout (mayFitToUnavailabilityCases.flatMap (·.2.2)) (networkSteps unavailabilityGivenInRegistration .whole es)

def mayGivePagingProbabilityCases : List StepCase :=
  [([saysLpWuspsSupported], [], [putsPagingProbability])]

/-- A UE that says that it supports LP-WUSPS assistance information may give its paging probability in the Requested LP-WUSPS assistance information IE. -/
abbrev mayGivePagingProbability : Rule (Step lpWuspsRequest) where
  sources := [⟨"24.501", "5.3.27.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGivePagingProbabilityCases
  demands x := x.done = true
  respected := { facts := [(saysLpWuspsSupported, true)], deed := putsPagingProbability, done := true }
  broken := { facts := [(saysLpWuspsSupported, true)], deed := putsPagingProbability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGivePagingProbability.watch : Watch mayGivePagingProbability where read := fun es => onlyAbout (mayGivePagingProbabilityCases.flatMap (·.2.2)) (ueSteps lpWuspsRequest .whole es)

def t3540GoesOnThenCases : List StepCase :=
  [([t3540Case "b", commandWithoutAck], [], [stops t3540]),
   ([t3540Case "b", commonIsStatus], [], [stops t3540]),
   ([t3540Case "f", commandWithoutAck], [], [stops t3540]),
   ([t3540Case "f", commonIsStatus], [], [stops t3540]),
   ([t3540Case "i", commandWithoutAck], [], [stops t3540]),
   ([t3540Case "i", commonIsStatus], [], [stops t3540])]

/-- In cases b, f and i, neither a CONFIGURATION UPDATE COMMAND without request of acknowledgement nor a 5GMM STATUS makes the UE stop T3540. -/
abbrev t3540GoesOnThen : Rule (Step getsCommonMessage) where
  sources := [⟨"24.501", "5.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3540GoesOnThenCases
  demands x := x.done = false
  respected := { facts := [(t3540Case "b", true), (commandWithoutAck, true)], deed := stops t3540, done := false }
  broken := { facts := [(t3540Case "b", true), (commandWithoutAck, true)], deed := stops t3540, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3540GoesOnThen.watch : Watch t3540GoesOnThen where read := fun es => onlyAbout (t3540GoesOnThenCases.flatMap (·.2.2)) (ueSteps getsCommonMessage .whole es)

end FiveG.Nas
