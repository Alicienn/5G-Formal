import FiveG.SmPolicy.Node

/-! The circumstances that several tables of the services of the AMF name (29.518 6.1.6.2). A condition on the value itself is written with the words of `FiveG/SmPolicy/Conditions.lean`; any other is a text that the sender tells, or that the tables of the service read from the message around the value. A circumstance that only one row names stands in this row. -/
namespace FiveG.Amf

/-! ## Who sends, and what for -/

/-- A feature of the service is supported, so that there is something to tell. -/
def someFeatureSupported : String := "the sender supports a feature of this service"
/-- The sender complies with this version of the specification. -/
def thisRelease : String := "the sender complies with this release"
def bySmf : String := "an SMF sends the message"
/-- An AMF is removed as planned, and the consumer turns to the target AMF for a UE of the one that is not available any more. -/
def plannedRemoval : String := "the UE belongs to an AMF that a planned removal made unavailable, and the request goes to the target AMF"
def plannedRemovalWithUdsf : String := "it is part of a planned removal of an AMF with UDSF"
def severalBroadcastCentres : String := "the network has more than one CBCF or PWS-IWF"

/-! ## Subscriptions and notifications -/

def subscribesToN1 : String := "the subscription is for N1 messages"
def subscribesToN2 : String := "the subscription is for N2 information"
/-- There was no subscription in so many words: the profile of the consumer in the NRF names a default one. -/
def implicitSubscription : String := "the notification rests on an implicit subscription in the NRF"
def n2Handover : String := "it is part of an N2 based handover between NG-RAN nodes"
def slicesAreLost : String := "PDU sessions have slices that are no longer available"
def sessionsAreLost : String := "the target AMF cannot support some PDU sessions, for another reason than their slices"
def smfChanges : String := "the I-SMF or the V-SMF of a PDU session changes or is removed"
/-- The N1 message that is notified belongs to the location services. -/
def forLcs : String := "the N1 message is for a procedure of the location services"
def forPru : String := "the N1 message is for a procedure with a PRU"

/-! ## Transfers -/

/-- The request that is answered has N2 information of this class. -/
def askedClass (name : String) : String := "the request transfers N2 information of the class " ++ name
def ranAnswersExpected : String := "the request asks for the answers of the RAN"
def asksToWait : String := "the AMF asks the consumer to wait before it sends another transfer"
def onlyWhenConnected : String := "the N1 message is to go to the UE only when it is connected"
def ofClassSm : String := "the N1 message or the N2 information is of the class SM"
def lppOrLcsMessage : String := "the N1 message is of the class LPP or LCS"
def nrppaInformation : String := "the N2 information is of the class NRPPa"
def homeRouted : String := "the PDU session is a home-routed one"
def nonRoaming : String := "the PDU session is not a roaming one"
def epsHandoverNewAmf : String := "a handover from EPS to 5GS with a change of the AMF is going on"
def iwkSliceUsed : String := "the initial AMF uses a configured slice for interworking"

/-! ## The context of a UE -/

def emergencyUnauthenticated : String := "the UE is registered for emergency, and its SUPI is not authenticated"
/-- The UE is registered over the other access type and its N2 interface cannot move: the answer to an initial registration has the SUPI alone (case b of 29.518 5.2.2.2.1.1). -/
def onlySupi : String := "the source AMF gives only the SUPI of the UE"
/-- In the answer to an initial registration, the PDU sessions of the access type of the request stay out (case a of 29.518 5.2.2.2.1.1). -/
def sessionsLeftOut : String := "the source AMF leaves out the PDU sessions of the access type asked for"
/-- The context is asked for after an integrity check that failed and an authentication that succeeded (29.518 5.2.2.2.1.2). -/
def afterAuthentication : String := "the context is asked for after a successful authentication of the UE"
/-- The source AMF chose to leave out the radio capabilities: the target AMF supports RACS, and the context has the identity with which it finds them. -/
def racsSpares : String := "the source AMF leaves out the radio capabilities that the target AMF finds by their identity"
def sourceHasRacs : String := "the source AMF supports RACS"
def ratListsSupported : String := "the sender supports the lists of RAT types restricted as primary and as secondary RAT"
def srvccUe : String := "the UE supports 5G-SRVCC"
/-- What the NG-RAN, or the MME, said of the UE. -/
def ueIs (kind : String) : String := "the UE is " ++ kind
def withinPlmn : String := "the UE moves within its PLMN"
def samePlmn : String := "the source and the target AMF are in the same PLMN"
def amfChanges : String := "the AMF changes in a registration or in a handover"
def otherAccessMoves : String := "the PDU sessions of the non-3GPP access move to the new AMF"
/-- The access network gave this to the AMF. -/
def fromAn (thing : String) : String := "the access network sent: " ++ thing
/-- The NSSF gave this to the AMF. -/
def fromNssf (thing : String) : String := "the NSSF sent: " ++ thing

/-! ## Forms -/

/-- A URI with a scheme, and with neither an authority nor a path. -/
def isDummyUri (s : String) : Bool := match CommonData.cut ':' s with | [scheme, rest] => scheme != "" && rest == "" | _ => false

end FiveG.Amf
