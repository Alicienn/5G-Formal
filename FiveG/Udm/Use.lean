import FiveG.Udm.Service
import FiveG.Udm.Api

/-! Who reads each resource of Nudm_SubscriberDataManagement and when, and what the consumers do with what they read (29.503 6.1.3). -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-! ## Who uses the resources -/

/-- Who reads a resource: the operation, the types of network functions, and when they do so, or nothing when the text does not say. The GMLC is the one of the home network; an AF has to be trusted.
From: 29.503 6.1.3 -/
def sdmReaders : List (SdmOp × List String × String) := [
  (.getNssai, ["AMF"], "before it registers in the UDM"), (.getNssai, ["PGW-C+SMF"], "while a PDN connection is established in the EPC"), (.getAmData, ["AMF"], "after it registered in the UDM"),
  (.getSmfSelection, ["AMF"], "after it registered in the UDM"), (.getContextInSmf, ["AMF"], "after it registered in the UDM"), (.getSmData, ["SMF"], "during the setup of a session"),
  (.getSmData, ["PGW-C+SMF"], "while a PDN connection is established in the EPC"), (.getSmsData, ["AMF"], "after it registered in the UDM"),
  (.getSmsManagement, ["SMSF"], "after it registered in the UDM"), (.translateId, ["NEF"], ""), (.getTraceData, ["AMF", "SMF"], "after it registered in the UDM"),
  (.getGroupIds, ["NEF", "GMLC", "TSCTSF"], ""), (.getLcsPrivacy, ["GMLC", "NEF"], ""), (.getLcsMo, ["AMF"], "after it registered in the UDM"), (.getV2x, ["AMF"], "after it registered in the UDM"),
  (.getLcsBca, ["AMF"], ""), (.getProse, ["5G DDNMF", "5G PKMF", "PAnF"], ""), (.getMbs, ["SMF"], ""), (.getUserConsent, ["NWDAF", "DCCF", "NEF", "AF", "LMF", "EIF"], ""),
  (.getMultipleIds, ["TSCTSF", "NEF"], ""), (.getTimeSync, ["TSCTSF"], ""), (.getLcsSubscription, ["AMF"], "after it registered in the UDM"), (.getRanging, ["AMF", "SLPKMF"], ""),
  (.getA2x, ["AMF"], "after it registered in the UDM"), (.getRangingPrivacy, ["GMLC", "NEF"], "")]
def readsResource : String := "reads a resource of Nudm_SDM"

/-- The network functions of the table may read the resource, at the time that it gives (`sdmReaders`): the AMF the subscribed slices before it registers, and its other data after that; the SMF the session management data during the setup of a session, with the slice and the DNN that are selected; the PGW-C+SMF the slices and the session management data while a PDN connection is established. `about`: the operation. -/
abbrev networkFunctionsMayReadTheirResource : Rule (AmfDeed "network functions may read their resource") where
  sources := [⟨"29.503", "6.1.3.2.1"⟩, ⟨"29.503", "6.1.3.5.1"⟩, ⟨"29.503", "6.1.3.6.1"⟩, ⟨"29.503", "6.1.3.7.1"⟩, ⟨"29.503", "6.1.3.8.1"⟩, ⟨"29.503", "6.1.3.9.1"⟩, ⟨"29.503", "6.1.3.10.1"⟩,
    ⟨"29.503", "6.1.3.12.1"⟩, ⟨"29.503", "6.1.3.14.1"⟩, ⟨"29.503", "6.1.3.20.1"⟩, ⟨"29.503", "6.1.3.23.1"⟩, ⟨"29.503", "6.1.3.24.1"⟩, ⟨"29.503", "6.1.3.27.1"⟩, ⟨"29.503", "6.1.3.28.1"⟩,
    ⟨"29.503", "6.1.3.30.1"⟩, ⟨"29.503", "6.1.3.31.1"⟩, ⟨"29.503", "6.1.3.32.1"⟩, ⟨"29.503", "6.1.3.33.1"⟩, ⟨"29.503", "6.1.3.34.1"⟩, ⟨"29.503", "6.1.3.36.1"⟩, ⟨"29.503", "6.1.3.37.1"⟩,
    ⟨"29.503", "6.1.3.38.1"⟩, ⟨"29.503", "6.1.3.39.1"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF", "PGW-C+SMF"]
  applies x := x.isNf && x.deed == readsResource && sdmReaders.any fun (o, l, t) => o.name == x.about && l.contains x.nfType && (t == "" || x.holds [t])
  demands x := x.done
  respected := { nfType := "AMF", deed := readsResource, about := "retrieve the slices", told := [("before it registers in the UDM", true)], done := true }
  broken := { nfType := "AMF", deed := readsResource, about := "retrieve the slices", told := [("before it registers in the UDM", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkFunctionsMayReadTheirResource.watch : Watch networkFunctionsMayReadTheirResource where read := amfDeeds "network functions may read their resource"

/-- What a consumer does with the resources and with what it read.
From: 29.503 6.1.3.3.1, 29.503 6.1.3.5.4.2.1, 29.503 6.1.3.8.1 -/
def sdmConsumerDuties : List UdmDuty := [
  ⟨["SMF"], "enforces the session management data of the subscription", [["it has the session management data of the UE"]]⟩,
  ⟨["SMF"], "puts the wildcard DNN in dnn of its request for session management data", [["the AMF told that the DNN was authorized by the wildcard"]]⟩,
  ⟨["SMF"], "puts the wildcard DNN in its subscription", [["it received the session management data of the wildcard DNN"]]⟩,
  ⟨["AMF"], "asks the UDM with update-sor to have the steering of roaming of the UE updated", [["the UE does an initial or an emergency registration in a VPLMN", "the AMF has the access and mobility data of the UE already", "sorUpdateIndicatorList is there and has this type of registration"]]⟩]

/-- An SMF enforces the session management data of the subscription. When the DNN was authorized by the wildcard, it names the wildcard DNN in its request, and in its subscription when it received the data of the wildcard DNN. An AMF that has the access and mobility data of a UE already asks for an update of the steering of roaming when the UE registers in a VPLMN, initially or for an emergency, and `sorUpdateIndicatorList` has this type of registration (`sdmConsumerDuties`). -/
abbrev consumersUseTheResourcesAsSaid : Rule (AmfDeed "consumers use the resources as said") where
  sources := [⟨"29.503", "6.1.3.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.1"⟩, ⟨"29.503", "6.1.3.8.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := dueIn sdmConsumerDuties x
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the wildcard DNN in its subscription", told := [("it received the session management data of the wildcard DNN", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the wildcard DNN in its subscription", told := [("it received the session management data of the wildcard DNN", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumersUseTheResourcesAsSaid.watch : Watch consumersUseTheResourcesAsSaid where read := amfDeeds "consumers use the resources as said"

/-- What a PGW-C+SMF does not do with the slices of a UE: one that the answer leaves out is not subscribed, or has an authentication of its own.
From: 29.503 6.1.3.2.1 -/
def pgwBans : List UdmDuty := [
  ⟨["PGW-C+SMF"], "tells the UDM that it supports Nssaa when it reads the slices of a UE", [["it establishes a PDN connection in the EPC"]]⟩,
  ⟨["PGW-C+SMF"], "selects a slice that is not among those that the UDM returned", [["it establishes a PDN connection in the EPC", "it read the slices of the UE"]]⟩]

/-- A PGW-C+SMF that reads the slices of a UE, to choose one for a PDN connection in the EPC, does not say that it supports Nssaa, and does not select a slice that the UDM did not return (`pgwBans`). -/
abbrev pgwTakesNoSliceWithItsOwnAuthentication : Rule (AmfDeed "pgw takes no slice with its own authentication") where
  sources := [⟨"29.503", "6.1.3.2.1"⟩]
  strength := .must
  actors := ["PGW-C+SMF"]
  applies x := dueIn pgwBans x
  demands x := x.done == false
  respected := { nfType := "PGW-C+SMF", deed := "selects a slice that is not among those that the UDM returned", told := [("it establishes a PDN connection in the EPC", true), ("it read the slices of the UE", true)], done := false }
  broken := { nfType := "PGW-C+SMF", deed := "selects a slice that is not among those that the UDM returned", told := [("it establishes a PDN connection in the EPC", true), ("it read the slices of the UE", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pgwTakesNoSliceWithItsOwnAuthentication.watch : Watch pgwTakesNoSliceWithItsOwnAuthentication where read := amfDeeds "pgw takes no slice with its own authentication"

/-- In the session management data and in subscriptions to them, the UDM recognizes subscribed DNNs only, the wildcard DNN among them when it is subscribed. -/
abbrev onlySubscribedDnnsAreKnown : Rule (AmfDeed "only subscribed dnns are known") where
  sources := [⟨"29.503", "6.1.3.3.1"⟩, ⟨"29.503", "6.1.3.8.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.nfType == "UDM" && x.deed == "recognizes a DNN that is not subscribed in the session management data"
  demands x := x.done == false
  respected := { nfType := "UDM", deed := "recognizes a DNN that is not subscribed in the session management data", done := false }
  broken := { nfType := "UDM", deed := "recognizes a DNN that is not subscribed in the session management data", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlySubscribedDnnsAreKnown.watch : Watch onlySubscribedDnnsAreKnown where read := amfDeeds "only subscribed dnns are known"

/-! ## The subjects -/

def sdmUseSubject : Subject where
  title := "5G UDM subscriber data: use of the resources"
  members := [⟨networkFunctionsMayReadTheirResource.watch⟩, ⟨consumersUseTheResourcesAsSaid.watch⟩, ⟨pgwTakesNoSliceWithItsOwnAuthentication.watch⟩, ⟨onlySubscribedDnnsAreKnown.watch⟩]
  scenario := courseOfAmfDeed 1 networkFunctionsMayReadTheirResource.respected ++ courseOfAmfDeed 2 consumersUseTheResourcesAsSaid.respected ++
    courseOfAmfDeed 3 pgwTakesNoSliceWithItsOwnAuthentication.respected ++ courseOfAmfDeed 4 onlySubscribedDnnsAreKnown.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
