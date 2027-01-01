import FiveG.NrRrc.ReconfFull
import FiveG.NrRrc.ReconfNetwork

/-! The sidelink configuration, and the configuration of L2 relay UEs and L2 Remote UEs, U2N and U2U (38.331 5.3.5.14, 5.3.5.15, 5.3.5.16).

* **The fields** of sl-ConfigDedicatedNR, sl-L2RelayUE-Config and sl-L2RemoteUE-Config stand beside those of the message. An entry of a list is named by its identity: `("sl-RemoteUE-ToAddModList", "3")`.
* **A list inside an entry** is named after it, and its own entries are "1 of 3": `("sl-SRAP-ConfigRelay-ToAddModList of 3", "1")`, a deed on "1 of 3".
* **SRB1 in the SRAP configuration** of an entry: `("sl-MappingToAddModList of 3", "SRB1")`, with its PC5 Relay RLC channel in `sl-EgressRLC-ChannelPC5 of 3` or `sl-EgressRLC-Channel-DL of 3`; without "of 3" for the one of an L2 U2N Remote UE. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## Resource pools -/

def slHeeds {l : List Act} (x : RrcDeed l) : Bool := reconfHeeds x && x.message.has "sl-ConfigDedicatedNR"
def slHasFreqs : SiCase := fun x => x.message.has "sl-FreqInfoToAddModList" || x.message.has "sl-FreqInfoToAddModListExt"
/-- What the UE is configured to do on sidelink, each with the fields whose pools it then uses. -/
def slPools : List (String × List String) :=
  [("NR sidelink communication reception, as in 5.8.7", ["sl-RxPool"]), ("NR sidelink communication transmission, as in 5.8.8", ["sl-TxPoolSelectedNormal", "sl-TxPoolScheduling", "sl-TxPoolExceptional"]),
   ("NR sidelink discovery reception, as in 5.8.13.2", ["sl-DiscRxPool", "sl-RxPool"]),
   ("NR sidelink discovery transmission, as in 5.8.13.3", ["sl-DiscTxPoolSelected", "sl-DiscTxPoolScheduling", "sl-TxPoolSelectedNormal", "sl-TxPoolScheduling", "sl-TxPoolExceptional"]),
   ("SL-PRS reception, as in 5.8.18.2", ["sl-RxPool", "sl-PRS-RxPool"]),
   ("SL-PRS transmission, as in 5.8.18.3", ["sl-TxPoolSelectedNormal", "sl-TxPoolScheduling", "sl-TxPoolExceptional", "sl-PRS-TxPoolSelectedNormal", "sl-PRS-TxPoolScheduling", "sl-PRS-TxPoolExceptional"])]
/-- Deed: the UE uses, for this, the pools of the field that the deed is about. Fact: it is configured to do this. -/
def slUses (what : String) : Act := applying ("resource pools for " ++ what)
def slDoes (what : String) : Act := configuredWith "sidelink operation" what
/-- The deed is the use of the pools of a field from which this operation may take them; the message has pools for it in this field only. -/
def slPoolFits {l : List Act} (x : RrcDeed l) : Bool := slPools.any fun (w, fs) => FiveG.NrIdle.kind x.deed == slUses w && x.is (slDoes w) && fs.contains (reconfItem x)
def slOnlyPool {l : List Act} (x : RrcDeed l) : Bool := slPools.any fun (w, fs) => FiveG.NrIdle.kind x.deed == slUses w && x.is (slDoes w) && fs.filter x.message.has == [reconfItem x]
/-- On sl-FreqInfoToAddModList or its extension, the UE uses, for each sidelink operation that it is configured for, the resource pools of the fields named for it, and of no other field, nor for an operation that it is not configured for:
    for receiving NR sidelink communication sl-RxPool; for transmitting it sl-TxPoolSelectedNormal, sl-TxPoolScheduling or sl-TxPoolExceptional; for receiving discovery sl-DiscRxPool or sl-RxPool; for transmitting it sl-DiscTxPoolSelected, sl-DiscTxPoolScheduling or one of the three pools for transmitting communication; for receiving SL-PRS, or measuring it, sl-RxPool, sl-PRS-RxPool or both; for transmitting SL-PRS one of the three pools for transmitting communication or sl-PRS-TxPoolSelectedNormal, sl-PRS-TxPoolScheduling or sl-PRS-TxPoolExceptional.
    When the message has only one of these fields, its pools are used; which of several, the clause named with the operation decides. -/
abbrev slUsesPools : Rule (RrcDeed (slPools.map fun p => slUses p.1)) where
  sources := [⟨"38.331", "5.3.5.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := slHeeds x ∧ slHasFreqs (x.retag []) = true
  demands x := if x.done then slPoolFits x = true else slOnlyPool x = false
  respected := reconfAt [("sl-ConfigDedicatedNR", present), ("sl-FreqInfoToAddModList", "1"), ("sl-TxPoolScheduling", "1")] (reconfOn (slUses "NR sidelink communication transmission, as in 5.8.8") "sl-TxPoolScheduling") [slDoes "NR sidelink communication transmission, as in 5.8.8"]
  broken := reconfAt [("sl-ConfigDedicatedNR", present), ("sl-FreqInfoToAddModList", "1"), ("sl-DiscRxPool", "1")] (reconfOn (slUses "NR sidelink communication reception, as in 5.8.7") "sl-DiscRxPool") [slDoes "NR sidelink communication reception, as in 5.8.7"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slUsesPools.watch : Watch slUsesPools where read := rrcDeeds (slPools.map fun p => slUses p.1)

/-! ## The other fields of sl-ConfigDedicatedNR -/

def slMeasuredPools : List String :=
  ["sl-TxPoolSelectedNormal", "sl-TxPoolScheduling", "sl-PRS-TxPoolSelectedNormal", "sl-PRS-TxPoolScheduling", "sl-DiscTxPoolSelected", "sl-DiscTxPoolScheduling", "sl-TxPoolExceptional", "sl-PRS-TxPoolExceptional"]
def slEither (a b : String) : SiCase := fun x => x.message.has a || x.message.has b
def slPartCases : List (Act × SiCase) :=
  [(carriesOut "CBR measurement as in 5.5.3 on the transmission resource pools", fun x => slHasFreqs x && slMeasuredPools.contains (reconfItem x) && x.message.has (reconfItem x)),
   (applying "synchronization parameters for NR sidelink as in 5.8.5, on the frequencies of the list", slHasFreqs),
   (actsAs "5.8.9.1a.1", slEither "sl-RadioBearerToReleaseList" "sl-RLC-BearerToReleaseList"), (actsAs "5.8.9.1a.5", siField "sl-RLC-BearerToReleaseListSizeExt"),
   (actsAs "5.8.9.1a.2", slEither "sl-RadioBearerToAddModList" "sl-RLC-BearerToAddModList"), (actsAs "5.8.9.1a.6", siField "sl-RLC-BearerToAddModListSizeExt"),
   (tellsMac "use the parameters of sl-ScheduledConfig for NR sidelink communication and discovery", siField "sl-ScheduledConfig"), (applying "parameters of sl-UE-SelectedConfig for NR sidelink communication and discovery", siField "sl-UE-SelectedConfig"),
   (storing "NR sidelink DRX configuration for groupcast and broadcast", siField "sl-DRX-ConfigGC-BC"), (asksLower "perform sidelink DRX for groupcast and broadcast as in 38.321", siField "sl-DRX-ConfigGC-BC"),
   (actsAs "5.8.9.7.1", siField "sl-RLC-ChannelToReleaseList"), (actsAs "5.8.9.7.2", siField "sl-RLC-ChannelToAddModList")]
/-- For each of these fields of sl-ConfigDedicatedNR, and only with it, the UE does what it asks for: with sl-FreqInfoToAddModList or its extension, it measures CBR as in 5.5.3 on the transmission pools of each field that is there among sl-TxPoolSelectedNormal, sl-TxPoolScheduling, sl-TxPoolExceptional, the same three for SL-PRS, sl-DiscTxPoolSelected and sl-DiscTxPoolScheduling, and uses the synchronization parameters of 5.8.5 on the frequencies of the list;
    sl-RadioBearerToReleaseList or sl-RLC-BearerToReleaseList, the sidelink DRB release of 5.8.9.1a.1; sl-RLC-BearerToReleaseListSizeExt, 5.8.9.1a.5; sl-RadioBearerToAddModList or sl-RLC-BearerToAddModList, the sidelink DRB addition or modification of 5.8.9.1a.2; sl-RLC-BearerToAddModListSizeExt, 5.8.9.1a.6; sl-ScheduledConfig, the configuration of the MAC entity by it; sl-UE-SelectedConfig, the use of its parameters;
    sl-DRX-ConfigGC-BC, its storage and the configuration of lower layers for sidelink DRX of groupcast and broadcast; sl-RLC-ChannelToReleaseList, the release of PC5 Relay RLC channels of 5.8.9.7.1; sl-RLC-ChannelToAddModList, their addition or modification of 5.8.9.7.2. -/
abbrev slApplies : Rule (RrcDeed (slPartCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := slHeeds x ∧ rcfJudged x slPartCases []
  demands x := x.done = siDue x slPartCases
  respected := reconfAt [("sl-ConfigDedicatedNR", present), ("sl-RLC-BearerToReleaseList", "1")] (actsAs "5.8.9.1a.1")
  broken := reconfAt [("sl-ConfigDedicatedNR", present), ("sl-RadioBearerToAddModList", "1")] (actsAs "5.8.9.1a.1")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slApplies.watch : Watch slApplies where read := rrcDeeds (slPartCases.map (·.1))

/-- When sl-ConfigDedicatedNR of an RRCSetup has sl-RLC-ChannelToAddModList, and only then, the UE performs the addition or modification of PC5 Relay RLC channels of 5.8.9.7.2. -/
abbrev slSetupAddsChannels : Rule (RrcDeed [actsAs "5.8.9.7.2"]) where
  sources := [⟨"38.331", "5.3.5.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcSetup ∧ x.message.has "sl-ConfigDedicatedNR"
  demands x := x.done = x.message.has "sl-RLC-ChannelToAddModList"
  respected := gets { name := rrcSetup, fields := [("sl-ConfigDedicatedNR", present), ("sl-RLC-ChannelToAddModList", "1")] } (actsAs "5.8.9.7.2")
  broken := gets { name := rrcSetup, fields := [("sl-ConfigDedicatedNR", present)] } (actsAs "5.8.9.7.2")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSetupAddsChannels.watch : Watch slSetupAddsChannels where read := rrcDeeds [actsAs "5.8.9.7.2"]

/-- Kinds for `reconfHas`: what the UE has of a frequency, or of a destination index. -/
def slFreq := "NR sidelink configuration of a frequency"
def slMeas := "entry of the NR sidelink measurement configuration"
def slDrx := "entry of the NR sidelink DRX configuration"
def slIn (f kind : String) (there : Bool) : SiCase := fun x => (x.message.all f).contains (reconfItem x) && reconfOwns x kind == there
def slEntryCases : List (Act × SiCase) :=
  (releasing slFreq, slIn "sl-FreqInfoToReleaseList" slFreq true) :: [(slMeas, "sl-MeasConfigInfoToReleaseList", "sl-MeasConfigInfoToAddModList"), (slDrx, "sl-DRX-ConfigUC-ToReleaseList", "sl-DRX-ConfigUC-ToAddModList")].flatMap fun (k, r, a) =>
    [(releasing k, slIn r k true), (carriesOut ("reconfiguration by the received value of the " ++ k), slIn a k true), (carriesOut ("addition of the " ++ k), slIn a k false)]
/-- The UE releases the stored sidelink configurations of each entry of sl-FreqInfoToReleaseList that it has; it removes from its sidelink measurement configuration, and from its sidelink DRX configuration, the entry of each destination index of sl-MeasConfigInfoToReleaseList, and of sl-DRX-ConfigUC-ToReleaseList, that it has. For each destination index of sl-MeasConfigInfoToAddModList, and of sl-DRX-ConfigUC-ToAddModList, it reconfigures the entry by the value received if it has one, and adds a new entry if it has none. Each of these only in its case. -/
abbrev slKeepsEntries : Rule (RrcDeed (slEntryCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := slHeeds x ∧ rcfJudged x slEntryCases []
  demands x := x.done = siDue x slEntryCases
  respected := reconfAt [("sl-ConfigDedicatedNR", present), ("sl-MeasConfigInfoToAddModList", "2")] (reconfOn (carriesOut ("addition of the " ++ slMeas)) "2")
  broken := reconfAt [("sl-ConfigDedicatedNR", present), ("sl-DRX-ConfigUC-ToAddModList", "2")] (reconfOn (carriesOut ("addition of the " ++ slDrx)) "2") [reconfHas slDrx "2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slKeepsEntries.watch : Watch slKeepsEntries where read := rrcDeeds (slEntryCases.map (·.1))

/-! ## Relay UEs and Remote UEs: which procedure -/

/-- The UE acts as L2 U2N Relay UE, intermediate ones included. Facts: it acts as L2 U2U Relay UE, as L2 U2U Remote UE. -/
def relU2n : SiCase := siAny [relayUe, intermediateRelay]
def relU2u := fact "acting as L2 U2U Relay UE"
def relU2uRemote := fact "acting as L2 U2U Remote UE"
def relHeeds {l : List Act} (x : RrcDeed l) : Bool := reconfHeeds x || x.got rrcSetup || resumeHeeds x
def relRelaySetup : SiCase := resumeSetTo "sl-L2RelayUE-Config" setupValue
/-- sl-L2RemoteUE-Config is set to setup, or it comes in RRCSetup, where it is not said. -/
def relRemoteSetup : SiCase := fun x => resumeSetTo "sl-L2RemoteUE-Config" setupValue x || (x.got rrcSetup && x.message.has "sl-L2RemoteUE-Config")
def relCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.15.2", fun x => relRelaySetup x && ((relU2n x && x.message.has "sl-RemoteUE-ToReleaseList") || (x.is relU2u && x.message.has "sl-U2U-RemoteUE-ToReleaseList"))),
   (actsAs "5.3.5.15.3", fun x => relRelaySetup x && ((relU2n x && x.message.has "sl-RemoteUE-ToAddModList") || (x.is relU2u && x.message.has "sl-U2U-RemoteUE-ToAddModList"))),
   (actsAs "5.3.5.16.1", fun x => relRemoteSetup x && x.is relU2uRemote && x.message.has "sl-U2U-RelayUE-ToReleaseList"), (actsAs "5.3.5.16.2", fun x => relRemoteSetup x && x.is relU2uRemote && x.message.has "sl-U2U-RelayUE-ToAddModList"),
   (releasing "L2 U2N relay operation configurations", fun x => (relU2n x && resumeSetTo "sl-L2RelayUE-Config" releaseValue x) || (x.is remoteUe && resumeSetTo "sl-L2RemoteUE-Config" releaseValue x)),
   (releasing "L2 U2U relay operation configurations", fun x => (x.is relU2u && resumeSetTo "sl-L2RelayUE-Config" releaseValue x) || (x.is relU2uRemote && resumeSetTo "sl-L2RemoteUE-Config" releaseValue x)),
   (applying "value of sl-UEIdentityRemote as the C-RNTI in the PCell", fun x => relRemoteSetup x && x.is remoteUe && x.message.says "sl-UEIdentityRemote" (reconfItem x))]
/-- With sl-L2RelayUE-Config set to setup, the UE performs the release of Remote UEs of 5.3.5.15.2 and their addition or modification of 5.3.5.15.3, each if the message has the list for it: for an L2 U2N Relay UE sl-RemoteUE-ToReleaseList and sl-RemoteUE-ToAddModList, for an L2 U2U Relay UE sl-U2U-RemoteUE-ToReleaseList and sl-U2U-RemoteUE-ToAddModList. With sl-L2RemoteUE-Config set to setup, or received in RRCSetup, an L2 U2U Remote UE performs the release of relay UEs of 5.3.5.16.1 with sl-U2U-RelayUE-ToReleaseList and their addition or modification of 5.3.5.16.2 with sl-U2U-RelayUE-ToAddModList; an L2 U2N Remote UE uses the value of sl-UEIdentityRemote, if it is there, as its C-RNTI in the PCell.
    When its own one of the two configurations is set to release, a U2N relay or Remote UE releases the U2N relay operation configurations, a U2U relay or Remote UE the U2U ones. Each of these only in its case. -/
abbrev relStarts : Rule (RrcDeed (relCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.15.1"⟩, ⟨"38.331", "5.3.5.16"⟩]
  strength := .must
  actors := ["UE"]
  applies x := relHeeds x ∧ rcfJudged x relCases []
  demands x := x.done = siDue x relCases
  respected := reconfAt [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToAddModList", "3")] (actsAs "5.3.5.15.3") [relayUe]
  broken := reconfAt [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToReleaseList", "3")] (actsAs "5.3.5.15.2") [relU2u]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relStarts.watch : Watch relStarts where read := rrcDeeds (relCases.map (·.1))

/-! ## Release -/

/-- Kind for `reconfHas`: the UE has a PC5-RRC connection to this Remote UE. -/
def relLinked := "PC5-RRC connection to an L2 Remote UE"
def relGone (role : SiCase) (list : String) (linked : Bool) : SiCase := fun x => role x && (x.message.all list).contains (reconfItem x) && (!linked || reconfOwns x relLinked)
def relReleaseCases : List (Act × SiCase) :=
  [(informsUpper "trigger of the release of the PC5 unicast link to the L2 U2N Remote UE", fun x => relRelaySetup x && relGone relU2n "sl-RemoteUE-ToReleaseList" true x),
   (releasing "configurations of the L2 U2N Remote UE and of the child UEs indirectly connected by it", fun x => relRelaySetup x && relGone relU2n "sl-RemoteUE-ToReleaseList" true x),
   (releasing "configuration of the L2 U2U Remote UE", fun x => relRelaySetup x && relGone (siAll [relU2u]) "sl-U2U-RemoteUE-ToReleaseList" true x),
   (releasing "configuration of the L2 U2U Relay UE", fun x => relRemoteSetup x && relGone (siAll [relU2uRemote]) "sl-U2U-RelayUE-ToReleaseList" false x)]
/-- For each identity of sl-RemoteUE-ToReleaseList with which it has a PC5-RRC connection, an L2 U2N Relay UE asks upper layers to release the PC5 unicast link, and releases the configurations of this Remote UE and of its own child UEs that are indirectly connected by it. For each identity of sl-U2U-RemoteUE-ToReleaseList with which it has a PC5-RRC connection, an L2 U2U Relay UE releases the configuration of this Remote UE. For each identity of sl-U2U-RelayUE-ToReleaseList, an L2 U2U Remote UE releases the configuration of this relay UE. None does so for another identity. -/
abbrev relReleases : Rule (RrcDeed (relReleaseCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.15.2"⟩, ⟨"38.331", "5.3.5.16.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := relHeeds x ∧ rcfJudged x relReleaseCases []
  demands x := x.done = siDue x relReleaseCases
  respected := reconfAt [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToReleaseList", "3")] (reconfOn (releasing "configurations of the L2 U2N Remote UE and of the child UEs indirectly connected by it") "3") [relayUe, reconfHas relLinked "3"]
  broken := reconfAt [("sl-L2RelayUE-Config", setupValue), ("sl-U2U-RemoteUE-ToReleaseList", "3")] (reconfOn (releasing "configuration of the L2 U2U Remote UE") "3") [relU2u]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relReleases.watch : Watch relReleases where read := rrcDeeds (relReleaseCases.map (·.1))

/-! ## Addition and modification -/

/-- The UE has one of the lists that need a SRAP entity. -/
def relNeedsSrap : SiCase := fun x =>
  (relRelaySetup x && ((relU2n x && x.message.has "sl-RemoteUE-ToAddModList") || (x.is relU2u && x.message.has "sl-U2U-RemoteUE-ToAddModList"))) || (relRemoteSetup x && ((x.is remoteUe && x.message.has "sl-SRAP-ConfigRemote") || (x.is relU2uRemote && x.message.has "sl-U2U-RelayUE-ToAddModList")))
def relSrap := "SRAP entity as in 38.351"
/-- The UE establishes a SRAP entity as 38.351 says when it has none and the message makes it add or modify an L2 Remote UE as U2N or U2U relay, or a relay UE as L2 U2U Remote UE, or gives it, as L2 U2N Remote UE, sl-SRAP-ConfigRemote; not otherwise. -/
abbrev relSetsUpSrap : Rule (RrcDeed [establishing relSrap]) where
  sources := [⟨"38.331", "5.3.5.15.3"⟩, ⟨"38.331", "5.3.5.16"⟩, ⟨"38.331", "5.3.5.16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := relHeeds x
  demands x := x.done = (relNeedsSrap (x.retag []) && x.isNot (established relSrap))
  respected := reconfAt [("sl-L2RemoteUE-Config", setupValue), ("sl-SRAP-ConfigRemote", present)] (establishing relSrap) [remoteUe]
  broken := reconfAt [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToAddModList", "3")] (establishing relSrap) [relayUe, established relSrap]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relSetsUpSrap.watch : Watch relSetsUpSrap where read := rrcDeeds [establishing relSrap]

/-- Kind for `reconfHas`: an L2 U2N Remote UE that the relay UE is configured with. -/
def relRemote := "L2 U2N Remote UE"
def relConfigures (by_ : String) : Act := carriesOut ("configuration of the SRAP entity by " ++ by_)
def relModifies (by_ : String) : Act := carriesOut ("modification of the configuration by " ++ by_)
/-- The lists inside an entry: the role, the list of the entries and their kind, the list to add or modify, the list to release and their kind, and the field that has the configuration. The last part: whether the release is only asked for what the UE has. -/
def relInner : List (SiCase × String × String × String × String × String × String × Bool) :=
  [(fun x => relU2n x && relRelaySetup x, "sl-RemoteUE-ToAddModList", relRemote, "sl-SRAP-ConfigRelay-ToAddModList", "sl-SRAP-ConfigRelay-ToReleaseList", "indirectly connected child UE of an L2 U2N Remote UE", "sl-SRAP-ConfigRelay of the child UE", true),
   (fun x => x.is relU2u && relRelaySetup x, "sl-U2U-RemoteUE-ToAddModList", "target L2 U2U Remote UE of a relay", "sl-SourceRemoteUE-ToAddModList", "sl-SourceRemoteUE-ToReleaseList", "source L2 U2U Remote UE of a target", "sl-SRAP-ConfigU2U of the source UE", false),
   (fun x => x.is relU2uRemote && relRemoteSetup x, "sl-U2U-RelayUE-ToAddModList", "L2 U2U Relay UE", "sl-TargetRemoteUE-ToAddModList", "sl-TargetRemoteUE-ToReleaseList", "target L2 U2U Remote UE of a relay UE", "sl-SRAP-ConfigU2U of the target UE", false)]
/-- The deed is on an entry of the inner list of an entry of the outer one; `has`, when it is given: whether the UE has that outer entry. -/
def relWithin (outer outerKind inner : String) (has : Option Bool) : SiCase := fun x =>
  (x.message.all outer).any fun o => (has.all fun h => x.is (reconfHas outerKind o) == h) && (x.message.all (resumeEntryOf inner o)).any fun i => resumeEntryOf i o == reconfItem x
def relAddCases : List (Act × SiCase) :=
  [(relConfigures "sl-SRAP-ConfigRelay of a new Remote UE", fun x => relU2n x && relRelaySetup x && slIn "sl-RemoteUE-ToAddModList" relRemote false x), (relModifies "sl-SRAP-ConfigRelay of a Remote UE", fun x => relU2n x && relRelaySetup x && slIn "sl-RemoteUE-ToAddModList" relRemote true x),
   (relConfigures "sl-SRAP-ConfigRemote", fun x => relRemoteSetup x && x.is remoteUe && x.message.has "sl-SRAP-ConfigRemote")] ++
  relInner.flatMap fun (role, outer, outerKind, add, release, kind, field, owned) =>
    [(relConfigures field, fun x => role x && relWithin outer outerKind add none x && !(reconfOwns x kind && relWithin outer outerKind add (some true) x)), (relModifies field, fun x => role x && reconfOwns x kind && relWithin outer outerKind add (some true) x),
     (releasing ("configuration of the " ++ kind), fun x => role x && (!owned || reconfOwns x kind) && relWithin outer outerKind release (some true) x)]
/-- Each of these only in its case. For each Remote UE of sl-RemoteUE-ToAddModList, an L2 U2N Relay UE configures its SRAP entity by sl-SRAP-ConfigRelay if the Remote UE is new, and modifies the configuration by it if not. For each entry of sl-SRAP-ConfigRelay-ToAddModList of this Remote UE, an indirectly connected child UE, it configures the SRAP entity by the sl-SRAP-ConfigRelay of the entry if this one is new, and modifies the configuration if not; of a Remote UE that it had, it releases the configuration of each child UE of sl-SRAP-ConfigRelay-ToReleaseList that it has.
    An L2 U2U Relay UE does the same with sl-SRAP-ConfigU2U for each source Remote UE of sl-SourceRemoteUE-ToAddModList under each target Remote UE of sl-U2U-RemoteUE-ToAddModList, and releases, for a target that it had, the configuration of each source of sl-SourceRemoteUE-ToReleaseList. An L2 U2U Remote UE does so for each target Remote UE of sl-TargetRemoteUE-ToAddModList under each relay UE of sl-U2U-RelayUE-ToAddModList, and releases, for a relay UE that it had, the configuration of each target of sl-TargetRemoteUE-ToReleaseList. Under a new target, or a new relay UE, all entries are new.
    An L2 U2N Remote UE configures its SRAP entity by sl-SRAP-ConfigRemote, when it is there. -/
abbrev relAddsAndModifies : Rule (RrcDeed (relAddCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.15.3"⟩, ⟨"38.331", "5.3.5.16"⟩, ⟨"38.331", "5.3.5.16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := relHeeds x ∧ rcfJudged x relAddCases []
  demands x := x.done = siDue x relAddCases
  respected := reconfAt [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToAddModList", "3"), ("sl-SRAP-ConfigRelay-ToAddModList of 3", "1")] (reconfOn (relConfigures "sl-SRAP-ConfigRelay of the child UE") "1 of 3") [relayUe, reconfHas relRemote "3"]
  broken := reconfAt [("sl-L2RelayUE-Config", setupValue), ("sl-U2U-RemoteUE-ToAddModList", "3"), ("sl-SourceRemoteUE-ToReleaseList of 3", "1")] (reconfOn (releasing "configuration of the source L2 U2U Remote UE of a target") "1 of 3") [relU2u]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relAddsAndModifies.watch : Watch relAddsAndModifies where read := rrcDeeds (relAddCases.map (·.1))

/-! ## SRB1 over the PC5 Relay RLC channels -/

/-- A field of the SRAP configuration that the deed is about: of an entry, or of the UE itself when it is a Remote UE. -/
def relField (f id : String) : String := if id == "" then f else resumeEntryOf f id
/-- The SRAP configuration is one that says how SRB1 goes: the one of a Remote UE that the relay UE adds, or the one of the UE as L2 U2N Remote UE. -/
def relSrb1Asked {l : List Act} (x : RrcDeed l) (id : String) : Bool :=
  if id == "" then relRemoteSetup (x.retag []) && x.is remoteUe && x.message.has "sl-SRAP-ConfigRemote" else relU2n (x.retag []) && relRelaySetup (x.retag []) && (x.message.all "sl-RemoteUE-ToAddModList").contains id && x.isNot (reconfHas relRemote id)
/-- The channel that the configuration gives for SRB1, if it gives one; a Remote UE only has the first field. -/
def relSrb1Channel {l : List Act} (x : RrcDeed l) (id : String) : Option String :=
  if x.message.says (relField "sl-MappingToAddModList" id) "SRB1" then (x.message.get (relField "sl-EgressRLC-ChannelPC5" id)).orElse fun _ => if id == "" then none else x.message.get (relField "sl-EgressRLC-Channel-DL" id) else none
/-- Kind for `reconfHas`: SL-RLC1 is established, with this Remote UE, or, for a Remote UE, with its relay. -/
def relSlRlc1 := "SL-RLC1"
def relDropsRlc1 := "release of SL-RLC1"
def relTiesChannel := "association of the PC5 Relay RLC channel with SRB1"
def relDefaultRlc1 := "application of the default configuration of SL-RLC1 of 9.2.4, associated with SRB1"
def relSrb1Due {l : List Act} (x : RrcDeed l) : Bool :=
  let id := (rcfEntry x).name; let up := x.is (reconfHas relSlRlc1 id); let channel := relSrb1Channel x id
  relSrb1Asked x id && ((x.deed.name == relDropsRlc1 && channel.isSome && up) || (x.deed.name == relTiesChannel && channel.isSome && (rcfEntry x).get "channel" == channel) || (x.deed.name == relDefaultRlc1 && channel.isNone && !up))
/-- For each Remote UE that an L2 U2N Relay UE adds, and for an L2 U2N Remote UE that gets sl-SRAP-ConfigRemote: if sl-MappingToAddModList has SRB1 with a channel in sl-EgressRLC-ChannelPC5, or for the relay UE in sl-EgressRLC-Channel-DL, the UE releases SL-RLC1, if it is established, and associates this PC5 Relay RLC channel with SRB1; otherwise, if SL-RLC1 is not established, it applies the default configuration of SL-RLC1 of 9.2.4 and associates it with SRB1. It does each of these only in its case, and not for a Remote UE that it only modifies. -/
abbrev relCarriesSrb1 : Rule (RrcDeed [rcfKind relDropsRlc1, rcfKind relTiesChannel, rcfKind relDefaultRlc1]) where
  sources := [⟨"38.331", "5.3.5.15.3"⟩, ⟨"38.331", "5.3.5.16"⟩]
  strength := .must
  actors := ["UE"]
  applies x := relHeeds x
  demands x := x.done = relSrb1Due x
  respected := reconfAt [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToAddModList", "3"), ("sl-MappingToAddModList of 3", "SRB1"), ("sl-EgressRLC-Channel-DL of 3", "8")] (rcfAct relTiesChannel "3" [("channel", "8")]) [intermediateRelay]
  broken := reconfAt [("sl-L2RemoteUE-Config", setupValue), ("sl-SRAP-ConfigRemote", present), ("sl-MappingToAddModList", "SRB1")] (rcfAct relDefaultRlc1 "") [remoteUe, reconfHas relSlRlc1 ""]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relCarriesSrb1.watch : Watch relCarriesSrb1 where read := rrcDeeds [rcfKind relDropsRlc1, rcfKind relTiesChannel, rcfKind relDefaultRlc1]

/-! ## What the network gives -/

/-- The messages by which the network configures a relay UE or a Remote UE. -/
def relSendings : List Act := [submission rrcReconfiguration, submission rrcSetup, submission rrcResume]
/-- Fact: the network has already given the UE the relaying parameters of this connected Remote UE. -/
def relGiven (id : String) : Act := networkSees "L2 Remote UE whose relaying parameters the relay UE has" |>.of (letters id)
/-- For each connected L2 Remote UE that the network names in the list of Remote UEs to add or modify, U2N or U2U, it gives the relay UE the parameters used for relaying, unless the relay UE has them already: for a U2N Remote UE sl-SRAP-ConfigRelay, or that of its child UEs, for a U2U Remote UE its source Remote UEs, each with sl-SRAP-ConfigU2U. -/
abbrev relNetworkConfigures : Rule (RrcDeed relSendings) where
  sources := [⟨"38.331", "5.3.5.15.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.sent.says "sl-L2RelayUE-Config" setupValue
  demands x := ((x.sent.all "sl-RemoteUE-ToAddModList").all fun r => x.is (relGiven r) || x.sent.has (resumeEntryOf "sl-SRAP-ConfigRelay" r) || x.sent.has (resumeEntryOf "sl-SRAP-ConfigRelay-ToAddModList" r)) = true ∧ ((x.sent.all "sl-U2U-RemoteUE-ToAddModList").all fun r => x.is (relGiven r) || x.sent.has (resumeEntryOf "sl-SourceRemoteUE-ToAddModList" r)) = true
  respected := reconfSent [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToAddModList", "3"), ("sl-SRAP-ConfigRelay of 3", present)] [inConnected]
  broken := reconfSent [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToAddModList", "3")] [inConnected]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relNetworkConfigures.watch : Watch relNetworkConfigures where read := rrcDeeds relSendings

/-- The network may configure an L2 U2N or U2U Remote UE for the relay operation, with its SRAP configuration for instance. -/
abbrev relNetworkConfiguresRemote : Rule (RrcDeed relSendings) where
  sources := [⟨"38.331", "5.3.5.16"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.sent.has "sl-L2RemoteUE-Config" ∧ (x.is (networkSees "L2 U2N Remote UE") ∨ x.is (networkSees "L2 U2U Remote UE"))
  demands x := x.done = true
  respected := reconfSent [("sl-L2RemoteUE-Config", setupValue), ("sl-SRAP-ConfigRemote", present)] [networkSees "L2 U2N Remote UE"]
  broken := reconfSent [("sl-L2RemoteUE-Config", setupValue), ("sl-SRAP-ConfigRemote", present)] [networkSees "L2 U2N Remote UE"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relNetworkConfiguresRemote.watch : Watch relNetworkConfiguresRemote where read := rrcDeeds relSendings

/-- One message makes a UE a relay for one Remote UE and a Remote UE of another relay. -/
def relNetworkConfigures_with_relNetworkConfiguresRemote : Agree relNetworkConfigures relNetworkConfiguresRemote :=
  ⟨reconfSent [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToAddModList", "3"), ("sl-SRAP-ConfigRelay of 3", present), ("sl-L2RemoteUE-Config", setupValue)] [networkSees "L2 U2N Remote UE"], by decide +kernel⟩

/-! ## The subjects -/

/-- A UE gets frequencies, a bearer to release and destinations; another gets a PC5 Relay RLC channel in RRCSetup. -/
def slConfigScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("sl-ConfigDedicatedNR", present), ("sl-FreqInfoToAddModList", "1"), ("sl-RxPool", "1"), ("sl-TxPoolScheduling", "1"), ("sl-RadioBearerToReleaseList", "5"), ("sl-MeasConfigInfoToAddModList", "2"), ("sl-MeasConfigInfoToAddModList", "3"), ("sl-DRX-ConfigUC-ToReleaseList", "2")]))
     [asSecurityOn, slDoes "NR sidelink communication reception, as in 5.8.7", reconfHas slMeas "2", reconfHas slDrx "2"] [slPartCases, slEntryCases] ["sl-TxPoolScheduling", "2", "3"] ++ [(.deed, reconfOn (slUses "NR sidelink communication reception, as in 5.8.7") "sl-RxPool")],
   siPlain (receivesRrc { name := rrcSetup, fields := [("sl-ConfigDedicatedNR", present), ("sl-RLC-ChannelToAddModList", "1")] }) [] [actsAs "5.8.9.7.2"]]
def slConfigSubject : Subject where
  title := "Dedicated sidelink configuration"
  members := [⟨slUsesPools.watch⟩, ⟨slApplies.watch⟩, ⟨slKeepsEntries.watch⟩, ⟨slSetupAddsChannels.watch⟩]
  scenario := slConfigScenario
  together := Or.inr (by decide +kernel)

/-- An L2 U2N Relay UE releases a Remote UE, adds another and gets a child UE of a third; an L2 U2U Remote UE gets a relay UE with a target; an L2 U2N Remote UE gets its configuration in RRCSetup. -/
def relConfigScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToReleaseList", "1"), ("sl-RemoteUE-ToAddModList", "2"), ("sl-RemoteUE-ToAddModList", "3"), ("sl-SRAP-ConfigRelay-ToAddModList of 3", "1")])) [asSecurityOn, relayUe, reconfHas relLinked "1", reconfHas relRemote "3"]
     [relCases, relReleaseCases, relAddCases] ["1", "2", "3", "1 of 3"] ++ [(.deed, establishing relSrap), (.deed, rcfAct relDefaultRlc1 "2"), (.omission, rcfAct relDefaultRlc1 "3")],
   reconfTurn (receivesRrc (reconfMsg [("sl-L2RemoteUE-Config", setupValue), ("sl-U2U-RelayUE-ToAddModList", "4"), ("sl-TargetRemoteUE-ToAddModList of 4", "5")])) [asSecurityOn, relU2uRemote, established relSrap] [relCases, relAddCases] ["4", "5 of 4"] ++ [(.omission, establishing relSrap)],
   siPlain (receivesRrc { name := rrcSetup, fields := [("sl-L2RemoteUE-Config", present), ("sl-SRAP-ConfigRemote", present), ("sl-MappingToAddModList", "SRB1"), ("sl-EgressRLC-ChannelPC5", "7")] }) [remoteUe, reconfHas relSlRlc1 ""]
     [establishing relSrap, relConfigures "sl-SRAP-ConfigRemote", rcfAct relDropsRlc1 "", rcfAct relTiesChannel "" [("channel", "7")]] [rcfAct relDefaultRlc1 ""]]
def relConfigSubject : Subject where
  title := "Configuration of relay UEs and Remote UEs"
  members := [⟨relStarts.watch⟩, ⟨relReleases.watch⟩, ⟨relSetsUpSrap.watch⟩, ⟨relAddsAndModifies.watch⟩, ⟨relCarriesSrb1.watch⟩]
  scenario := relConfigScenario
  together := Or.inr (by decide +kernel)

/-- The network configures a relay UE with a Remote UE, and the Remote UE. -/
def relNetworkScenario : List Event :=
  FiveG.Nas.story 1 "gNB" (aNetwork ++ knowing [networkSees "L2 U2N Remote UE"] ++ uponCause (meetsInRrc "need to change the connection")
    [submitsRrc (reconfMsg [("sl-L2RelayUE-Config", setupValue), ("sl-RemoteUE-ToAddModList", "3"), ("sl-SRAP-ConfigRelay of 3", present)]), submitsRrc (reconfMsg [("sl-L2RemoteUE-Config", setupValue), ("sl-SRAP-ConfigRemote", present)])] ++ settling)
def relNetworkSubject : Subject where
  title := "What the network gives relay UEs and Remote UEs"
  members := [⟨relNetworkConfigures.watch⟩, ⟨relNetworkConfiguresRemote.watch⟩]
  scenario := relNetworkScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
