import FiveG.Ngap.Handling

/-! What a node does with the IEs of paging, interface management, configuration transfer, warnings, trace, location, radio capability, RIM, MBS sessions and A-IoT (38.413 8.5 and 8.7 to 8.20): it uses them, stores them, or ignores them. The TRACE START message and the usage information for the SMF are in Handling, with what the other messages ask of the same IEs. -/
namespace FiveG.Ngap

/-! ## Where the IEs are -/

def inGuami (ie : String) : List String := ["Served GUAMI List", ie]
def inPlmnItem : List String := ["PLMN Support List", "Item"]
def inTaItem : List String := ["Supported TA List", "Broadcast PLMN List", "Item"]
def ofNid : Condition := .within ["NPN Support", "SNPN", "NID"]
def inPagingHelp (path : List String) : List String := "Assistance Data for Paging" :: path
def inSon (path : List String) : List String := "SON Configuration Transfer" :: path
def inReply (path : List String) : List String := inSon ("SON Information" :: "SON Information Reply" :: "Xn TNL Configuration Info" :: path)
def inInterSystem (path : List String) : List String := "Inter-system SON Configuration Transfer" :: "Inter-system SON Information" :: path
def reportingSystem : List String := inInterSystem ["Inter-system SON Information Request", "Resource Status", "Inter-system Resource Status Request", "Reporting System"]
def inLocationType (path : List String) : List String := "Location Reporting Request Type" :: path
def inBroadcastSetup (ie : String) : List String := ["MBS Session Setup Request Transfer", "MBS Session Setup or Modification Request Transfer", ie]
def inBroadcastChange (ie : String) : List String := ["MBS Session Modification Request Transfer", "MBS Session Setup or Modification Request Transfer", ie]
def inMulticastUpdate (ie : String) : List String := ["Multicast Session Update Request Transfer", ie]
/-- The two event types that report the presence of the UE in the area of interest. -/
def presenceTypes : List String := ["UE presence in the area of interest", "change of serving cell and UE presence in the area of interest"]
def forPresence : Circumstance := .given (.is (inLocationType ["Event Type"]) presenceTypes)
def forFlight : Circumstance := .given (.is (inLocationType ["Event Type"]) ["report the Aerial UE flight information"])
def asksXnInfo : Condition := .is (inSon ["SON Information", "SON Information Request"]) ["Xn TNL Configuration Info"]
/-- This other IE is not in the same place: `Condition.notBeside`. -/
def without_ (ie : String) : Circumstance := .given (.notBeside ie)
def paging_ : String := "PAGING"
def groupPaging : String := "MULTICAST GROUP PAGING"
def ngSetUp : String := "NG SETUP RESPONSE"
def amfStatus : String := "AMF STATUS INDICATION"
def downlinkSon : String := "DOWNLINK RAN CONFIGURATION TRANSFER"
def uplinkSon : String := "UPLINK RAN CONFIGURATION TRANSFER"
def locationControl : String := "LOCATION REPORTING CONTROL"
def multicastUpdate : String := "MULTICAST SESSION UPDATE REQUEST"

/-! ## NG-RAN node -/

def nodeStoreCases : List StoreCase :=
  storeAll [paging_] ["LP-WUS Disable Indication"] [.supported] ++ storeAll [ngSetUp] ["IAB Supported", "Mobile IAB Supported"] [.supported] ++
  [⟨ngSetUp, inGuami "GUAMI Type", [.notForAiot]⟩, ⟨amfUpdate, ["PLMN Support List"], []⟩, ⟨amfUpdate, ["AMF Name"], [without_ "Extended AMF Name"]⟩, ⟨amfUpdate, ["Served GUAMI List"], []⟩,
    ⟨locationControl, inLocationType ["Area of Interest List"], [forPresence]⟩, ⟨locationControl, inLocationType ["Aerial UE Flight Information Reporting Control List"], [.supported, forFlight]⟩,
    ⟨"BROADCAST SESSION MODIFICATION REQUEST", ["MBS Session Modification Request Transfer"], []⟩, ⟨multicastUpdate, inMulticastUpdate "MBS Service Area", []⟩]

/-- The NG-RAN node stores what the text says of the AMF, of the paging, of the location reporting and of an MBS session: the content received replaces what it had. For the lists of an AMF CONFIGURATION UPDATE, the whole list is replaced by the new one. The Area of Interest List IE is stored for the two event types that report the presence of the UE. -/
abbrev storesInterfaceIes : Rule Storing where
  sources := [⟨"38.413", "8.5.1.2"⟩, ⟨"38.413", "8.7.1.1"⟩, ⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.3.2"⟩, ⟨"38.413", "8.12.1.2"⟩, ⟨"38.413", "8.12.1.3"⟩, ⟨"38.413", "8.17.2.2"⟩, ⟨"38.413", "8.18.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ nodeStoreCases, c.covers x = true
  demands x := x.stored = some x.received
  respected := ⟨ngSetUp, ["IAB Supported"], [.supported], word "IAB Supported" "true", some (word "IAB Supported" "true")⟩
  broken := ⟨amfUpdate, ["AMF Name"], [without_ "Extended AMF Name"], word "AMF Name" "B", some (word "AMF Name" "A")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesInterfaceIes.watch : Watch storesInterfaceIes where read := storingsOf nodeStoreCases

def namesToKeep : List StoreCase := [⟨amfUpdate, ["AMF Name"], [without_ "Extended AMF Name"]⟩, ⟨amfUpdate, ["Extended AMF Name"], []⟩, ⟨ranUpdate, ["RAN Node Name"], [without_ "Extended RAN Node Name"]⟩, ⟨ranUpdate, ["Extended RAN Node Name"], []⟩]

/-- The receiver of a configuration update may store the name of the other node, or the extended one, or update the one that it has. -/
abbrev mayStoreNames : Rule Storing where
  sources := [⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.7.3.2"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ c ∈ namesToKeep, c.covers x = true
  demands x := x.stored = some x.received
  respected := ⟨amfUpdate, ["Extended AMF Name"], [], word "Extended AMF Name" "B", some (word "Extended AMF Name" "B")⟩
  broken := ⟨amfUpdate, ["Extended AMF Name"], [], word "Extended AMF Name" "B", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStoreNames.watch : Watch mayStoreNames where read := storingsOf namesToKeep

def pagingUseCases : List UseCase :=
  let eDrx := ["NB-IoT Paging eDRX Information", "E-UTRA Paging eDRX Information"]
  useAll [paging_] ["Paging DRX"] "TS 38.304 and TS 36.304" [without_ "NB-IoT Paging DRX"] ++ useAll [paging_] ["Paging Origin"] "transfer to the UE" [] ++ useAll [paging_] ["Paging Cause"] "transfer to the UE" [.supported] ++
  useAll [paging_] eDrx "TS 36.304" [.supported] ++ useAll [paging_] ["NB-IoT Paging DRX"] "TS 36.304" [] ++ useAll [paging_] ["Enhanced Coverage Restriction"] "TS 23.501" [.supported] ++
  useAll [paging_] ["CE-mode-B Restricted"] "TS 23.501" [.supported, .coverageNotRestricted] ++ useAll [paging_] ["WUS Assistance Information"] "WUS group of the UE" [.supported] ++
  useAll [paging_] ["NR Paging eDRX Information"] "TS 38.304" [.supported] ++ useAll [paging_] ["NR Paging eDRX Information"] "TS 23.501" [.supported] ++
  ["NB-IoT", "E-UTRA", "NR"].map (fun r => ⟨paging_, [r ++ " Paging eDRX Information", r ++ " Paging Time Window"], "paging occasion of the UE", [], none⟩) ++
  useAll [paging_] ["PEIPS Assistance Information"] "paging subgrouping" [.supported] ++ useAll [paging_] ["LP-WUSPS Assistance Information"] "LP-WUS paging subgrouping" [.supported] ++ useAll [paging_] ["LP-WUS Disable Indication"] "disabling LP-WUS" [.supported] ++
  [⟨groupPaging, ["Multicast Group Paging Area List", "UE Paging List", "Paging DRX"], "TS 38.304", [], none⟩, ⟨groupPaging, ["MBS Service Area"], "multicast group paging, as specified in TS 23.247", [], none⟩,
    ⟨groupPaging, ["Multicast Group Paging Area List", "UE Paging List"], "TS 38.304", [.supported], none⟩]

def configurationUseCases : List UseCase :=
  let reselection := "AMF reselection, as specified in TS 23.501"; let unlessExtended := without_ "Extended Backup AMF Name"
  let snpn := "the AMF supports the SNPN"; let onboarding := "the AMF supports UE onboarding for the SNPN"; let rejecting := "reduction of the signalling traffic by this percentage"
  useAll [ngSetUp] ["IAB Supported"] "AMF selection for the IAB-MT" [.supported] ++ useAll [ngSetUp] ["Mobile IAB Supported"] "AMF selection for the mobile IAB-MT" [.supported] ++
  [⟨ngSetUp, inGuami "Backup AMF Name", reselection, [.supported, .notForAiot, unlessExtended], none⟩, ⟨ngSetUp, inGuami "Extended Backup AMF Name", reselection, [.supported, .notForAiot], none⟩, ⟨ngSetUp, inGuami "GUAMI Type", "further AMF selection, as specified in TS 23.501", [.notForAiot], none⟩,
    ⟨ngSetUp, inPlmnItem, snpn, [.notForAiot, .given ofNid], none⟩, ⟨ngSetUp, inPlmnItem, onboarding, [.supported, .notForAiot, .given ofNid, .given (.within ["Onboarding Support"])], none⟩,
    ⟨amfUpdate, inPlmnItem, snpn, [.given ofNid], none⟩, ⟨amfUpdate, inPlmnItem, onboarding, [.supported, .given ofNid, .given (.within ["Onboarding Support"])], none⟩,
    ⟨amfStatus, ["Unavailable GUAMI List", "Backup AMF Name"], reselection, [.supported, unlessExtended], none⟩, ⟨amfStatus, ["Unavailable GUAMI List", "Extended Backup AMF Name"], reselection, [.supported], none⟩,
    ⟨amfUpdate, ["PLMN Support List"], "further network slice selection and AMF selection", [], none⟩, ⟨amfUpdate, ["AMF Name"], "identification of the AMF", [without_ "Extended AMF Name"], none⟩,
    ⟨amfUpdate, ["Served GUAMI List"], "further AMF management and AMF selection, as specified in TS 23.501", [], none⟩, ⟨amfUpdate, ["AMF TNL Association to Add List"], "establishment of the TNL associations with the AMF", [.supported], none⟩] ++
  (["AMF TNL Association to Add List", "AMF TNL Association to Update List"].flatMap fun l => ["TNL Association Usage", "TNL Address Weight Factor"].map fun i => ⟨amfUpdate, [l, i], "TS 23.502", [.supported], none⟩) ++
  [⟨"OVERLOAD START", ["AMF Overload Response", "Overload Action"], "identification of the signalling traffic to be rejected", [], none⟩, ⟨"OVERLOAD START", ["AMF Traffic Load Reduction Indication"], rejecting, [.given (.has ["AMF Overload Response", "Overload Action"])], none⟩,
    ⟨"OVERLOAD START", ["Overload Start NSSAI List", "Slice Traffic Load Reduction Indication"], rejecting, [], none⟩, ⟨"OVERLOAD START", ["GUAMI List"], "identification of the traffic to which the rejections apply", [.supported], none⟩,
    ⟨"OVERLOAD STOP", ["GUAMI List"], "identification of the traffic to cease rejecting", [.supported], none⟩,
    ⟨downlinkSon, inSon ["Requested TNL Information"], "PLMN of the Xn TNL configuration information to be sent", [.supported, .given asksXnInfo], none⟩]

def serviceUseCases : List UseCase :=
  let check := "UE RADIO CAPABILITY CHECK REQUEST"; let setup := "BROADCAST SESSION SETUP REQUEST"; let change := "BROADCAST SESSION MODIFICATION REQUEST"
  [⟨"WRITE-REPLACE WARNING REQUEST", ["Warning Area Coordinates"], "broadcast together with the warning message", [], none⟩,
    ⟨locationControl, inLocationType ["Area of Interest List"], "tracking of the presence of the UE in the area of interest, as specified in TS 23.502", [forPresence], none⟩,
    ⟨locationControl, inLocationType ["Aerial UE Flight Information Reporting Control List"], "report of the flight information of the Aerial UE, as specified in TS 23.502", [.supported, forFlight], none⟩,
    ⟨check, ["UE Radio Capability"], "value of the IMS Voice Support Indicator", [], none⟩, ⟨check, ["UE Radio Capability ID"], "TS 23.501", [.supported], none⟩, ⟨check, ["UE Radio Capability ID"], "TS 23.502", [.supported], none⟩,
    ⟨setup, ["MBS Service Area"], "TS 23.247", [], none⟩, ⟨setup, ["MBS Service Area"], "TS 38.300", [.given (.so "it operates an NTN")], none⟩,
    ⟨setup, inBroadcastSetup "MBS Session FSA ID List", "cells and frequencies within the MBS service area, as specified in TS 23.247", [], none⟩, ⟨setup, ["Associated Session ID"], "whether MBS session resource sharing is possible, as specified in TS 38.300", [.supported], none⟩,
    ⟨setup, inBroadcastSetup "Supported UE Type List", "configuration of the MBS session resources", [.supported], none⟩, ⟨change, inBroadcastChange "Supported UE Type List", "configuration of the MBS session resources", [.supported], none⟩,
    ⟨multicastUpdate, inMulticastUpdate "MBS Session TNL Information 5GC", "update of the related NG-U resources", [], none⟩]

def nodeUseCases : List UseCase := pagingUseCases ++ configurationUseCases ++ serviceUseCases

/-- The NG-RAN node uses what these messages give, for what the text says, if supported where it says so. An IE that another one replaces is used only if this other one is not beside it: the Paging DRX and the NB-IoT Paging DRX, a name and its extended name. What an NG SETUP RESPONSE says of the GUAMIs and of the PLMNs is used if it comes from an AMF and the node does not support A-IoT only.
"transfer to the UE" is as specified in TS 38.331 and TS 36.331, "broadcast together with the warning message" as in TS 36.331 and TS 38.331. The percentage of the AMF Traffic Load Reduction Indication IE applies to the traffic that the Overload Action IE identifies; that of a slice, to the UEs whose requested NSSAI only includes S-NSSAIs of the list, and to what the Slice Overload Response IE indicates. -/
abbrev usesInterfaceIes : Rule Use where
  sources := [⟨"38.413", "8.5.1.2"⟩, ⟨"38.413", "8.5.2.2"⟩, ⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.3.2"⟩, ⟨"38.413", "8.7.6.2"⟩, ⟨"38.413", "8.7.7.2"⟩, ⟨"38.413", "8.7.8.2"⟩, ⟨"38.413", "8.8.2.2"⟩, ⟨"38.413", "8.9.1.2"⟩, ⟨"38.413", "8.12.1.2"⟩, ⟨"38.413", "8.14.2.2"⟩,
    ⟨"38.413", "8.17.1.2"⟩, ⟨"38.413", "8.17.2.2"⟩, ⟨"38.413", "8.18.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ nodeUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨paging_, ["Paging Origin"], [], word "Paging Origin" "non-3GPP", "transfer to the UE", some (word "Paging Origin" "non-3GPP")⟩
  broken := ⟨"UE RADIO CAPABILITY CHECK REQUEST", ["UE Radio Capability"], [], raw "UE Radio Capability" [1], "value of the IMS Voice Support Indicator", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesInterfaceIes.watch : Watch usesInterfaceIes where read := usesOf nodeUseCases

def notApplicable : List (List String) := [["AMF Name"], ["Served GUAMI List"], ["Relative AMF Capacity"], ["PLMN Support List"], inGuami "Backup AMF Name", inGuami "Extended Backup AMF Name", inGuami "GUAMI Type", inPlmnItem]
def nodeIgnoreCases : List IgnoreCase :=
  let ipSec (path : List String) : IgnoreCase := ⟨downlinkSon, path ++ ["Xn Extended Transport Layer Addresses", "IP-Sec Transport Layer Address"], some (.given (.notSo "it uses one IPsec tunnel for all NG and Xn traffic"))⟩
  [⟨paging_, ["Paging DRX"], some (without_ "NB-IoT Paging DRX")⟩, ⟨"WRITE-REPLACE WARNING REQUEST", ["Warning Security Information"], none⟩, ⟨locationControl, inLocationType ["Area of Interest List"], some forPresence⟩,
    ipSec (inSon ["Xn TNL Configuration Info"]), ipSec (inReply [])] ++
  [ngSetUp, amfUpdate, "NG REMOVAL RESPONSE"].map (⟨·, ["AMF Name"], some (without_ "Extended AMF Name")⟩) ++ [(ngSetUp, "Served GUAMI List"), (amfUpdate, "Served GUAMI List"), (amfStatus, "Unavailable GUAMI List")].map (fun (m, l) => ⟨m, [l, "Backup AMF Name"], some (without_ "Extended Backup AMF Name")⟩) ++
  notApplicable.map (⟨ngSetUp, ·, some .notForAiot⟩)

/-- The NG-RAN node ignores these IEs, each `unless_` its circumstance is true: the Paging DRX beside an NB-IoT Paging DRX; a name beside its extended name; the AMF Name, Served GUAMI List, Relative AMF Capacity and PLMN Support List IEs, with what is in them, if the AIOTF sends the NG SETUP RESPONSE or the node only supports A-IoT; the Warning Security Information in any case;
the Area of Interest List for an event type that does not report the presence of the UE; the IP-Sec Transport Layer Address if one IPsec tunnel is used for all NG and Xn traffic. -/
abbrev ignoresInterfaceIes : Rule Use where
  sources := [⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.3.2"⟩, ⟨"38.413", "8.7.9.2"⟩, ⟨"38.413", "8.8.2.2"⟩, ⟨"38.413", "8.12.1.3"⟩, ⟨"38.413", "9.2.4.1"⟩, ⟨"38.413", "9.2.6.2"⟩, ⟨"38.413", "9.2.6.7"⟩, ⟨"38.413", "9.2.6.10"⟩, ⟨"38.413", "9.2.6.17"⟩, ⟨"38.413", "9.2.8.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ nodeIgnoreCases, c.covers x = true
  demands x := x.used = none
  respected := ⟨"NG REMOVAL RESPONSE", ["AMF Name"], [], word "AMF Name" "A", "human readable name of the AMF", none⟩
  broken := ⟨paging_, ["Paging DRX"], [], word "Paging DRX" "v128", "TS 38.304 and TS 36.304", some (word "Paging DRX" "v128")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresInterfaceIes.watch : Watch ignoresInterfaceIes where read := usesToIgnore nodeIgnoreCases nodeUseCases

def nodePermittedCases : List UseCase :=
  let attempt := inPagingHelp ["Paging Attempt Information"]; let amfName := "human readable name of the AMF"
  useAll [paging_] ["Paging Priority"] "TS 23.501" [] ++ useAll [paging_] ["UE Radio Capability for Paging"] "specific paging schemes" [] ++
  [⟨paging_, inPagingHelp ["Assistance Data for Recommended Cells"], "TS 38.300", [], none⟩, ⟨paging_, attempt, "TS 38.300", [.given (.beside "Assistance Data for Recommended Cells")], none⟩, ⟨paging_, attempt ++ ["Next Paging Area Scope"], "TS 38.300", [], none⟩,
    ⟨paging_, inPagingHelp ["Paging Assistance Data for CE Capable UE"], "TS 36.300", [], none⟩, ⟨paging_, inPagingHelp ["NPN Paging Assistance Information"], "determining the cells where paging is performed", [], none⟩,
    ⟨ngSetUp, ["Extended AMF Name"], amfName, [], none⟩, ⟨amfUpdate, ["Extended AMF Name"], amfName, [], none⟩, ⟨"NG REMOVAL RESPONSE", ["Extended AMF Name"], amfName, [], none⟩, ⟨amfUpdate, ["AMF Name"], amfName, [without_ "Extended AMF Name"], none⟩,
    ⟨amfUpdate, ["Relative AMF Capacity"], "TS 23.501", [], none⟩, ⟨downlinkSon, inSon ["Xn TNL Configuration Info", "Xn Extended Transport Layer Addresses"], "ACL functionality configuration", [.given (.so "the ACL functionality is deployed")], none⟩,
    ⟨downlinkSon, inReply ["Xn Extended Transport Layer Addresses"], "ACL functionality configuration", [.given (.so "the ACL functionality is deployed")], none⟩,
    ⟨downlinkSon, inReply [], "initiation of the Xn TNL establishment", [.given (.so "it had requested the SON information")], none⟩, ⟨downlinkSon, inSon ["SON Information", "SON Information Report"], "TS 38.300", [], none⟩,
    ⟨downlinkSon, ["EN-DC SON Configuration Transfer", "SON Information", "SON Information Report"], "TS 38.300", [], none⟩,
    ⟨downlinkSon, inInterSystem ["Inter-system SON Information Report"], "TS 38.300", [], none⟩, ⟨downlinkSon, inInterSystem ["Inter-system SON Information Reply"], "TS 38.300", [], none⟩,
    ⟨downlinkSon, inInterSystem ["Inter-system SON Information Request"], "TS 38.300", [.given (.isNot reportingSystem ["No Reporting"])], none⟩, ⟨"DOWNLINK RIM INFORMATION TRANSFER", ["RIM Information Transfer"], "RIM functionality, as specified in TS 38.300", [], none⟩,
    ⟨"INVENTORY REQUEST", ["Inventory Request Transfer", "Inventory Assistance Information"], "TS 38.300", [], none⟩]

/-- The NG-RAN node may use these IEs, for what the text says. -/
abbrev mayUseInterfaceIes : Rule Use where
  sources := [⟨"38.413", "8.5.1.2"⟩, ⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.3.2"⟩, ⟨"38.413", "8.7.9.2"⟩, ⟨"38.413", "8.8.2.2"⟩, ⟨"38.413", "8.16.2.2"⟩, ⟨"38.413", "8.20.1.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ nodePermittedCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨paging_, ["Paging Priority"], [], num "Paging Priority" 1, "TS 23.501", some (num "Paging Priority" 1)⟩
  broken := ⟨paging_, ["Paging Priority"], [], num "Paging Priority" 1, "TS 23.501", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseInterfaceIes.watch : Watch mayUseInterfaceIes where read := usesOf nodePermittedCases

/-! ## AMF and AIOTF -/

def coreStoreCases : List StoreCase := storeAll [capabilityInfo] ["UE Radio Capability", "UE Radio Capability for Paging", "UE Radio Capability – E-UTRA Format"] [] ++ storeAll [capabilityInfo] ["XR Device with 2Rx"] [.supported] ++
  storeAll [setupNg, ranUpdate] ["Additional ULI"] [.supported] ++ storeAll [ranUpdate] ["Supported TA List", "NB-IoT Default Paging DRX"] []

/-- The AMF stores what an NG-RAN node says of itself and of the radio capability of a UE: the content received replaces what the AMF had. The Supported TA List IE of a RAN CONFIGURATION UPDATE replaces the whole list of supported TAs, with the slices of each TA. -/
abbrev amfStoresInterfaceIes : Rule Storing where
  sources := [⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.14.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ∃ c ∈ coreStoreCases, c.covers x = true
  demands x := x.stored = some x.received
  respected := ⟨capabilityInfo, ["UE Radio Capability"], [], raw "UE Radio Capability" [2], some (raw "UE Radio Capability" [2])⟩
  broken := ⟨ranUpdate, ["NB-IoT Default Paging DRX"], [], word "NB-IoT Default Paging DRX" "rf256", some (word "NB-IoT Default Paging DRX" "rf128")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStoresInterfaceIes.watch : Watch amfStoresInterfaceIes where read := storingsOf coreStoreCases

def coreUseCases : List UseCase :=
  let located := "location of the UEs that the NG-RAN node serves, as specified in TS 23.501"
  let ofTas (m : String) (when_ : List Circumstance) : List UseCase := [⟨m, ["Supported TA List", "RAT Information"], "TS 23.502", when_, none⟩, ⟨m, inTaItem, "the NG-RAN node supports the S-NSSAIs for the tracking area and the SNPN", .given ofNid :: when_, none⟩,
    ⟨m, ["Supported TA List", "Broadcast PLMN List", "TAI NSAG Support List"], "TS 23.501", .supported :: when_, none⟩]
  useAll [setupNg] ["NB-IoT Default Paging DRX"] "paging" [] ++ ofTas setupNg [.notAiotOnly] ++ ofTas ranUpdate [] ++ useAll [setupNg, ranUpdate] ["Additional ULI"] located [.supported] ++
  useAll [setupNg] ["Additional ULI"] "the NG-RAN node supports the WAB-gNB functionality" [.supported] ++ useAll [ranUpdate] ["Supported TA List"] "registration area management of the UE" [] ++
  useAll [ranUpdate] ["Global RAN Node ID"] "association of the TNLA with the NG-C interface instance" [] ++
  [⟨uplinkSon, inSon ["Target RAN Node ID SON", "NR CGI"], "identification of the target gNB, as specified in TS 38.300", [.supported, .given (.lacks (inSon ["SON Information", "SON Information Reply"]))], none⟩,
    ⟨"CELL TRAFFIC TRACE", ["Privacy Indicator"], "anonymization of MDT data, as specified in TS 32.422", [], none⟩,
    ⟨capabilityInfo, ["UE Radio Capability for Paging"], "TS 23.501", [.supported, .given (.has ["UE Radio Capability for Paging", "UE Radio Capability for Paging of NR"]), .given (.has ["UE Radio Capability for Paging", "UE Radio Capability for Paging of E-UTRA"])], none⟩,
    ⟨capabilityInfo, ["UE Radio Capability – E-UTRA Format"], "TS 23.501", [.supported], none⟩, ⟨capabilityInfo, ["XR Device with 2Rx"], "the UE is a 2Rx XR UE", [.supported], none⟩]

/-- The AMF uses what an NG-RAN node says of itself, of a UE or of a trace, for what the text says, if supported where it says so. What the Supported TA List IE of an NG SETUP REQUEST holds is not used if the node only supports A-IoT. -/
abbrev amfUsesInterfaceIes : Rule Use where
  sources := [⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.8.1.2"⟩, ⟨"38.413", "8.11.4.2"⟩, ⟨"38.413", "8.14.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ∃ c ∈ coreUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨setupNg, ["NB-IoT Default Paging DRX"], [], word "NB-IoT Default Paging DRX" "rf128", "paging", some (word "NB-IoT Default Paging DRX" "rf128")⟩
  broken := ⟨"CELL TRAFFIC TRACE", ["Privacy Indicator"], [], word "Privacy Indicator" "Logged MDT", "anonymization of MDT data, as specified in TS 32.422", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUsesInterfaceIes.watch : Watch amfUsesInterfaceIes where read := usesOf coreUseCases

def coreIgnoreCases : List IgnoreCase := [setupNg, ranUpdate].map (⟨·, ["RAN Node Name"], some (without_ "Extended RAN Node Name")⟩) ++ [⟨"CELL TRAFFIC TRACE", ["Trace Collection Entity IP Address"], some (without_ "Trace Collection Entity URI")⟩]

/-- The AMF ignores the RAN Node Name IE beside an Extended RAN Node Name IE, and the Trace Collection Entity IP Address IE beside a Trace Collection Entity URI IE. -/
abbrev amfIgnoresInterfaceIes : Rule Use where
  sources := [⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "9.2.10.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ∃ c ∈ coreIgnoreCases, c.covers x = true
  demands x := x.used = none
  respected := ⟨setupNg, ["RAN Node Name"], [], word "RAN Node Name" "A", "human readable name of the NG-RAN node", none⟩
  broken := ⟨ranUpdate, ["RAN Node Name"], [], word "RAN Node Name" "A", "human readable name of the NG-RAN node", some (word "RAN Node Name" "A")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfIgnoresInterfaceIes.watch : Watch amfIgnoresInterfaceIes where read := usesToIgnore coreIgnoreCases coreUseCases

def targetNodeCase : UseCase := ⟨uplinkSon, inSon ["Target RAN Node ID SON", "Global RAN Node ID"], "identification of the target NG-RAN node", [.supported, .given (.beside "NR CGI"), .given (.lacks (inSon ["SON Information", "SON Information Reply"]))], none⟩
/-- If the NR CGI IE is in the Target RAN Node ID SON IE, an AMF that supports it ignores the Global RAN Node ID IE there. The NR CGI IE itself is ignored if the message has the SON Information Reply IE (9.3.3.6). -/
abbrev targetCellPrevails : Rule Use where
  sources := [⟨"38.413", "8.8.1.2"⟩, ⟨"38.413", "9.3.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := targetNodeCase.covers x = true
  demands x := x.used = none
  respected := ⟨uplinkSon, targetNodeCase.path, targetNodeCase.when_, num "Global RAN Node ID" 2, targetNodeCase.purpose, none⟩
  broken := ⟨uplinkSon, targetNodeCase.path, targetNodeCase.when_, num "Global RAN Node ID" 2, targetNodeCase.purpose, some (num "Global RAN Node ID" 2)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetCellPrevails.watch : Watch targetCellPrevails where read := usesOf [targetNodeCase]

def corePermittedCases : List UseCase :=
  let node := "human readable name of the NG-RAN node"
  [setupNg, ranUpdate].flatMap (fun m => [⟨m, ["RAN Node Name"], node, [without_ "Extended RAN Node Name"], none⟩, ⟨m, ["Extended RAN Node Name"], node, [], none⟩]) ++
  [⟨setupNg, ["Global RAN Node ID"], "verification of the identity of the gNB, as specified in TS 33.545", [], none⟩, ⟨setupNg, ["Supported TA List", "Configured TAC Indication"], "optimisation of the NG-C signalling towards the NG-RAN node", [.notAiotOnly], some "true"⟩,
    ⟨ranUpdate, ["Supported TA List", "Configured TAC Indication"], "optimisation of the NG-C signalling towards the NG-RAN node", [], some "true"⟩]

/-- The AMF may use these IEs, for what the text says. -/
abbrev amfMayUseInterfaceIes : Rule Use where
  sources := [⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "9.2.6.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := ∃ c ∈ corePermittedCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨setupNg, ["Extended RAN Node Name"], [], word "Extended RAN Node Name" "A", "human readable name of the NG-RAN node", some (word "Extended RAN Node Name" "A")⟩
  broken := ⟨setupNg, ["Extended RAN Node Name"], [], word "Extended RAN Node Name" "A", "human readable name of the NG-RAN node", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayUseInterfaceIes.watch : Watch amfMayUseInterfaceIes where read := usesOf corePermittedCases

def aiotUseCases : List UseCase := ([setupNg, ranUpdate].flatMap fun m => [("A-IoT only", "the NG-RAN node only supports A-IoT radio"), ("A-IoT and NR Uu", "the NG-RAN node supports both A-IoT radio and NR Uu radio")].map fun (v, p) => ⟨m, ["A-IoT Support"], p, [.supported], some v⟩) ++
  [⟨"INVENTORY REPORT", ["Inventory Report Transfer", "Reader Report List"], "TS 23.369", [], none⟩]

/-- The receiver of the A-IoT Support IE, the AMF or the AIOTF, considers, if it supports the IE, that the NG-RAN node only supports A-IoT radio, or both A-IoT radio and NR Uu radio, as the IE says. The A-IoT CN node, the AIOTF or the AMF, takes into account the Reader Report List of an INVENTORY REPORT as TS 23.369 specifies. -/
abbrev considersAiotSupport : Rule Use where
  sources := [⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.20.2.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF"]
  applies x := ∃ c ∈ aiotUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨setupNg, ["A-IoT Support"], [.supported], word "A-IoT Support" "A-IoT only", "the NG-RAN node only supports A-IoT radio", some (word "A-IoT Support" "A-IoT only")⟩
  broken := ⟨ranUpdate, ["A-IoT Support"], [.supported], word "A-IoT Support" "A-IoT and NR Uu", "the NG-RAN node supports both A-IoT radio and NR Uu radio", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def considersAiotSupport.watch : Watch considersAiotSupport where read := usesOf aiotUseCases

def aiotIgnoreCases : List IgnoreCase := ([["Supported TA List"], ["Default Paging DRX"], ["Supported TA List", "RAT Information"], ["Supported TA List", "Configured TAC Indication"], inTaItem, ["Supported TA List", "Broadcast PLMN List", "TAI NSAG Support List"]]).map (⟨setupNg, ·, some .notAiotOnly⟩)

/-- The receiver of an NG SETUP REQUEST whose A-IoT Support IE is "A-IoT only", if it supports this IE, ignores the Supported TA List IE, with what is in it, and the Default Paging DRX IE. -/
abbrev ignoresWhatAiotDoesNotNeed : Rule Use where
  sources := [⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "9.2.6.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF"]
  applies x := ∃ c ∈ aiotIgnoreCases, c.covers x = true
  demands x := x.used = none
  respected := ⟨setupNg, ["Default Paging DRX"], [], word "Default Paging DRX" "v128", "paging", none⟩
  broken := ⟨setupNg, ["Default Paging DRX"], [], word "Default Paging DRX" "v128", "paging", some (word "Default Paging DRX" "v128")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresWhatAiotDoesNotNeed.watch : Watch ignoresWhatAiotDoesNotNeed where read := usesToIgnore aiotIgnoreCases (coreUseCases ++ corePermittedCases)

/-! ## MB-SMF -/

def mbSmfUseCases : List UseCase :=
  let endpoint := "downlink termination point for the shared NG-U transport"; let i := "Shared NG-U Unicast TNL Information"; let t := "Broadcast Transport Request Transfer"; let n := "MBS Session TNL Information NG-RAN"
  [⟨"BROADCAST SESSION TRANSPORT REQUEST", [t, n, "location independent", i], endpoint, [], none⟩, ⟨"BROADCAST SESSION TRANSPORT REQUEST", [t, n, "location dependent", "MBS Session TNL Information NG-RAN List", i], endpoint, [], none⟩,
    ⟨"DISTRIBUTION SETUP REQUEST", ["MBS Distribution Setup Request Transfer", i], endpoint, [], none⟩, ⟨"DISTRIBUTION SETUP REQUEST", ["MBS Distribution Setup Request Transfer", "TAI MBS Support List"], "TS 23.247", [.supported], none⟩]

/-- The MB-SMF uses the endpoint that the NG-RAN node gives, through the AMF, as the downlink termination point for the shared NG-U transport of a broadcast or a multicast session, for each area session if the session depends on the location; and, if it supports it, the TAI MBS Support List IE. -/
abbrev mbSmfUsesIes : Rule Use where
  sources := [⟨"38.413", "8.17.5.2"⟩, ⟨"38.413", "8.18.1.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := ∃ c ∈ mbSmfUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨"DISTRIBUTION SETUP REQUEST", ["MBS Distribution Setup Request Transfer", "TAI MBS Support List"], [.supported], list "TAI MBS Support List" [], "TS 23.247", some (list "TAI MBS Support List" [])⟩
  broken := ⟨"DISTRIBUTION SETUP REQUEST", ["MBS Distribution Setup Request Transfer", "Shared NG-U Unicast TNL Information"], [], num "Shared NG-U Unicast TNL Information" 7, "downlink termination point for the shared NG-U transport", some (num "Shared NG-U Unicast TNL Information" 8)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfUsesIes.watch : Watch mbSmfUsesIes where read := usesOf mbSmfUseCases true

/-! Every purpose used here is listed in the vocabulary, for this IE, and so is every IE that a node has to support. -/
def interfaceUses : List UseCase := nodeUseCases ++ nodePermittedCases ++ coreUseCases ++ [targetNodeCase] ++ corePermittedCases ++ aiotUseCases ++ mbSmfUseCases
def interfaceStores : List StoreCase := nodeStoreCases ++ namesToKeep ++ coreStoreCases
example : (interfaceUses.all fun c => purposes.any fun (p, l) => p == c.purpose && l.contains (c.path.getLastD "")) = true := by decide +kernel
example : (interfaceUses.all fun c => !c.when_.contains .supported || supportable.any (·.2.contains (supportName c.path))) = true := by decide +kernel
example : (interfaceStores.all fun c => !c.when_.contains .supported || supportable.any (·.2.contains (supportName c.path))) = true := by decide +kernel

end FiveG.Ngap
