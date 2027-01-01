import FiveG.Nas.Registration.Rejection
import FiveG.Nas.Reading

/-! What the UE does with "re-registration not required" and 5GMM cause #76 (24.501 5.5.2.3.2), and the "CAG information list" of a CONFIGURATION UPDATE COMMAND (5.4.4.3). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## #76 (Not authorized for this CAG or authorized for CAG cells only) -/

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED, stores it and resets the registration attempt counter. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev noCagStatus : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(over .gpp, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagStatus.watch : Watch noCagStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): a UE that gets a CAG list, in either of the two IEs that can carry it, while in its HPLMN or EHPLMN, replaces the stored one with it. The same after a SERVICE REJECT, and after a CONFIGURATION UPDATE COMMAND if the UE is not in SNPN access operation mode. The same after a REGISTRATION REJECT. The same after a REGISTRATION ACCEPT, if the UE set the CAG bit in its REGISTRATION REQUEST. -/
abbrev noCagReplaces : Rule (Step getsCagList) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ (¬ x.is isConfigurationUpdate ∨ x.isNot snpnMode) ∧ (x.is (carries 0x75) ∨ x.is (carries 0x71)) ∧ (¬ x.is registrationAccepted ∨ x.is (registrationRequestHad "the CAG bit")) ∧ x.is inHomePlmn ∧ x.concerns [updatesCag wholeList]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, true), (inHomePlmn, true)], deed := updatesCag wholeList, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, true), (inHomePlmn, true)], deed := updatesCag wholeList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagReplaces.watch : Watch noCagReplaces where read := fun es => onlyAbout [updatesCag wholeList] (ueSteps getsCagList .whole es ++ rejectedAs getsCagList [76] es ++ acceptedAs getsCagList es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): a UE that gets a CAG list, in either of the two IEs that can carry it, while in another PLMN, replaces the serving VPLMN's entry of the stored one with the serving VPLMN's entry received. The same after a SERVICE REJECT, and after a CONFIGURATION UPDATE COMMAND if the UE is not in SNPN access operation mode. The same after a REGISTRATION REJECT. The same after a REGISTRATION ACCEPT, if the UE set the CAG bit in its REGISTRATION REQUEST. -/
abbrev noCagReplacesEntry : Rule (Step getsCagList) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ (¬ x.is isConfigurationUpdate ∨ x.isNot snpnMode) ∧ (x.is (carries 0x75) ∨ x.is (carries 0x71)) ∧ (¬ x.is registrationAccepted ∨ x.is (registrationRequestHad "the CAG bit")) ∧ x.isNot inHomePlmn ∧ x.is cagListHasServingEntry ∧ x.concerns [updatesCag servingEntry]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, true), (inHomePlmn, false), (cagListHasServingEntry, true)], deed := updatesCag servingEntry, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, true), (inHomePlmn, false), (cagListHasServingEntry, true)], deed := updatesCag servingEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagReplacesEntry.watch : Watch noCagReplacesEntry where read := fun es => onlyAbout [updatesCag servingEntry] (ueSteps getsCagList .whole es ++ rejectedAs getsCagList [76] es ++ acceptedAs getsCagList es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): a UE that gets a CAG list, in either of the two IEs that can carry it, while in another PLMN absent from this list, removes this entry from the stored one. The same after a SERVICE REJECT, and after a CONFIGURATION UPDATE COMMAND if the UE is not in SNPN access operation mode. The same after a REGISTRATION REJECT. The same after a REGISTRATION ACCEPT, if the UE set the CAG bit in its REGISTRATION REQUEST. -/
abbrev noCagRemovesEntry : Rule (Step getsCagList) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ (¬ x.is isConfigurationUpdate ∨ x.isNot snpnMode) ∧ (x.is (carries 0x75) ∨ x.is (carries 0x71)) ∧ (¬ x.is registrationAccepted ∨ x.is (registrationRequestHad "the CAG bit")) ∧ x.isNot inHomePlmn ∧ x.isNot cagListHasServingEntry ∧ x.concerns [updatesCag servingEntryRemoved]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, true), (inHomePlmn, false), (cagListHasServingEntry, false)], deed := updatesCag servingEntryRemoved, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, true), (inHomePlmn, false), (cagListHasServingEntry, false)], deed := updatesCag servingEntryRemoved, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagRemovesEntry.watch : Watch noCagRemovesEntry where read := fun es => onlyAbout [updatesCag servingEntryRemoved] (ueSteps getsCagList .whole es ++ rejectedAs getsCagList [76] es ++ acceptedAs getsCagList es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): without a "CAG information list" received, from a CAG cell, the UE deletes the CAG-IDs of the cell from the "allowed CAG list" for the current PLMN, if they are authorized based on it. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noCagForgetsCell : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot (carries 0x75) ∧ x.isNot (carries 0x71) ∧ x.is cagCell ∧ x.is cellCagAuthorized ∧ x.concerns [updatesCag cellIdsDeleted]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, true), (cellCagAuthorized, true)], deed := updatesCag cellIdsDeleted, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, true), (cellCagAuthorized, true)], deed := updatesCag cellIdsDeleted, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagForgetsCell.watch : Watch noCagForgetsCell where read := fun es => onlyAbout [updatesCag cellIdsDeleted] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): from a non-CAG cell, without a "CAG information list" received, the UE stores in the entry for the current PLMN an "indication that the UE is only allowed to access 5GS via CAG cells". The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noCagStoresIndication : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot (carries 0x75) ∧ x.isNot (carries 0x71) ∧ x.isNot cagCell ∧ x.concerns [updatesCag indicationStored]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, false)], deed := updatesCag indicationStored, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, false)], deed := updatesCag indicationStored, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagStoresIndication.watch : Watch noCagStoresIndication where read := fun es => onlyAbout [updatesCag indicationStored] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): without a "CAG information list" received, from a non-CAG cell, if the stored "CAG information list" does not include an entry for the current PLMN, the UE adds it. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noCagAddsEntry : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot (carries 0x75) ∧ x.isNot (carries 0x71) ∧ x.isNot cagCell ∧ x.isNot hasCagEntry ∧ x.concerns [updatesCag entryAdded]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, false), (hasCagEntry, false)], deed := updatesCag entryAdded, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, false), (hasCagEntry, false)], deed := updatesCag entryAdded, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagAddsEntry.watch : Watch noCagAddsEntry where read := fun es => onlyAbout [updatesCag entryAdded] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): without a "CAG information list" received, from a non-CAG cell, if the UE does not have a stored "CAG information list", it creates one. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noCagCreatesList : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot (carries 0x75) ∧ x.isNot (carries 0x71) ∧ x.isNot cagCell ∧ x.isNot hasCagList ∧ x.concerns [updatesCag listCreated]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, false), (hasCagList, false)], deed := updatesCag listCreated, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, false), (hasCagList, false)], deed := updatesCag listCreated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagCreatesList.watch : Watch noCagCreatesList where read := fun es => onlyAbout [updatesCag listCreated] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): if a "CAG information list" is received, the UE neither deletes the CAG-IDs of the cell nor stores the indication by itself. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noCagOnlyReplaces : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ (x.is (carries 0x75) ∨ x.is (carries 0x71)) ∧ x.concerns [updatesCag cellIdsDeleted, updatesCag indicationStored]
  demands x := x.done = false
  respected := { facts := [(over .gpp, true), (carries 0x75, true)], deed := updatesCag cellIdsDeleted, done := false }
  broken := { facts := [(over .gpp, true), (carries 0x75, true)], deed := updatesCag cellIdsDeleted, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagOnlyReplaces.watch : Watch noCagOnlyReplaces where read := fun es => onlyAbout [updatesCag cellIdsDeleted, updatesCag indicationStored] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): from a CAG cell, without a "CAG information list" received, if the updated entry for the current PLMN does not include the indication, or includes it and one or more CAG-IDs are authorized based on the updated "allowed CAG list", or if there is no such entry, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell with the updated "CAG information list". After a SERVICE REJECT, the search is the same, and the state another one. After a REGISTRATION REJECT, the same at an initial registration, and only the search at a registration for mobility and periodic registration update, where the state is another one. -/
abbrev noCagCell : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot (carries 0x75) ∧ x.isNot (carries 0x71) ∧ x.is cagCell ∧ (x.isNot onlyViaCag ∨ x.is someCagAuthorized ∨ x.isNot hasUpdatedCagEntry) ∧ x.exceptService [enters limitedService] ∧ x.exceptUpdate [enters limitedService] ∧ x.concerns [enters limitedService, performs cellSearchCag]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, true), (onlyViaCag, false)], deed := enters limitedService, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, true), (onlyViaCag, false)], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagCell.watch : Watch noCagCell where read := fun es => onlyAbout [enters limitedService, performs cellSearchCag] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): from a CAG cell, without a "CAG information list" received, if the updated entry for the current PLMN includes the indication and no CAG-ID is authorized based on the updated "allowed CAG list", the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH and applies the PLMN selection process with the updated "CAG information list". After a SERVICE REJECT, the selection is the same, and the state another one. After a REGISTRATION REJECT, the same at an initial registration, and only the selection at a registration for mobility and periodic registration update, where the state is another one. -/
abbrev noCagCellPlmn : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot (carries 0x75) ∧ x.isNot (carries 0x71) ∧ x.is cagCell ∧ x.is onlyViaCag ∧ x.isNot someCagAuthorized ∧ ¬ x.isNot hasUpdatedCagEntry ∧ x.exceptService [enters plmnSearch] ∧ x.exceptUpdate [enters plmnSearch] ∧ x.concerns [enters plmnSearch, performs plmnSelectionCag]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, true), (onlyViaCag, true), (someCagAuthorized, false)], deed := enters plmnSearch, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x75, false), (carries 0x71, false), (cagCell, true), (onlyViaCag, true), (someCagAuthorized, false)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagCellPlmn.watch : Watch noCagCellPlmn where read := fun es => onlyAbout [enters plmnSearch, performs plmnSelectionCag] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): from a non-CAG cell, if one or more CAG-IDs are authorized based on the "allowed CAG list" for the current PLMN, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell with the updated CAG information. After a SERVICE REJECT, the search is the same, and the state another one. After a REGISTRATION REJECT, the same at an initial registration, and only the search at a registration for mobility and periodic registration update, where the state is another one. -/
abbrev noCagNonCag : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot cagCell ∧ x.is someCagAuthorized ∧ x.exceptService [enters limitedService] ∧ x.exceptUpdate [enters limitedService] ∧ x.concerns [enters limitedService, performs cellSearchCag]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (cagCell, false), (someCagAuthorized, true)], deed := enters limitedService, done := true }
  broken := { facts := [(over .gpp, true), (cagCell, false), (someCagAuthorized, true)], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagNonCag.watch : Watch noCagNonCag where read := fun es => onlyAbout [enters limitedService, performs cellSearchCag] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): from a non-CAG cell, if the "allowed CAG list" for the current PLMN authorizes no CAG-ID, the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH and applies the PLMN selection process with the updated "CAG information list". After a SERVICE REJECT, the selection is the same, and the state another one. After a REGISTRATION REJECT, the same at an initial registration, and only the selection at a registration for mobility and periodic registration update, where the state is another one. -/
abbrev noCagNonCagPlmn : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot cagCell ∧ x.isNot someCagAuthorized ∧ x.exceptService [enters plmnSearch] ∧ x.exceptUpdate [enters plmnSearch] ∧ x.concerns [enters plmnSearch, performs plmnSelectionCag]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (cagCell, false), (someCagAuthorized, false)], deed := enters plmnSearch, done := true }
  broken := { facts := [(over .gpp, true), (cagCell, false), (someCagAuthorized, false)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagNonCagPlmn.watch : Watch noCagNonCagPlmn where read := fun es => onlyAbout [enters plmnSearch, performs plmnSelectionCag] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

/-- #76 (Not authorized for this CAG or authorized for CAG cells only): if the message was received via 3GPP access and the UE is in single-registration mode, it in addition sets the EPS update status to EU3 ROAMING NOT ALLOWED, resets the attach attempt counter and enters EMM-DEREGISTERED. After a SERVICE REJECT, only the EPS update status. The same after a REGISTRATION REJECT. -/
abbrev noCagEps : Rule (Step (refused [76])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ x.is (over .gpp) ∧ ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is singleRegistration ∧ x.exceptService [resets attachCounter, entersEmm emmDeregistered] ∧ x.concerns [setsEpsStatus epsRoamingNotAllowed, resets attachCounter, entersEmm emmDeregistered]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (singleRegistration, true)], deed := setsEpsStatus epsRoamingNotAllowed, done := true }
  broken := { facts := [(over .gpp, true), (singleRegistration, true)], deed := setsEpsStatus epsRoamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagEps.watch : Watch noCagEps where read := fun es => onlyAbout [setsEpsStatus epsRoamingNotAllowed, resets attachCounter, entersEmm emmDeregistered] (ueSteps (refused [76]) .whole es ++ rejectedAs (refused [76]) [76] es)

end FiveG.Nas
