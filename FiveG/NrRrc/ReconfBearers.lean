import FiveG.NrRrc.ReconfChannels

/-! The radio bearers of a RadioBearerConfig (38.331 5.3.5.6).

A deed on one bearer is about it, as in "SRB 2", "DRB 3" or "MRB 1", and `reconfHas` says with the kinds "SRB", "DRB" and "MRB" which ones the UE has. `keyToUse of DRB 3` is "master" or "secondary"; a PDU session is written "PDU 1". -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word)

def rrcConnectionReconfiguration := "RRCConnectionReconfiguration"
def reconfSrbRelease := "srb-ToRelease"
/-- The UE carries out a message, of NR or of E-UTRA, that has a RadioBearerConfig. -/
def reconfBearerHeeds {l : List Act} (x : RrcDeed l) : Bool :=
  (reconfHeeds x || x.got rrcSetup || resumeHeeds x || x.got rrcConnectionReconfiguration) && (x.message.has "radioBearerConfig" || x.message.has "radioBearerConfig2")
def reconfIs (kind : String) : SiCase := fun x => (reconfItem x).startsWith kind
/-- A list of bearers of this kind has the one that the deed is about. -/
def reconfBearerIn (kind field : String) : SiCase := fun x => (x.message.all field).any fun n => kind ++ " " ++ n == reconfItem x
def reconfBearerAdds : SiCase := fun x => reconfBearerIn "SRB" generalSrbAdd x || reconfBearerIn "DRB" generalDrbAdd x || reconfBearerIn "MRB" generalMrbAdd x
/-- The bearer is part of the configuration of the UE; with fullConfig, only an SRB still is. -/
def reconfBearerHeld : SiCase := fun x => reconfOwns x "SRB" || (!reconfFull x && (reconfOwns x "DRB" || reconfOwns x "MRB"))
def reconfBearerNew : SiCase := fun x => reconfBearerAdds x && !reconfBearerHeld x
def reconfBearerOld : SiCase := fun x => reconfBearerAdds x && reconfBearerHeld x
/-- The UE keeps the PDCP entity of the source and changes the one of the target: a DAPS bearer, or an SRB while there is one. -/
def reconfBearerDaps : SiCase := fun x => (reconfIs "SRB" x && reconfDaps x) || x.message.says "daps-Config" (reconfItem x) || reconfOwns x "DAPS bearer"
def reconfBearerPlain : SiCase := fun x => reconfBearerOld x && !reconfBearerDaps x
def reconfBearerAgain : SiCase := fun x => reconfBearerPlain x && reconfListed "reestablishPDCP" x

/-! ## Which clause, and what is released -/

/-- Kinds for `reconfHas`: once the message is applied, this PDU session, or this MBS multicast session, has an SDAP entity and no DRB, or no multicast MRB, associated with it. -/
def reconfSessionWithoutDrb := "SDAP entity of a PDU session left without DRB"
def reconfSessionWithoutMrb := "SDAP entity of an MBS multicast session left without multicast MRB"
def reconfBearerParts : List (Act × SiCase) :=
  [(actsAs "5.3.5.6.2", siField reconfSrbRelease), (actsAs "5.3.5.6.3", fun x => x.message.has generalSrbAdd || reconfDaps x), (actsAs "5.3.5.6.4", siField generalDrbRelease), (actsAs "5.3.5.6.5", siField generalDrbAdd),
   (actsAs "5.3.5.6.6", siField generalMrbRelease), (actsAs "5.3.5.6.7", siField generalMrbAdd)] ++
  [reconfSessionWithoutDrb, reconfSessionWithoutMrb].flatMap fun k => [(releasing k, fun x => reconfOwns x k), (informsUpper "release of the user plane resources of the session" k, fun x => reconfOwns x k)]
/-- What the full configuration of 5.3.5.11 may ask for by itself: releases, and what upper layers are told of them. -/
def reconfFullReleases : List Act := [actsAs "5.3.5.6.4", actsAs "5.3.5.6.6"] ++ [reconfSessionWithoutDrb, reconfSessionWithoutMrb].flatMap fun k => [releasing k, informsUpper "release of the user plane resources of the session" k]
/-- On a RadioBearerConfig, each only in its case, the UE releases SRB3 to SRB6 as in 5.3.5.6.2 if one is to be released, adds or changes SRBs as in 5.3.5.6.3 if one is listed or a DAPS bearer is configured, releases DRBs as in 5.3.5.6.4, adds or changes them as in 5.3.5.6.5, releases multicast MRBs as in 5.3.5.6.6, and adds or changes them as in 5.3.5.6.7, for the list of each. It then releases each SDAP entity of a PDU session left without an associated DRB, and of an MBS multicast session left without an associated multicast MRB, and tells upper layers of the release of the user plane resources of that session. With fullConfig, a release that none of these cases asks for is left to 5.3.5.11. -/
abbrev reconfAppliesBearers : Rule (RrcDeed (reconfBearerParts.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfBearerHeeds x ∧ (reconfFull x && !siDue x reconfBearerParts && reconfFullReleases.contains (FiveG.NrIdle.kind x.deed)) = false ∧ siInCases x reconfBearerParts
  demands x := x.done = siDue x reconfBearerParts
  respected := reconfAt [("radioBearerConfig", present), (generalDrbAdd, "1")] (actsAs "5.3.5.6.5")
  broken := reconfAt [("radioBearerConfig", present), (generalDrbAdd, "1")] (actsAs "5.3.5.6.4")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfAppliesBearers.watch : Watch reconfAppliesBearers where read := rrcDeeds (reconfBearerParts.map (·.1))

/-- Kinds for `reconfHas`: the DRB has an SDAP entity; it has an eps-BearerIdentity; a new bearer, of NR or E-UTRA, comes with the same eps-BearerIdentity. -/
def reconfDrbOfSdap := "DRB associated with an SDAP entity"
def reconfDrbOfEps := "DRB associated with an eps-BearerIdentity"
def reconfEpsTaken := "DRB whose eps-BearerIdentity a new bearer takes"
/-- The bearer is listed for release and configured, or the full configuration releases it. -/
def reconfBearerGoes (kind field clause : String) : SiCase := fun x => (reconfBearerHeeds x && reconfBearerIn kind field x && reconfOwns x kind) || (reconfFull x && reconfIs kind x && x.didEarlier (reconfOn (actsAs clause) (reconfItem x)))
def reconfDrbGoes : SiCase := reconfBearerGoes "DRB" generalDrbRelease "5.3.5.6.4"
def reconfBearerGoCases : List (Act × SiCase) :=
  [(releasing "PDCP entity and identity of the bearer", fun x => (reconfBearerHeeds x && reconfBearerIn "SRB" reconfSrbRelease x) || reconfDrbGoes x || reconfBearerGoes "MRB" generalMrbRelease "5.3.5.6.6" x),
   (carriesOut "indication of the release of the DRB to its SDAP entity", fun x => reconfDrbGoes x && reconfOwns x reconfDrbOfSdap), (informsUpper "release of the DRB and of its eps-BearerIdentity", fun x => reconfDrbGoes x && reconfOwns x reconfDrbOfEps && !reconfOwns x reconfEpsTaken)]
/-- The UE releases the PDCP entity and the identity of SRB3 to SRB6 where the message says so, of each DRB of drb-ToReleaseList and each multicast MRB of mrb-ToReleaseList that it has, and of each one that the full configuration of 5.3.5.11 releases; of no other bearer. For such a DRB it tells the SDAP entity associated with it, if there is one, and, if the DRB has an eps-BearerIdentity that no new bearer of NR or E-UTRA takes, it tells upper layers of the release of the DRB and of this identity. -/
abbrev reconfReleasesBearers : Rule (RrcDeed (reconfBearerGoCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.6.2"⟩, ⟨"38.331", "5.3.5.6.4"⟩, ⟨"38.331", "5.3.5.6.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (reconfBearerHeeds x = true ∨ reconfFull x = true) ∧ siInCases x reconfBearerGoCases
  demands x := x.done = siDue x reconfBearerGoCases
  respected := reconfAt [("radioBearerConfig", present), (generalDrbRelease, "2")] (reconfOn (releasing "PDCP entity and identity of the bearer") "DRB 2") [reconfHas "DRB" "DRB 2"]
  broken := reconfAt [("radioBearerConfig", present), (generalDrbRelease, "2")] (reconfOn (releasing "PDCP entity and identity of the bearer") "DRB 3") [reconfHas "DRB" "DRB 2", reconfHas "DRB" "DRB 3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfReleasesBearers.watch : Watch reconfReleasesBearers where read := rrcDeeds (reconfBearerGoCases.map (·.1))

/-! ## PDCP entities -/

def reconfSrbOfEutra := "SRB configured by E-UTRA with the same identity"
/-- The LTM cell switch requires a new master or secondary key. -/
def reconfLtmRekeys : SiCase := fun x => x.is reconfByLtm && (x.is reconfLtmNewKey || x.is reconfNewSkCounter)
/-- The parts of pdcp-Config that lower layers are told of when PDCP is re-established; those that only a DRB has. -/
def reconfContinues : List (String × Bool) := [("drb-ContinueROHC", false), ("drb-ContinueEHC-DL", false), ("drb-ContinueEHC-UL", true), ("drb-ContinueUDC", true)]
def reconfPdcpCases : List (Act × SiCase) :=
  [(establishing "PDCP entity of the bearer", reconfBearerNew), (carriesOut "configuration of the PDCP entity of the bearer by pdcp-Config", fun x => reconfBearerNew x && reconfListed "pdcp-Config" x),
   (carriesOut "configuration of the PDCP entity of the SRB by the default configuration of 9.2.1", fun x => reconfBearerNew x && reconfIs "SRB" x && !reconfListed "pdcp-Config" x),
   (carriesOut "association of the E-UTRA RLC entity and DCCH of the SRB with the NR PDCP entity", fun x => reconfBearerNew x && reconfOwns x reconfSrbOfEutra), (releasing "E-UTRA PDCP entity of the SRB", fun x => reconfBearerNew x && reconfOwns x reconfSrbOfEutra),
   (establishing "PDCP entity for the target cell group, configured as the source one, of the SRB", fun x => reconfDaps x && reconfOwns x "SRB"),
   (carriesOut "reconfiguration by pdcp-Config of the PDCP entity, for the target cell group, of the SRB", fun x => reconfBearerOld x && ["SRB 1", "SRB 2", "SRB 3"].contains (reconfItem x) && reconfDaps x && reconfListed "pdcp-Config" x),
   (carriesOut "reconfiguration of the PDCP entity of the DRB to configure DAPS, with the ciphering, integrity protection and ROHC functions of the target cell group, as 38.323, and by pdcp-Config", fun x => reconfBearerOld x && reconfIs "DRB" x && reconfBearerDaps x),
   (reestablishing "PDCP entity of the bearer, as 38.323", reconfBearerAgain), (carriesOut "trigger of SDU discard in the PDCP entity of the SRB, as 38.323", fun x => reconfBearerPlain x && !reconfBearerAgain x && reconfIs "SRB" x && reconfListed "discardOnPDCP" x && !reconfLtmRekeys x),
   (carriesOut "trigger of data recovery in the PDCP entity of the bearer, as 38.323", fun x => reconfBearerPlain x && !reconfBearerAgain x && !reconfIs "SRB" x && reconfListed "recoverPDCP" x),
   (carriesOut "reconfiguration by pdcp-Config of the PDCP entity of the bearer", fun x => reconfBearerPlain x && reconfListed "pdcp-Config" x), (carriesOut "update of the mrb-Identity to mrb-IdentityNew", fun x => reconfBearerOld x && reconfIs "MRB" x && x.message.has (resumeEntryOf "mrb-IdentityNew" (reconfItem x)))] ++
  reconfContinues.map fun (f, drbOnly) => (tellsLower (f ++ " configured"), fun x => reconfBearerAgain x && !reconfIs "SRB" x && (!drbOnly || reconfIs "DRB" x) && reconfListed f x)
/-- The steps that a UE with a DAPS bearer may take for another bearer when the Random Access to the target succeeds. -/
def reconfMayWait {l : List Act} (x : RrcDeed l) : Bool := reconfDaps x && !x.done && (x.deed.verb == "re-establishes" || FiveG.NrIdle.kind x.deed == carriesOut "trigger of data recovery in the PDCP entity of the bearer, as 38.323" || x.deed.verb == (tellsLower "").verb)

/-- What the UE does with the PDCP entity of each SRB, DRB and multicast MRB that the message adds or modifies, each only in its case.
    Of a bearer that it does not have, as a DRB or a multicast MRB with fullConfig: it establishes one and configures it by pdcp-Config; that of an SRB without pdcp-Config, by the default configuration of 9.2.1. If E-UTRA has configured an SRB with the same identity, it associates the E-UTRA RLC entity and DCCH of that one with the NR PDCP entity and releases the E-UTRA PDCP entity.
    Of a bearer that it has: with reestablishPDCP, it re-establishes the entity, and for a DRB tells lower layers of drb-ContinueROHC, drb-ContinueEHC-DL, drb-ContinueEHC-UL and drb-ContinueUDC where pdcp-Config has them, for a multicast MRB of the first two; otherwise it triggers, with discardOnPDCP, the discard of SDUs for an SRB, but not in an LTM cell switch that requires a new master or secondary key, and, with recoverPDCP, the data recovery for a DRB or a multicast MRB. It reconfigures the entity by pdcp-Config if it is there. It changes the identity of a multicast MRB with mrb-IdentityNew.
    With a DAPS bearer configured, it establishes for each SRB an entity for the target cell group, configured as the one of the source, and, for SRB1 to SRB3, only reconfigures this one by pdcp-Config; for the DAPS bearer, it reconfigures the entity to configure DAPS with the functions of the target cell group, and by pdcp-Config. For another bearer, the re-establishment or the recovery may then wait for the Random Access to the target: the rule does not ask for them at once. -/
abbrev reconfSetsPdcp : Rule (RrcDeed (reconfPdcpCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.6.3"⟩, ⟨"38.331", "5.3.5.6.5"⟩, ⟨"38.331", "5.3.5.6.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfBearerHeeds x ∧ reconfMayWait x = false ∧ siInCases x reconfPdcpCases
  demands x := x.done = siDue x reconfPdcpCases
  respected := reconfAt [("radioBearerConfig", present), (generalSrbAdd, "2")] (reconfOn (carriesOut "configuration of the PDCP entity of the SRB by the default configuration of 9.2.1") "SRB 2")
  broken := reconfAt [("radioBearerConfig", present), (generalDrbAdd, "3"), ("reestablishPDCP", "DRB 3"), ("recoverPDCP", "DRB 3")] (reconfOn (carriesOut "trigger of data recovery in the PDCP entity of the bearer, as 38.323") "DRB 3") [reconfHas "DRB" "DRB 3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSetsPdcp.watch : Watch reconfSetsPdcp where read := rrcDeeds (reconfPdcpCases.map (·.1))

/-- The deeds on one element of mrb-ToAddModList that have been done since the message, and the elements before this one. -/
def reconfMrbsDone {l : List Act} (x : RrcDeed l) : List String := (x.earlier.filter fun a => (word a.about).startsWith "MRB" && reconfPdcpCases.any fun c => c.1 == FiveG.NrIdle.kind a).map fun a => word a.about
/-- The elements that follow this one in the list. -/
def reconfMrbsAfter : List String → String → List String
  | [], _ => []
  | n :: r, item => if "MRB " ++ n == item then r.map ("MRB " ++ ·) else reconfMrbsAfter r item
/-- The UE treats the elements of mrb-ToAddModList in their order: it does nothing for a multicast MRB once it has begun with one that follows it in the list. -/
abbrev reconfMrbsInOrder : Rule (RrcDeed (reconfPdcpCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.6.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfBearerHeeds x ∧ x.done = true ∧ reconfBearerIn "MRB" generalMrbAdd (x.retag [])
  demands x := ((reconfMrbsAfter (x.message.all generalMrbAdd) (reconfItem x)).any fun n => (reconfMrbsDone x).contains n) = false
  respected := reconfAt [("radioBearerConfig", present), (generalMrbAdd, "1"), (generalMrbAdd, "2"), ("pdcp-Config", "MRB 1"), ("pdcp-Config", "MRB 2")] (reconfOn (establishing "PDCP entity of the bearer") "MRB 2") (earlier := [reconfOn (establishing "PDCP entity of the bearer") "MRB 1"])
  broken := reconfAt [("radioBearerConfig", present), (generalMrbAdd, "1"), (generalMrbAdd, "2"), ("pdcp-Config", "MRB 1"), ("pdcp-Config", "MRB 2")] (reconfOn (establishing "PDCP entity of the bearer") "MRB 1") (earlier := [reconfOn (establishing "PDCP entity of the bearer") "MRB 2"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfMrbsInOrder.watch : Watch reconfMrbsInOrder where read := rrcDeeds (reconfPdcpCases.map (·.1))

/-! ## Keys and algorithms of a bearer -/

/-- Facts: the UE is connected to E-UTRA/5GC, or a handover takes it there; it is capable of NGEN-DC. Kinds for `reconfHas`: the DRB has cipheringDisabled; it has integrityProtection. -/
def reconfEutra5gc := fact "connected to E-UTRA with 5GC, or in a handover to it"
def reconfNgenCapable := fact "capable of NGEN-DC"
def reconfUnciphered := "bearer with cipheringDisabled"
def reconfProtected := "bearer with integrityProtection"
/-- Where the key and the algorithm of a bearer come from. -/
def reconfFrom36331 := "36.331"
def reconfFromMaster := "securityConfig and the master key"
def reconfFromSecondary := "securityConfig and the secondary key"
def reconfCiphers (source : String) : Act := carriesOut ("configuration of the PDCP entity of the bearer with ciphering by " ++ source)
def reconfProtects (source : String) : Act := carriesOut ("configuration of the PDCP entity of the bearer with integrity protection by " ++ source)
def reconfCiphersTarget := carriesOut "configuration of the PDCP entity, for the target cell group, of the bearer with ciphering by securityConfig and the master key"
def reconfProtectsTarget := carriesOut "configuration of the PDCP entity, for the target cell group, of the bearer with integrity protection by securityConfig and the master key"
def reconfSameSecurity := carriesOut "configuration of the PDCP entity, for the target cell group, of the bearer with the security of the source one"
def reconfSameState := carriesOut "configuration of the PDCP entity, for the target cell group, of the SRB with state variables continuation, as 38.323"
def reconfBy36331 : SiCase := fun x => x.is reconfEutra5gc && x.isNot reconfNgenCapable
def reconfKeyIs (source : String) : SiCase := fun x => if source == reconfFrom36331 then false else x.message.says (resumeEntryOf "keyToUse" (reconfItem x)) (if source == reconfFromMaster then "master" else "secondary")
def reconfKeySource (source : String) : SiCase := fun x => if reconfBy36331 x then source == reconfFrom36331 else reconfKeyIs source x
def reconfCiphered : SiCase := fun x => reconfIs "SRB" x || (reconfIs "DRB" x && !(x.message.says "cipheringDisabled" (reconfItem x) || reconfOwns x reconfUnciphered))
def reconfIntegral : SiCase := fun x => reconfIs "SRB" x || (reconfIs "DRB" x && (x.message.says "integrityProtection" (reconfItem x) || reconfOwns x reconfProtected))
/-- The bearer gets a key: a new one, for an SRB once AS security is activated, or one whose PDCP entity is re-established. -/
def reconfKeyed : SiCase := fun x => (reconfBearerNew x && (x.is asSecurityOn || !reconfIs "SRB" x)) || reconfBearerAgain x
def reconfTargetKeyed : SiCase := fun x => (reconfDaps x && reconfOwns x "SRB") || (reconfBearerOld x && reconfIs "DRB" x && reconfBearerDaps x)
def reconfKeyCases : List (Act × SiCase) :=
  [reconfFrom36331, reconfFromMaster, reconfFromSecondary].flatMap (fun s => [(reconfCiphers s, fun x => reconfKeyed x && reconfCiphered x && reconfKeySource s x),
    (reconfProtects s, fun x => reconfKeyed x && reconfIntegral x && if reconfIs "SRB" x then reconfKeySource s x else if reconfBearerNew x then reconfKeyIs s x else x.isNot reconfEutra5gc && reconfKeyIs s x)]) ++
  [(reconfCiphersTarget, fun x => reconfTargetKeyed x && x.message.has "masterKeyUpdate" && reconfCiphered x), (reconfProtectsTarget, fun x => reconfTargetKeyed x && x.message.has "masterKeyUpdate" && reconfIntegral x),
   (reconfSameSecurity, fun x => reconfTargetKeyed x && !x.message.has "masterKeyUpdate"), (reconfSameState, fun x => reconfTargetKeyed x && !x.message.has "masterKeyUpdate" && reconfIs "SRB" x)]
/-- The UE configures the PDCP entity of a bearer with algorithms and keys in these cases, and in no other: when it establishes the bearer, an SRB only once AS security is activated, and when reestablishPDCP is set for a bearer that it has. An SRB gets ciphering and integrity protection; a DRB gets ciphering unless it has cipheringDisabled, and integrity protection if it has integrityProtection.
    They come from 36.331 for a UE connected to E-UTRA with 5GC, or handed over to it, that is not capable of NGEN-DC; otherwise from securityConfig, with the key that derives from the master key or from the secondary key, as keyToUse says. The integrity protection of a DRB always follows keyToUse, and with reestablishPDCP it is configured only when the UE is not connected, or handed over, to E-UTRA with 5GC.
    With a DAPS bearer configured, the entity for the target cell group of each SRB and of the DAPS bearer gets, with masterKeyUpdate, the algorithms of securityConfig and the keys of the master key, for the ciphering and integrity protection that the bearer has; without it, the security of the source entity, and for an SRB also the continuation of its state variables. -/
abbrev reconfSetsKeys : Rule (RrcDeed (reconfKeyCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.6.3"⟩, ⟨"38.331", "5.3.5.6.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfBearerHeeds x ∧ (reconfDaps x && !x.done && reconfBearerAgain (x.retag [])) = false ∧ (reconfBy36331 (x.retag []) = true ∨ x.message.has (resumeEntryOf "keyToUse" (reconfItem x)) ∨ reconfKeyed (x.retag []) = false) ∧ siInCases x reconfKeyCases
  demands x := x.done = siDue x reconfKeyCases
  respected := reconfAt [("radioBearerConfig", present), (generalDrbAdd, "3"), ("keyToUse of DRB 3", "secondary")] (reconfOn (reconfCiphers reconfFromSecondary) "DRB 3")
  broken := reconfAt [("radioBearerConfig", present), (generalDrbAdd, "3"), ("keyToUse of DRB 3", "secondary"), ("cipheringDisabled", "DRB 3")] (reconfOn (reconfCiphers reconfFromSecondary) "DRB 3")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSetsKeys.watch : Watch reconfSetsKeys where read := rrcDeeds (reconfKeyCases.map (·.1))

/-- When the message re-establishes the PDCP entity of an SRB, the UE configures the new ciphering and integrity protection before it submits RRCReconfigurationComplete: they already protect this message. -/
abbrev reconfKeysBeforeAnswer : Rule (RrcDeed [reconfCiphers reconfFrom36331, reconfCiphers reconfFromMaster, reconfCiphers reconfFromSecondary, reconfProtects reconfFrom36331, reconfProtects reconfFromMaster, reconfProtects reconfFromSecondary]) where
  sources := [⟨"38.331", "5.3.5.6.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfBearerHeeds x ∧ reconfIs "SRB" (x.retag []) ∧ reconfBearerAgain (x.retag []) ∧ x.done = true
  demands x := reconfAnswered x = false
  respected := reconfAt [("radioBearerConfig", present), (generalSrbAdd, "1"), ("reestablishPDCP", "SRB 1")] (reconfOn (reconfCiphers reconfFromMaster) "SRB 1") [reconfHas "SRB" "SRB 1"]
  broken := reconfAt [("radioBearerConfig", present), (generalSrbAdd, "1"), ("reestablishPDCP", "SRB 1")] (reconfOn (reconfCiphers reconfFromMaster) "SRB 1") [reconfHas "SRB" "SRB 1"] (earlier := [submitsNamed rrcReconfigurationComplete])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfKeysBeforeAnswer.watch : Watch reconfKeysBeforeAnswer where read := rrcDeeds [reconfCiphers reconfFrom36331, reconfCiphers reconfFromMaster, reconfCiphers reconfFromSecondary, reconfProtects reconfFrom36331, reconfProtects reconfFromMaster, reconfProtects reconfFromSecondary]

/-! ## Sessions, QoS flows and EPS bearers -/

/-- Kinds for `reconfHas`: an SDAP entity of this PDU session, or of this MBS session; a QoS flow configured for some DRB; an eps-BearerIdentity that a DRB of NR or E-UTRA has before the message. -/
def reconfSdapOf := "SDAP entity of the session"
def reconfQfi := "QoS flow of a DRB"
def reconfEps := "eps-BearerIdentity of a DRB"
/-- The bearers that the message adds or modifies, as they are named. -/
def reconfBearersIn (m : RrcMessage) : List String := (m.all generalDrbAdd).map ("DRB " ++ ·) ++ (m.all generalMrbAdd).map ("MRB " ++ ·)
/-- The same situation, for this bearer. -/
def reconfFor (x : RrcDeed []) (b : String) : RrcDeed [] := { x with deed := reconfOn x.deed b }
/-- A new DRB with sdap-Config, or a new multicast MRB, belongs to the session that the deed is about. -/
def reconfSessionComes : SiCase := fun x => (reconfBearersIn x.message).any fun b => reconfBearerNew (reconfFor x b) && ((x.message.says "sdap-Config" b && x.message.says (resumeEntryOf "pdu-Session" b) (reconfItem x)) || x.message.says (resumeEntryOf "mbs-SessionId" b) (reconfItem x))
/-- A DRB that is added or modified now, and not as a DAPS bearer, takes the QoS flow that the deed is about. -/
def reconfFlowMoves : SiCase := fun x => reconfOwns x reconfQfi && (reconfBearersIn x.message).any fun b => x.message.says "sdap-Config" b && !reconfBearerDaps (reconfFor x b) && (x.message.all (resumeEntryOf "mappedQoS-FlowsToAdd" b)).contains (reconfItem x)
def reconfEpsOf (x : RrcDeed []) : Option String := x.message.get (resumeEntryOf "eps-BearerIdentity" (reconfItem x))
def reconfSetsSdap := carriesOut "configuration of the SDAP entity by sdap-Config, for the DRB associated with it"
def reconfMovesFlow := releasing "QoS flow, from its old DRB"
def reconfSessionCases : List (Act × SiCase) :=
  [(establishing "SDAP entity of the session", fun x => reconfSessionComes x && (reconfFull x || !reconfOwns x reconfSdapOf)), (informsUpper "establishment of the user plane resources of the session", fun x => reconfSessionComes x && !reconfOwns x reconfSdapOf),
   (reconfSetsSdap, fun x => reconfIs "DRB" x && reconfBearerAdds x && !(reconfBearerOld x && reconfBearerDaps x) && reconfListed "sdap-Config" x), (reconfMovesFlow, reconfFlowMoves),
   (carriesOut "association of the multicast MRB with its mbs-SessionId", fun x => reconfIs "MRB" x && reconfBearerNew x), (carriesOut "association of the DRB with its eps-BearerIdentity", fun x => reconfBearerNew x && (reconfEpsOf x).any fun e => x.is (reconfHas reconfEps e)),
   (informsUpper "establishment of the DRB and of its eps-BearerIdentity", fun x => reconfBearerNew x && (reconfEpsOf x).any fun e => x.isNot (reconfHas reconfEps e)),
   (considering "the radio bearer" "associated with the N3C indirect path", fun x => reconfIs "DRB" x && reconfBearerAdds x && !(reconfBearerOld x && reconfBearerDaps x) && reconfListed "n3c-BearerAssociated" x)]
/-- Each only in its case: when a new DRB with sdap-Config, or a new multicast MRB, belongs to a session without SDAP entity, the UE establishes one, and, if there was none before the message, tells upper layers that the user plane resources of the session are established. For a DRB with sdap-Config it configures the SDAP entity by it, with the DRB associated, and releases from its old DRB each QoS flow of mappedQoS-FlowsToAdd that was configured before.
    It associates a new multicast MRB with its mbs-SessionId, and a new DRB with its eps-BearerIdentity if a DRB of NR or E-UTRA had this identity before the message; if none had it, it tells upper layers of the establishment of the DRB and of this identity instead. It takes a DRB with n3c-BearerAssociated as associated with the N3C indirect path. For a DAPS bearer that it has, the steps on SDAP and QoS flows are not done on the message. -/
abbrev reconfSetsSessions : Rule (RrcDeed (reconfSessionCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.6.5"⟩, ⟨"38.331", "5.3.5.6.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfBearerHeeds x ∧ siInCases x reconfSessionCases
  demands x := x.done = siDue x reconfSessionCases
  respected := reconfAt [("radioBearerConfig", present), (generalDrbAdd, "3"), ("sdap-Config", "DRB 3"), ("pdu-Session of DRB 3", "PDU 1")] (reconfOn (establishing "SDAP entity of the session") "PDU 1")
  broken := reconfAt [("radioBearerConfig", present), (generalDrbAdd, "3"), ("daps-Config", "DRB 3"), ("sdap-Config", "DRB 3")] (reconfOn reconfSetsSdap "DRB 3") [reconfHas "DRB" "DRB 3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSetsSessions.watch : Watch reconfSetsSessions where read := rrcDeeds (reconfSessionCases.map (·.1))

/-- For a DAPS bearer with sdap-Config, the UE reconfigures the SDAP entity by it, and releases from their old DRB the QoS flows of mappedQoS-FlowsToAdd that were configured before, when the Random Access to the target cell group succeeds. -/
abbrev reconfDapsSdapLater : Rule (RrcDeed [reconfSetsSdap, reconfMovesFlow]) where
  sources := [⟨"38.331", "5.3.5.6.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (reconfAccessDone "MCG")
  demands x := x.done = (if FiveG.NrIdle.kind x.deed == reconfSetsSdap then x.pending.says "sdap-Config" (reconfItem x) && x.pending.says "daps-Config" (reconfItem x)
    else reconfOwns x reconfQfi && (x.pending.all "daps-Config").any fun b => x.pending.says "sdap-Config" b && (x.pending.all (resumeEntryOf "mappedQoS-FlowsToAdd" b)).contains (reconfItem x))
  respected := reconfDoneAt (reconfAccessDone "MCG") [("daps-Config", "DRB 3"), ("sdap-Config", "DRB 3")] (reconfOn reconfSetsSdap "DRB 3")
  broken := reconfDoneAt (reconfAccessDone "MCG") [("daps-Config", "DRB 3"), ("sdap-Config", "DRB 3")] (reconfOn reconfSetsSdap "DRB 3") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfDapsSdapLater.watch : Watch reconfDapsSdapLater where read := rrcDeeds [reconfSetsSdap, reconfMovesFlow]

/-! ## The subjects -/

/-- A UE gets SRB2 and a DRB of a new PDU session, loses another DRB, re-establishes SRB1, and gets two multicast MRBs. -/
def reconfBearersScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("radioBearerConfig", present), (generalSrbAdd, "1"), ("reestablishPDCP", "SRB 1"), ("keyToUse of SRB 1", "master"), (generalSrbAdd, "2"), ("keyToUse of SRB 2", "master"), (generalDrbRelease, "2"), (generalDrbAdd, "3"), ("pdcp-Config", "DRB 3"), ("keyToUse of DRB 3", "secondary"), ("sdap-Config", "DRB 3"), ("pdu-Session of DRB 3", "PDU 1")]))
      [asSecurityOn, reconfHas "SRB" "SRB 1", reconfHas "DRB" "DRB 2", reconfHas reconfDrbOfSdap "DRB 2"] [reconfBearerParts, reconfBearerGoCases, reconfPdcpCases, reconfKeyCases, reconfSessionCases] ["SRB 1", "SRB 2", "DRB 2", "DRB 3", "PDU 1"],
   reconfTurn (receivesRrc (reconfMsg [("radioBearerConfig", present), (generalMrbAdd, "1"), (generalMrbAdd, "2"), ("pdcp-Config", "MRB 1"), ("pdcp-Config", "MRB 2"), ("mbs-SessionId of MRB 1", "MBS 1")])) [asSecurityOn] [] ++
     ["MRB 1", "MRB 2"].map (fun b => (.deed, reconfOn (establishing "PDCP entity of the bearer") b))]
def reconfBearersSubject : Subject where
  title := "Radio bearers of a reconfiguration"
  members := [⟨reconfAppliesBearers.watch⟩, ⟨reconfReleasesBearers.watch⟩, ⟨reconfSetsPdcp.watch⟩, ⟨reconfMrbsInOrder.watch⟩, ⟨reconfSetsKeys.watch⟩, ⟨reconfKeysBeforeAnswer.watch⟩, ⟨reconfSetsSessions.watch⟩]
  scenario := reconfBearersScenario
  together := Or.inr (by decide +kernel)

/-- A DAPS handover, whose bearer gets its SDAP configuration once the access to the target succeeds. -/
def reconfDapsScenario : List Event :=
  let f := [("masterCellGroup", present), (generalWithSync, present), ("radioBearerConfig", present), (generalDrbAdd, "3"), ("daps-Config", "DRB 3"), ("sdap-Config", "DRB 3"), ("mappedQoS-FlowsToAdd of DRB 3", "QFI 5")]
  siCourse [reconfTurn (receivesRrc (reconfMsg f)) [asSecurityOn, reconfHas "SRB" "SRB 1", reconfHas "DRB" "DRB 3", reconfHas reconfQfi "QFI 5"] [reconfPdcpCases, reconfKeyCases, reconfSessionCases] ["SRB 1", "DRB 3", "QFI 5"] ++
    uponCause (reconfAccessDone "MCG") [reconfOn reconfSetsSdap "DRB 3", reconfOn reconfMovesFlow "QFI 5"]]
def reconfDapsSubject : Subject where
  title := "Radio bearers of a DAPS handover"
  members := [⟨reconfSetsPdcp.watch⟩, ⟨reconfSetsKeys.watch⟩, ⟨reconfSetsSessions.watch⟩, ⟨reconfDapsSdapLater.watch⟩]
  scenario := reconfDapsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
