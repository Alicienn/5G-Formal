import FiveG.NrRlc.Pdu

/-! What can happen to an NR PDCP entity (38.323), and how to write it down. Every rule about NR PDCP reads its situations from this vocabulary and from nothing else.

## Writing a course of events

A course of events is a `List Event`. Each event concerns **one entity**, given by the name of the node: any name that stands for one entity only, such as `"UE DRB1"` or `"gNB DRB1"`.
A PDCP entity has a transmitting and a receiving side; one name stands for both. Judge only the entities that you mean to judge: an entity without `configured` is never judged, so the peer of a tester needs none.

    say 1 0 "UE DRB1" (.configured { bearer := .drb }),
    say 2 10 "UE DRB1" (.sduFromAbove 7 [1, 2, 3] {}),
    say 3 20 "UE DRB1" (.submits 0 (dataPdu { bearer := .drb } 12 0 [1, 2, 3])),
    say 4 30 "UE DRB1" (.receives 0 (dataPdu { bearer := .drb } 12 0 [9])),
    say 5 30 "UE DRB1" (.delivers [9]),
    say 6 900 "UE DRB1" .settled

`say number time node act` is the event. Numbers increase. `PdcpAct` lists all that can be said, with its meaning.
`story first node [act, act, ...]` writes several of them in a row for one entity, with numbers from `first`.

A PDU seen on its way is the event `passes number time from to pdu`: `from` submits it through its link 0 and `to` receives it from its link 0. Never write the same PDU both ways.

**The octets of a PDU are those it has before ciphering, or after deciphering**: header, Data field and MAC-I, all readable. How it was ciphered and protected is said apart, with `protects`. For a packet of a capture, they are `plain` if it is there.
`dataPdu`, `statusReport`, `gapReport` and `feedbackPdu` write well-formed PDUs.

## Order

An entity is described by causes (`PdcpAct.isCause`): an SDU arrives, a PDU arrives, a timer expires, upper layers ask something...
**What the entity does because of a cause is written after it, and before the next cause of the same entity.** This is so in particular for what it delivers to upper layers because of a PDU received or a timer.
Only PDUs may come later: an entity may submit an SDU, a report or a feedback after any cause. What is written after `submits`, before the next `submits` or the next cause, is about this PDU.
When one PDU is submitted through several links (duplication), write the copies one after the other.

* Start with `configured`. The entity then exists, with its variables at their initial values; one that only the first PDU received establishes (sidelink groupcast, broadcast, SRB0, SRB1 and SRB4) exists from that PDU on, for what it receives.
* Write each expiry of a timer. Nothing is deduced from the time of the events.
* **Say `settled` when the entity has had all the time that it needs**: whatever it had to submit because of what came before, and did not, it will not. Without it, a PDU that never comes is never missed. Put it where a test checks that something was sent, and at the end.

## What is not written

* **The PDUs submitted and the SDUs delivered are complete**: if one is not written, it did not happen.
  When nobody can see what passes between the entity and the upper layers, say `upperLayersUnseen` after `configured`: nothing is then concluded from the silence of `delivers`.
  If the SDUs to send are not seen either, write no `sduFromAbove` at all; if you write one, write them all. An SDU that is sent back in a loop is given by upper layers: write it just before the PDU that carries it.
* **All the rest is optional**: variables, timers, buffers, indications to lower or upper layers, security, compression, volumes. What is not written is unknown: no rule is judged on it, and the rest of the course is read as if the entity had done what 38.323 prescribes.
  What is written is taken as it is, right or wrong. To say that something was *not* done, use the act with `false`.
* With header compression or UDC, the course cannot be read from the octets alone: say `carries` for a PDU submitted and `decompressesTo` for one received. Without them the SDU is found by its SN, and what is delivered is not compared octet by octet. EHC packets are read here, and need neither.
-/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets LogicalChannel VolumePurpose octets numbers numbersOf four truth placeIn)

/-! ## The configuration -/

/-- The kind of a radio bearer. For `slDrb` and `mrb`, `PdcpConfig.scope` says the rest.
From: 38.323 4.2.1, 38.323 6.2.2
Also: SRB, DRB, MRB, SLRB -/
inductive BearerKind where
  | srb
  | drb
  | mrb
  | slSrb0
  | slSrb1
  | slSrb2
  | slSrb3
  | slSrb4
  | slDrb
deriving DecidableEq

/-- To how many receivers a sidelink DRB or an MRB goes. Multicast is `groupcast`.
From: 38.323 3.1, 38.323 6.2.2.4 -/
inductive BearerScope where
  | unicast
  | groupcast
  | broadcast
deriving DecidableEq

/-- What stands below a PDCP entity: a UM RLC entity that sends, one that receives (from DTCH, STCH or SCCH, or from MTCH), an AM RLC entity, the SRAP entity, the non-3GPP connection.
From: 38.323 4.2.1 -/
inductive LinkKind where
  | umTransmitting
  | umReceiving
  | umReceivingMtch
  | am
  | srap
  | n3c
deriving DecidableEq

/-- One of the entities below. The place of a link in the configuration, from 0, is its number. `target`: only for a DAPS bearer, it is associated with the target cell, not with the source cell.
From: 38.323 4.2.1
Also: associated RLC entity -/
structure LowerLink where
  kind : LinkKind
  target : Bool := false
deriving DecidableEq

/-- The relay and multi-path cases that 38.323 treats apart: L2 U2N relay, L2 U2U relay, multi-path with SL indirect path, multi-path with N3C indirect path.
From: 38.323 4.2.1 -/
inductive RelayCase where
  | none
  | u2n
  | u2u
  | multiPathSl
  | multiPathN3c
deriving DecidableEq

/-- An algorithm and its key. Any numbering will do, as long as two different ones have two numbers.
From: 38.323 5.8, 38.323 5.9 -/
structure KeyedAlgorithm where
  algorithm : Nat
  key : Nat
deriving DecidableEq

/-- What upper layers configure for the security of a bearer in a cell. `none`: not configured.
From: 38.323 5.8, 38.323 5.9 -/
structure SecuritySet where
  ciphering : Option KeyedAlgorithm := none
  integrity : Option KeyedAlgorithm := none
deriving DecidableEq

/-- The parameters of a ROHC channel, which has one direction. `profiles`: their identifiers, such as 0x0101.
From: 38.323 5.7.3
Also: MAX_CID, PROFILES -/
structure RohcChannel where
  maxCid : Nat := 15
  profiles : List Nat := [0x0001]
deriving DecidableEq

/-- Uplink data compression. `sipSdp`: the dictionary is the standard one for SIP and SDP. `dictionary`: its octets, if there is one.
From: 38.323 5.14.2, 38.323 5.14.6 -/
structure UdcSetup where
  bufferSize : Nat
  sipSdp : Bool := false
  dictionary : Option Octets := none
deriving DecidableEq

/-- The state variables of a PDCP entity as it keeps them for another one: for an SRB configured with state variables continuation, those of the corresponding source or target SRB.
From: 38.323 7.1 -/
structure KeptVariables where
  txNext : Nat
  rxNext : Nat
  rxDeliv : Nat
  rxReord : Nat
deriving DecidableEq

/-- How an entity is configured. A field that does not concern it is ignored.
* `am`: the bearer is an AM DRB or AM MRB, not a UM one. `atUe`: the entity is in a UE; otherwise it is in the network. `identity`: the RB identity, or the LCID in the sidelink. `pc5Index`: slrb-PC5-ConfigIndex, for L2 U2U relay.
* `sendBits`, `receiveBits`: length of the PDCP SN in what it sends and in what it receives.
* `links`: what stands below. `primary`: the number of the primary RLC entity or, in multi-path, of the link of the MP primary path. `splitSecondary`: the split secondary RLC entity. `splitThreshold`: ul-DataSplitThreshold in octets, `none` for infinity or when absent.
  `split`: it is a split bearer, or an MP split bearer. `duplication`: pdcp-Duplication is configured; `duplicationState`: for a DRB, the links other than the primary for which RRC says that it is active, with pdcp-Duplication for two RLC entities, with duplicationState for more; `[]`: for none. It holds from the moment when this configuration is given; in a `reconfigured` or a `reestablishmentAsked` where these fields are as before, RRC is taken not to have sent them, and the state stays: say `duplicates` if it is otherwise.
* `security`: for DAPS, the one of the source cell. `sentSecurityCommand`: in a PC5 unicast link, this UE sent the Direct Security Mode Command. `unprotected`: a SLRB that needs neither integrity nor ciphering protection.
* `sdapSend`, `sdapReceive`: SDUs begin with an SDAP header, of one octet.
* `discardTimer`, `lowImportanceTimer`: discardTimer and discardTimerForLowImportance are configured with a finite value. `pduSetDiscard`: pdu-SetDiscard. `outOfOrder`: outOfOrderDelivery. `statusReport`: statusReportRequired. `gapReport`: sn-GapReport.
* `criticalBelow`: remainingTimeThreshold. `reportingThresholds`: the DSR-ReportingThresholds, in ascending order. `reportsNonCritical`: dsr-ReportNonDelayCriticalData. `retransmitBelow`, `pollBelow`: remainingTimeThresholdRLC-ReTx and remainingTimeThresholdRLC-Polling. All in one unit of time of your choice.
* `rohcSend`, `rohcReceive`: ROHC for what it sends and what it receives. `uplinkOnlyRohc`: uplinkOnlyROHC is what is configured. `ehcSend`, `ehcReceive`, `ehcCidBits` (7 or 15), `ehcMaxCid` (MAX_CID_EHC_UL): EHC. `udc`: UDC.
* `continueRohc`, `continueEhcSend`, `continueEhcReceive`, `continueUdc`: at a re-establishment, drb-ContinueROHC, drb-ContinueEHC-UL and -DL seen from the UE, drb-ContinueUDC.
* `daps`: it is a DAPS bearer, with `targetSecurity`, `targetRohcSend` and `targetRohcReceive` for the target cell. `dapsSourceRelease`: daps-SourceRelease is configured.
* `continuation`: an SRB with state variables continuation, and the values stored. `initialDeliv`: initialRX-DELIV. `countSynchronized`: `false` for a multicast MRB whose PDCP COUNT is not synchronized.
From: 38.323 4.2.1, 38.323 4.2.2, 38.331 PDCP-Config
Also: PDCP configuration -/
structure PdcpConfig where
  bearer : BearerKind
  am : Bool := true
  scope : BearerScope := .unicast
  atUe : Bool := true
  channel : LogicalChannel := .dtch
  identity : Nat := 1
  pc5Index : Nat := 0
  relay : RelayCase := .none
  sendBits : Nat := 12
  receiveBits : Nat := 12
  links : List LowerLink := [{ kind := .am }]
  primary : Nat := 0
  splitSecondary : Option Nat := none
  splitThreshold : Option Nat := none
  split : Bool := false
  duplication : Bool := false
  duplicationState : List Nat := []
  security : SecuritySet := {}
  sentSecurityCommand : Bool := false
  unprotected : Bool := false
  sdapSend : Bool := false
  sdapReceive : Bool := false
  discardTimer : Bool := false
  lowImportanceTimer : Bool := false
  pduSetDiscard : Bool := false
  outOfOrder : Bool := false
  statusReport : Bool := false
  gapReport : Bool := false
  criticalBelow : Option Nat := none
  reportingThresholds : List Nat := []
  reportsNonCritical : Bool := false
  retransmitBelow : Option Nat := none
  pollBelow : Option Nat := none
  rohcSend : Option RohcChannel := none
  rohcReceive : Option RohcChannel := none
  uplinkOnlyRohc : Bool := false
  ehcSend : Bool := false
  ehcReceive : Bool := false
  ehcCidBits : Nat := 7
  ehcMaxCid : Option Nat := none
  udc : Option UdcSetup := none
  continueRohc : Bool := false
  continueEhcSend : Bool := false
  continueEhcReceive : Bool := false
  continueUdc : Bool := false
  daps : Bool := false
  dapsSourceRelease : Bool := false
  targetSecurity : SecuritySet := {}
  targetRohcSend : Option RohcChannel := none
  targetRohcReceive : Option RohcChannel := none
  continuation : Option KeptVariables := none
  initialDeliv : Option Nat := none
  countSynchronized : Bool := true
deriving DecidableEq

/-! ## What acts are about -/

/-- What a PDCP SDU is, which the SDU Type field says in the sidelink.
From: 38.323 6.3.12
Also: SDU Type -/
inductive SduType where
  | ip
  | nonIp
  | ethernet
  | unstructured
  | arp
deriving DecidableEq

/-- What is known of an SDU given by upper layers. `pduSet`: the PDU Set to which it belongs, by a number of your choice. `lowImportance`: this is a low importance PDU Set. `sdapControl`: the SDU is an SDAP Control PDU.
`carriesIp`: `false` for a non-IP Ethernet packet. `securityCommand`: it carries a Direct Security Mode Command message.
From: 38.323 5.2.1, 38.323 5.7.4, 38.323 5.8, 38.323 5.12.7 -/
structure SduFacts where
  type : SduType := .ip
  pduSet : Option Nat := none
  lowImportance : Bool := false
  sdapControl : Bool := false
  carriesIp : Bool := true
  securityCommand : Bool := false
deriving DecidableEq

/-- The state variables of 38.323: TX_NEXT, RX_NEXT, RX_DELIV, RX_REORD. All are COUNT values.
From: 38.323 7.1
Also: TX_NEXT, RX_NEXT, RX_DELIV, RX_REORD -/
inductive CountVariable where
  | txNext
  | rxNext
  | rxDeliv
  | rxReord
deriving DecidableEq

/-- The timers of 38.323: discardTimer, discardTimerForLowImportance, t-Reordering. Of the first two there is one for each SDU.
From: 38.323 7.3
Also: discardTimer, discardTimerForLowImportance, t-Reordering -/
inductive PdcpTimer where
  | discard
  | discardLowImportance
  | reordering
deriving DecidableEq

/-- What a PDCP entity does to a PDU: ROHC, EHC, UDC, integrity protection, ciphering; for a PDU received, the reverse of each.
From: 38.323 4.4 -/
inductive PdcpStep where
  | rohc
  | ehc
  | udc
  | integrity
  | ciphering
deriving DecidableEq

/-- The protocols of an entity that have a state: ROHC and EHC in each direction, and the UDC compression buffer.
From: 38.323 5.1.2 -/
inductive CompressionPart where
  | rohcSend
  | rohcReceive
  | ehcSend
  | ehcReceive
  | udcBuffer
deriving DecidableEq

/-- The control information of a PDCP Control PDU: a PDCP status report, an interspersed ROHC feedback, an EHC feedback, a UDC feedback, a PDCP SN gap report.
From: 38.323 6.3.8
Also: PDU type -/
inductive ControlKind where
  | status
  | rohcFeedback
  | ehcFeedback
  | udcFeedback
  | gapReport
deriving DecidableEq

/-- The keys that 38.323 names: KRRCenc, KUPenc, KRRCint, KUPint, NRPEK, NRPIK.
From: 38.323 5.8, 38.323 5.9
Also: KRRCenc, KUPenc, KRRCint, KUPint, NRPEK, NRPIK -/
inductive KeyName where
  | rrcEnc
  | upEnc
  | rrcInt
  | upInt
  | nrpek
  | nrpik
deriving DecidableEq

/-- What goes into a ciphering or integrity algorithm for one PDU. `first`, `stop`: the octets of the PDU that make the data unit, from `first` up to but not including `stop`, 0 being the first octet of the PDCP header.
From: 38.323 5.8, 38.323 5.9
Also: BEARER, KEY -/
structure SecurityUse where
  algorithm : KeyedAlgorithm
  name : KeyName
  count : Nat
  bearer : Nat
  direction : Nat
  first : Nat
  stop : Nat
deriving DecidableEq

/-- The states of a ROHC compressor (IR, FO, SO) and of a decompressor (NC, SC, FC) that 38.323 can speak of, and `other`.
From: 38.323 5.1.2, 38.323 5.7.4 -/
inductive RohcState where
  | ir
  | nc
  | other
deriving DecidableEq

/-- What a PDCP entity can indicate to lower layers.
* `discard id`: discard the PDU of this SDU. `discardDuplicates`: discard all duplicated PDCP Data PDUs.
* `delayCritical id`, `delayReporting id i`: the delay-critical indication, or the DSR data indication associated with the i:th DSR-ReportingThreshold, i from 1, for the PDU of this SDU.
* `retransmissionTime id`, `pollingTime id`: the condition for remaining-time-based RLC retransmission, or polling, is met for this PDU.
From: 38.323 5.3, 38.323 5.11.2, 38.323 5.15, 38.323 5.17 -/
inductive LowerIndication where
  | discard (id : Nat)
  | discardDuplicates
  | delayCritical (id : Nat)
  | delayReporting (id i : Nat)
  | retransmissionTime (id : Nat)
  | pollingTime (id : Nat)
deriving DecidableEq

/-- How much of a data volume is indicated to a MAC entity: all of it, all but the PDCP Control PDUs, all but the Control PDUs for interspersed ROHC feedback of the source cell, only these, or 0.
From: 38.323 5.6, 38.323 5.15 -/
inductive VolumeShare where
  | entire
  | exceptControl
  | exceptSourceFeedback
  | onlySourceFeedback
  | zero
deriving DecidableEq

/-- What a compressor does with a new flow when all its contexts are taken: it takes the CID of an existing flow, sends the flow uncompressed, or does something else.
From: 38.323 5.7.4, 38.323 A.1 -/
inductive NewFlowChoice where
  | reusesCid
  | uncompressed
  | other
deriving DecidableEq

/-- All that can be said about an entity. An `id` is a number of your choice, different for each SDU that upper layers give to the entity. A `link` is a place in `PdcpConfig.links`, from 0.

Causes, from outside or from a timer:
* `configured`: RRC gives it this configuration, for the first time. `reconfigured`: another configuration, without re-establishment, such as to configure or release DAPS. `upperLayersUnseen`: see "What is not written".
* `establishmentAsked`, `suspendAsked`, `releaseAsked`: upper layers ask for it. `reestablishmentAsked c`: they ask for a re-establishment, with the configuration, algorithms and keys that hold from then on.
* `recoveryAsked links`: they request a PDCP data recovery; these AM RLC entities were re-established or released. `switchAsked`: they request uplink data switching.
* `sduFromAbove id sdu facts`: upper layers give a PDCP SDU. `discardAsked`: for an SRB, they request a PDCP SDU discard.
* `discardExpires id`: the discardTimer or discardTimerForLowImportance of this SDU expires. `remaining id t`: the remaining time till this expiry is now `t`. `reorderingExpires`: t-Reordering expires. `reorderingChanged`: upper layers reconfigure its value.
* `confirmed link id`: this RLC entity confirms the successful delivery of the PDCP Data PDU of this SDU.
* `receives link pdu`: a PDU comes from lower layers. PDUs that come because the lower layers are re-established are written before `reestablishmentAsked`.
* `lowImportanceDiscard b`: PSI based SDU discard is activated or deactivated.
* `duplicationForBearer b`, `duplicationForLinks b links`: the activation, or deactivation, of PDCP duplication is indicated for the DRB, or for these associated RLC entities.
* `feedbackMade kind target feedback`: the ROHC, EHC or UDC protocol generates this feedback. `target`: for a DAPS bearer, it comes from the protocol of the target cell.
* `securityIs ciphering integrity`: upper layers activate, suspend or resume the security functions; each is now active or not. Until it is said, a function is active if it is configured.
* `settled`: see "Order".

What it gives out:
* `submits link pdu`: to a lower layer. `delivers sdu`: a PDCP SDU, to upper layers, after decompression.

About the PDU just submitted or received, and only when needed:
* `carries id`: the PDU submitted is for this SDU. `determines count`: the COUNT that the entity finds for the PDU received.
* `verified b`: the integrity verification of the PDU received succeeds, or fails. `computesXMac x`: the X-MAC calculated, four octets. `sessionUnknown`: its KNRP-sess ID is not a valid value. `carriesNoIp`: it includes a non-IP Ethernet packet.
* `stores`, `discards`: the entity stores its SDU in the reception buffer, or discards it. `decompressesTo sdu`: what header decompression gives. `decompressionFails`.
* `processes steps`: all that is done to the PDU, in this order. `protects step use`: what goes into the algorithm of `integrity` or `ciphering` for it; `none`: this function is not applied. `usesTargetRohc b`: ROHC is the one of the target cell, or of the source cell.
* `usesCid n`: the CID in the ROHC packet of the PDU. `feedbackFor part`: the ROHC feedback in the PDU refers to the channel of this compressor (`rohcSend`: what the entity sends) or of this decompressor (`rohcReceive`: what it receives).
* `computesMacI o`: the MAC-I calculated for the PDU submitted, four octets. `sessionIs n`: the KNRP-sess ID of the PC5 unicast link; it holds until another is said.
* `rohcHeader o`: the ROHC header in the packet submitted. `feedbackGenerated b`: the feedback in the Control PDU submitted was generated by its protocol, or not. `blockGives o`: what the UDC data block of the PDU gives once decompressed with the buffer as it is before this packet.
* `rateTooHigh b`: the UL data rate before UDC compression is higher than what the UE is capable of, or not.
* `pendingInAll n`: the total amount of data volume that is compared with ul-DataSplitThreshold when the PDU is submitted, or a volume indicated.
* `saysMessageType`: with the SDU just delivered, it tells upper layers whether it is a PC5-S message or a NR sidelink discovery message.

Inside:
* `associates id count`: the COUNT associated with this SDU. `initially v n`: the value given to a variable when the entity is established, re-established or suspended, or receives its first PDU. `has v n`: the value after what just happened. `maintains vs`, `maintainsTimers ts`: the variables and timers that it maintains.
* `starts`, `stops`, `runs b`: t-Reordering is started (or restarted), is stopped and reset, or runs or not after this. `timerOf id t`: the discard timer started for this SDU, `none` when none is. `restartsTimerOf id b`: the discard timer of this SDU, which was given before, is started again.
* `keepsSdu id b`: after this, it still has this SDU, or not. `keepsInAll n`: how many PDCP SDUs and PDUs it still has to send. `keepsPdus n`: how many PDCP PDUs it still has to send. `storesInAll n`: how many PDCP SDUs and PDUs received it still stores. `exists_ b`: it exists or not.
* `resets part b`: it resets this protocol; in the network, `udcBuffer` is the de-compression buffer. `decompressesStored part b`: when it is re-established, it first decompresses with `part` all the SDUs that it has stored. `rohcIn sending state uMode`: its compressor (or its decompressor) is now in this state, in U-mode or not. `rohcInOMode b`: when it is not in U-mode, it is in O-mode, or in R-mode with `false`. `bufferIs o`: the whole content of the UDC compression buffer; after `submits`, the one just before the packet is put into it.
* `contexts part n`: how many CIDs are in use for compressed flows. `newFlow part choice`: a new flow matches no context while all are established. `largeCids b`: LARGE_CIDS. `usesProfile n`: a ROHC profile that it uses. `segmentsRohc b`: ROHC segmentation is used.
* `indicatesFailure b`: it indicates an integrity verification failure to upper layers. `tells link i b`: it gives, or does not give, this indication to a lower layer. `givesFeedback kind feedback b`: it delivers this feedback to the protocol that it is for.
* `duplicates b links`: after this, PDCP duplication is activated for the RB or not, and these links are activated for it, the primary one left out.
* `triggers kind b`: a status report, or an SN gap report, is triggered or not. `considersDelivered ids`: the SDUs that it now considers as successfully delivered. `considersDiscarded counts`: the COUNTs that it now considers as discarded.
* `counts purpose fresh again control`: what it counts as PDCP data volume for this purpose. `fresh`: the SDUs without a PDU yet, or with a PDU not submitted yet. `again`: the SDUs, or their PDUs, to be retransmitted. `control`: how many PDCP Control PDUs.
* `tellsVolume purpose link share`: what it indicates of this volume to the MAC entity associated with this link.
* `serves bearers entities`: it carries the data of so many radio bearers, and each of them is associated with so many PDCP entities. `hasSets ciphering integrity compression`: how many functions and keys, and how many header compression protocols of one kind, it has. `hasInstances part n`: how many compressors or decompressors.

From: none, it gathers in one place what 38.323 says can happen to a PDCP entity
Also: NR PDCP event -/
inductive PdcpAct where
  | configured (config : PdcpConfig)
  | reconfigured (config : PdcpConfig)
  | upperLayersUnseen
  | establishmentAsked
  | reestablishmentAsked (config : PdcpConfig)
  | releaseAsked
  | suspendAsked
  | recoveryAsked (links : List Nat)
  | switchAsked
  | sduFromAbove (id : Nat) (sdu : Octets) (facts : SduFacts)
  | discardAsked
  | discardExpires (id : Nat)
  | remaining (id time : Nat)
  | confirmed (link id : Nat)
  | receives (link : Nat) (pdu : Octets)
  | reorderingExpires
  | reorderingChanged
  | lowImportanceDiscard (b : Bool)
  | duplicationForBearer (b : Bool)
  | duplicationForLinks (b : Bool) (links : List Nat)
  | feedbackMade (kind : ControlKind) (target : Bool) (feedback : Octets)
  | securityIs (ciphering integrity : Bool)
  | settled
  | submits (link : Nat) (pdu : Octets)
  | delivers (sdu : Octets)
  | carries (id : Nat)
  | determines (count : Nat)
  | verified (b : Bool)
  | computesXMac (x : Octets)
  | sessionUnknown
  | carriesNoIp
  | stores
  | discards
  | decompressesTo (sdu : Octets)
  | decompressionFails
  | processes (steps : List PdcpStep)
  | protects (step : PdcpStep) (use : Option SecurityUse)
  | usesTargetRohc (b : Bool)
  | pendingInAll (n : Nat)
  | saysMessageType
  | associates (id count : Nat)
  | initially (v : CountVariable) (n : Nat)
  | has (v : CountVariable) (n : Nat)
  | maintains (vs : List CountVariable)
  | maintainsTimers (ts : List PdcpTimer)
  | starts
  | stops
  | runs (b : Bool)
  | timerOf (id : Nat) (timer : Option PdcpTimer)
  | restartsTimerOf (id : Nat) (b : Bool)
  | keepsSdu (id : Nat) (b : Bool)
  | keepsInAll (n : Nat)
  | keepsPdus (n : Nat)
  | exists_ (b : Bool)
  | resets (part : CompressionPart) (b : Bool)
  | decompressesStored (part : CompressionPart) (b : Bool)
  | rohcIn (sending : Bool) (state : RohcState) (uMode : Bool)
  | bufferIs (content : Octets)
  | contexts (part : CompressionPart) (n : Nat)
  | newFlow (part : CompressionPart) (choice : NewFlowChoice)
  | largeCids (b : Bool)
  | usesProfile (n : Nat)
  | segmentsRohc (b : Bool)
  | indicatesFailure (b : Bool)
  | tells (link : Nat) (indication : LowerIndication) (b : Bool)
  | givesFeedback (kind : ControlKind) (feedback : Octets) (b : Bool)
  | duplicates (b : Bool) (links : List Nat)
  | triggers (kind : ControlKind) (b : Bool)
  | considersDelivered (ids : List Nat)
  | considersDiscarded (counts : List Nat)
  | counts (purpose : VolumePurpose) (fresh again : List Nat) (control : Nat)
  | tellsVolume (purpose : VolumePurpose) (link : Nat) (share : VolumeShare)
  | serves (bearers entities : Nat)
  | hasSets (ciphering integrity compression : Nat)
  | hasInstances (part : CompressionPart) (n : Nat)
  | usesCid (n : Nat)
  | feedbackFor (part : CompressionPart)
  | computesMacI (o : Octets)
  | sessionIs (n : Nat)
  | feedbackGenerated (b : Bool)
  | blockGives (o : Octets)
  | rateTooHigh (b : Bool)
  | rohcInOMode (b : Bool)
  | storesInAll (n : Nat)
  | rohcHeader (o : Octets)
deriving DecidableEq

/-- The acts that come from outside the entity, or from a timer. All the others are what the entity does, and belong to the last cause. -/
def PdcpAct.isCause : PdcpAct → Bool
  | .configured _ | .reconfigured _ | .upperLayersUnseen | .establishmentAsked | .reestablishmentAsked _ | .releaseAsked | .suspendAsked | .recoveryAsked _ | .switchAsked | .sduFromAbove ..
  | .discardAsked | .discardExpires _ | .remaining .. | .confirmed .. | .receives .. | .reorderingExpires | .reorderingChanged | .lowImportanceDiscard _ | .duplicationForBearer _
  | .duplicationForLinks .. | .feedbackMade .. | .securityIs .. | .settled => true
  | _ => false

/-! ## Acts as lines of a capture

In a capture, an act is a line with `inside` as protocol, the entity as source, the words of `PdcpAct.words` as destination, and `PdcpAct.data` as payload.
Each number takes four octets, the most significant first, a truth value too (0 or 1). An enumerated value is its place in its list above, from 0. What may be absent is 0, or 1 followed by the thing. A list begins with its length.
A string of octets comes last, as it is. A PDU on its way is a packet of protocol `nr-pdcp`. -/

def BearerKind.all : List BearerKind := [.srb, .drb, .mrb, .slSrb0, .slSrb1, .slSrb2, .slSrb3, .slSrb4, .slDrb]
def BearerScope.all : List BearerScope := [.unicast, .groupcast, .broadcast]
def LinkKind.all : List LinkKind := [.umTransmitting, .umReceiving, .umReceivingMtch, .am, .srap, .n3c]
def RelayCase.all : List RelayCase := [.none, .u2n, .u2u, .multiPathSl, .multiPathN3c]
def SduType.all : List SduType := [.ip, .nonIp, .ethernet, .unstructured, .arp]
def CountVariable.all : List CountVariable := [.txNext, .rxNext, .rxDeliv, .rxReord]
def PdcpTimer.all : List PdcpTimer := [.discard, .discardLowImportance, .reordering]
def PdcpStep.all : List PdcpStep := [.rohc, .ehc, .udc, .integrity, .ciphering]
def CompressionPart.all : List CompressionPart := [.rohcSend, .rohcReceive, .ehcSend, .ehcReceive, .udcBuffer]
def ControlKind.all : List ControlKind := [.status, .rohcFeedback, .ehcFeedback, .udcFeedback, .gapReport]
def KeyName.all : List KeyName := [.rrcEnc, .upEnc, .rrcInt, .upInt, .nrpek, .nrpik]
def RohcState.all : List RohcState := [.ir, .nc, .other]
def VolumeShare.all : List VolumeShare := [.entire, .exceptControl, .exceptSourceFeedback, .onlySourceFeedback, .zero]
def NewFlowChoice.all : List NewFlowChoice := [.reusesCid, .uncompressed, .other]

/-- What may be absent, as numbers. -/
def maybe {α : Type} (f : α → List Nat) : Option α → List Nat
  | none => [0]
  | some a => 1 :: f a
def counted (l : List Nat) : List Nat := l.length :: l

/-- Reads one number, and leaves the others. -/
def nextNat : StateT (List Nat) Option Nat := fun | [] => none | n :: r => some (n, r)
def nextTruth : StateT (List Nat) Option Bool := return (← nextNat) == 1
def nextOf {α : Type} (l : List α) : StateT (List Nat) Option α := do let n ← nextNat; match l[n]? with | some a => pure a | none => failure
def nextMaybe {α : Type} (r : StateT (List Nat) Option α) : StateT (List Nat) Option (Option α) := do if (← nextNat) == 1 then return some (← r) else return none
def nextMany {α : Type} (r : StateT (List Nat) Option α) : Nat → StateT (List Nat) Option (List α)
  | 0 => pure []
  | n + 1 => do let a ← r; return a :: (← nextMany r n)
def nextList {α : Type} (r : StateT (List Nat) Option α) : StateT (List Nat) Option (List α) := do nextMany r (← nextNat)

def SecuritySet.numbers (s : SecuritySet) : List Nat := let one (k : KeyedAlgorithm) := [k.algorithm, k.key]; maybe one s.ciphering ++ maybe one s.integrity
def nextSecurity : StateT (List Nat) Option SecuritySet := do
  let one : StateT (List Nat) Option KeyedAlgorithm := do return ⟨← nextNat, ← nextNat⟩
  return ⟨← nextMaybe one, ← nextMaybe one⟩
def RohcChannel.numbers (r : RohcChannel) : List Nat := r.maxCid :: counted r.profiles
def nextRohc : StateT (List Nat) Option (Option RohcChannel) := nextMaybe do return ⟨← nextNat, ← nextList nextNat⟩
def octetNumbers (o : Octets) : List Nat := counted (o.map (·.toNat))
def nextOctets : StateT (List Nat) Option Octets := do return (← nextList nextNat).map (·.toUInt8)

def PdcpConfig.data (c : PdcpConfig) : Octets :=
  let t := truth; let one (n : Nat) := [n]
  numbers ([placeIn BearerKind.all c.bearer, t c.am, placeIn BearerScope.all c.scope, t c.atUe, placeIn LogicalChannel.all c.channel, c.identity, c.pc5Index, placeIn RelayCase.all c.relay, c.sendBits, c.receiveBits]
    ++ c.links.length :: c.links.flatMap (fun l => [placeIn LinkKind.all l.kind, t l.target]) ++ c.primary :: maybe one c.splitSecondary ++ maybe one c.splitThreshold ++ [t c.split, t c.duplication] ++ counted c.duplicationState
    ++ c.security.numbers ++ [t c.sentSecurityCommand, t c.unprotected, t c.sdapSend, t c.sdapReceive, t c.discardTimer, t c.lowImportanceTimer, t c.pduSetDiscard, t c.outOfOrder, t c.statusReport, t c.gapReport]
    ++ maybe one c.criticalBelow ++ counted c.reportingThresholds ++ t c.reportsNonCritical :: maybe one c.retransmitBelow ++ maybe one c.pollBelow
    ++ maybe (·.numbers) c.rohcSend ++ maybe (·.numbers) c.rohcReceive ++ [t c.uplinkOnlyRohc, t c.ehcSend, t c.ehcReceive, c.ehcCidBits] ++ maybe one c.ehcMaxCid
    ++ maybe (fun u : UdcSetup => [u.bufferSize, t u.sipSdp] ++ maybe octetNumbers u.dictionary) c.udc ++ [t c.continueRohc, t c.continueEhcSend, t c.continueEhcReceive, t c.continueUdc, t c.daps, t c.dapsSourceRelease]
    ++ c.targetSecurity.numbers ++ maybe (·.numbers) c.targetRohcSend ++ maybe (·.numbers) c.targetRohcReceive ++ maybe (fun k : KeptVariables => [k.txNext, k.rxNext, k.rxDeliv, k.rxReord]) c.continuation
    ++ maybe one c.initialDeliv ++ [t c.countSynchronized])

def nextConfig : StateT (List Nat) Option PdcpConfig := do
  let n := nextNat; let b := nextTruth; let o := nextMaybe nextNat
  return {
    bearer := ← nextOf BearerKind.all, am := ← b, scope := ← nextOf BearerScope.all, atUe := ← b, channel := ← nextOf LogicalChannel.all, identity := ← n, pc5Index := ← n, relay := ← nextOf RelayCase.all,
    sendBits := ← n, receiveBits := ← n, links := ← nextList (do return ⟨← nextOf LinkKind.all, ← nextTruth⟩), primary := ← n, splitSecondary := ← o, splitThreshold := ← o, split := ← b, duplication := ← b,
    duplicationState := ← nextList n, security := ← nextSecurity, sentSecurityCommand := ← b, unprotected := ← b, sdapSend := ← b, sdapReceive := ← b, discardTimer := ← b, lowImportanceTimer := ← b, pduSetDiscard := ← b,
    outOfOrder := ← b, statusReport := ← b, gapReport := ← b, criticalBelow := ← o, reportingThresholds := ← nextList n, reportsNonCritical := ← b, retransmitBelow := ← o, pollBelow := ← o, rohcSend := ← nextRohc,
    rohcReceive := ← nextRohc, uplinkOnlyRohc := ← b, ehcSend := ← b, ehcReceive := ← b, ehcCidBits := ← n, ehcMaxCid := ← o, udc := ← nextMaybe (do return ⟨← nextNat, ← nextTruth, ← nextMaybe nextOctets⟩),
    continueRohc := ← b, continueEhcSend := ← b, continueEhcReceive := ← b, continueUdc := ← b, daps := ← b, dapsSourceRelease := ← b, targetSecurity := ← nextSecurity, targetRohcSend := ← nextRohc,
    targetRohcReceive := ← nextRohc, continuation := ← nextMaybe (do return ⟨← nextNat, ← nextNat, ← nextNat, ← nextNat⟩), initialDeliv := ← o, countSynchronized := ← b }

def LowerIndication.numbers : LowerIndication → List Nat
  | .discard id => [0, id, 0]
  | .discardDuplicates => [1, 0, 0]
  | .delayCritical id => [2, id, 0]
  | .delayReporting id i => [3, id, i]
  | .retransmissionTime id => [4, id, 0]
  | .pollingTime id => [5, id, 0]

def LowerIndication.ofNumbers : Nat → Nat → Nat → Option LowerIndication
  | 0, id, _ => some (.discard id)
  | 1, _, _ => some .discardDuplicates
  | 2, id, _ => some (.delayCritical id)
  | 3, id, i => some (.delayReporting id i)
  | 4, id, _ => some (.retransmissionTime id)
  | 5, id, _ => some (.pollingTime id)
  | _, _, _ => none

def PdcpAct.words : PdcpAct → String
  | .configured _ => "PDCP is configured"
  | .reconfigured _ => "is reconfigured"
  | .upperLayersUnseen => "upper layers are unseen"
  | .establishmentAsked => "is asked: establishment"
  | .reestablishmentAsked _ => "is asked: re-establishment"
  | .releaseAsked => "is asked: release"
  | .suspendAsked => "is asked: suspend"
  | .recoveryAsked _ => "is asked: data recovery"
  | .switchAsked => "is asked: uplink data switching"
  | .sduFromAbove .. => "is given an SDU"
  | .discardAsked => "is asked: discard"
  | .discardExpires _ => "discard timer expiry"
  | .remaining .. => "remaining time"
  | .confirmed .. => "is told: delivery confirmed"
  | .receives .. => "receives"
  | .reorderingExpires => "t-Reordering expiry"
  | .reorderingChanged => "t-Reordering changed"
  | .lowImportanceDiscard _ => "PSI based discard"
  | .duplicationForBearer _ => "is told: duplication for the DRB"
  | .duplicationForLinks .. => "is told: duplication for RLC entities"
  | .feedbackMade .. => "feedback made"
  | .securityIs .. => "security"
  | .settled => "settled"
  | .submits .. => "submits"
  | .delivers _ => "delivers"
  | .carries _ => "carries"
  | .determines _ => "determines COUNT"
  | .verified _ => "integrity verified"
  | .computesXMac _ => "X-MAC"
  | .sessionUnknown => "unknown session"
  | .carriesNoIp => "carries no IP"
  | .stores => "stores"
  | .discards => "discards"
  | .decompressesTo _ => "decompresses to"
  | .decompressionFails => "decompression fails"
  | .processes _ => "processes"
  | .protects .. => "protects"
  | .usesTargetRohc _ => "target ROHC"
  | .pendingInAll _ => "pending in all"
  | .saysMessageType => "says message type"
  | .associates .. => "associates COUNT"
  | .initially .. => "initially"
  | .has .. => "has"
  | .maintains _ => "maintains"
  | .maintainsTimers _ => "maintains timers"
  | .starts => "starts t-Reordering"
  | .stops => "stops t-Reordering"
  | .runs _ => "runs t-Reordering"
  | .timerOf .. => "discard timer"
  | .restartsTimerOf .. => "restarts discard timer"
  | .keepsSdu .. => "keeps SDU"
  | .keepsInAll _ => "keeps in all"
  | .keepsPdus _ => "keeps PDUs"
  | .exists_ _ => "exists"
  | .resets .. => "resets"
  | .decompressesStored .. => "decompresses stored SDUs"
  | .rohcIn .. => "ROHC state"
  | .bufferIs _ => "UDC buffer"
  | .contexts .. => "contexts"
  | .newFlow .. => "new flow"
  | .largeCids _ => "LARGE_CIDS"
  | .usesProfile _ => "ROHC profile"
  | .segmentsRohc _ => "ROHC segmentation"
  | .indicatesFailure _ => "indicates integrity failure"
  | .tells .. => "tells lower layer"
  | .givesFeedback .. => "gives feedback"
  | .duplicates .. => "duplicates"
  | .triggers .. => "triggers report"
  | .considersDelivered _ => "considers delivered"
  | .considersDiscarded _ => "considers discarded"
  | .counts .. => "counts"
  | .tellsVolume .. => "tells volume"
  | .serves .. => "serves"
  | .hasSets .. => "has functions"
  | .hasInstances .. => "has instances"
  | .usesCid _ => "ROHC CID"
  | .feedbackFor _ => "feedback refers to"
  | .computesMacI _ => "MAC-I"
  | .sessionIs _ => "session"
  | .feedbackGenerated _ => "feedback generated"
  | .blockGives _ => "UDC block gives"
  | .rateTooHigh _ => "rate too high for UDC"
  | .rohcInOMode _ => "ROHC O-mode"
  | .storesInAll _ => "stores in all"
  | .rohcHeader _ => "ROHC header"

/-- 0 for buffer status, 1 for delay status, and i + 1 for the i:th threshold. -/
def purposeNumber : VolumePurpose → Nat := VolumePurpose.code

def SduFacts.numbers (f : SduFacts) : List Nat :=
  [placeIn SduType.all f.type, truth f.pduSet.isSome, f.pduSet.getD 0, truth f.lowImportance, truth f.sdapControl, truth f.carriesIp, truth f.securityCommand]

def PdcpAct.data : PdcpAct → Octets
  | .configured c | .reconfigured c | .reestablishmentAsked c => c.data
  | .sduFromAbove id sdu f => numbers (id :: f.numbers) ++ sdu
  | .recoveryAsked l | .considersDelivered l | .considersDiscarded l => numbers l
  | .discardExpires n | .carries n | .determines n | .pendingInAll n | .keepsInAll n | .keepsPdus n | .usesProfile n | .usesCid n | .sessionIs n | .storesInAll n => four n
  | .remaining a b | .confirmed a b | .associates a b | .serves a b => numbers [a, b]
  | .receives l o | .submits l o => four l ++ o
  | .delivers o | .computesXMac o | .decompressesTo o | .bufferIs o | .computesMacI o | .blockGives o | .rohcHeader o => o
  | .lowImportanceDiscard b | .duplicationForBearer b | .verified b | .usesTargetRohc b | .runs b | .exists_ b | .largeCids b | .segmentsRohc b | .indicatesFailure b | .feedbackGenerated b | .rateTooHigh b | .rohcInOMode b => four (truth b)
  | .duplicationForLinks b l | .duplicates b l => numbers (truth b :: l)
  | .feedbackMade k b o | .givesFeedback k o b => numbers [placeIn ControlKind.all k, truth b] ++ o
  | .securityIs a b => numbers [truth a, truth b]
  | .processes l => numbers (l.map (placeIn PdcpStep.all))
  | .protects s u => numbers (placeIn PdcpStep.all s :: maybe (fun u => [u.algorithm.algorithm, u.algorithm.key, placeIn KeyName.all u.name, u.count, u.bearer, u.direction, u.first, u.stop]) u)
  | .initially v n | .has v n => numbers [placeIn CountVariable.all v, n]
  | .maintains l => numbers (l.map (placeIn CountVariable.all))
  | .maintainsTimers l => numbers (l.map (placeIn PdcpTimer.all))
  | .timerOf id t => numbers (id :: maybe (fun t => [placeIn PdcpTimer.all t]) t)
  | .restartsTimerOf id b | .keepsSdu id b => numbers [id, truth b]
  | .resets p b | .decompressesStored p b => numbers [placeIn CompressionPart.all p, truth b]
  | .rohcIn a s b => numbers [truth a, placeIn RohcState.all s, truth b]
  | .contexts p n | .hasInstances p n => numbers [placeIn CompressionPart.all p, n]
  | .newFlow p c => numbers [placeIn CompressionPart.all p, placeIn NewFlowChoice.all c]
  | .tells l i b => numbers (l :: truth b :: i.numbers)
  | .triggers k b => numbers [placeIn ControlKind.all k, truth b]
  | .counts p fresh again control => numbers ([purposeNumber p, control, fresh.length] ++ fresh ++ again)
  | .tellsVolume p l s => numbers [purposeNumber p, l, placeIn VolumeShare.all s]
  | .hasSets a b c => numbers [a, b, c]
  | .feedbackFor p => numbers [placeIn CompressionPart.all p]
  | _ => []

/-- The event that says this act of this entity. -/
def say (number time : Nat) (entity : String) (a : PdcpAct) : Event := .inside number time entity a.words a.data

/-- A PDU on its way: `sender` submits it and `receiver` receives it, each through its link 0. -/
def passes (number time : Nat) (sender receiver : String) (pdu : Octets) : Event := .packet ⟨number, time, "nr-pdcp", sender, receiver, pdu, none⟩

/-- Several acts of one entity in a row, numbered from `first`. The time is the number. -/
def story (first : Nat) (entity : String) (acts : List PdcpAct) : List Event := acts.zipIdx.map fun (a, i) => say (first + i) (first + i) entity a

/-! ### Back from the lines -/

def SduFacts.ofNumbers : List Nat → Option SduFacts
  | [t, s, n, l, c, i, d] => (SduType.all[t]?).map fun t => ⟨t, if s == 1 then some n else none, l == 1, c == 1, i == 1, d == 1⟩
  | _ => none

/-- An act with these words and this payload. `none`: they are not of this vocabulary. -/
def PdcpAct.ofWords (words : String) (o : Octets) : Option PdcpAct :=
  let l := numbersOf (o.take 48); let n (i : Nat) : Nat := l.getD i 0; let b (i : Nat) : Bool := n i == 1
  let config (_ : Unit) : Option PdcpConfig := (nextConfig (numbersOf o)).map (·.1)
  match words with
  | "PDCP is configured" => (config ()).map .configured
  | "is reconfigured" => (config ()).map .reconfigured
  | "upper layers are unseen" => some .upperLayersUnseen
  | "is asked: establishment" => some .establishmentAsked
  | "is asked: re-establishment" => (config ()).map .reestablishmentAsked
  | "is asked: release" => some .releaseAsked
  | "is asked: suspend" => some .suspendAsked
  | "is asked: data recovery" => some (.recoveryAsked (numbersOf o))
  | "is asked: uplink data switching" => some .switchAsked
  | "is given an SDU" => (SduFacts.ofNumbers ((l.drop 1).take 7)).map (.sduFromAbove (n 0) (o.drop 32))
  | "is asked: discard" => some .discardAsked
  | "discard timer expiry" => some (.discardExpires (n 0))
  | "remaining time" => some (.remaining (n 0) (n 1))
  | "is told: delivery confirmed" => some (.confirmed (n 0) (n 1))
  | "receives" => some (.receives (n 0) (o.drop 4))
  | "t-Reordering expiry" => some .reorderingExpires
  | "t-Reordering changed" => some .reorderingChanged
  | "PSI based discard" => some (.lowImportanceDiscard (b 0))
  | "is told: duplication for the DRB" => some (.duplicationForBearer (b 0))
  | "is told: duplication for RLC entities" => some (.duplicationForLinks (b 0) ((numbersOf o).drop 1))
  | "feedback made" => (ControlKind.all[n 0]?).map (.feedbackMade · (b 1) (o.drop 8))
  | "security" => some (.securityIs (b 0) (b 1))
  | "settled" => some .settled
  | "submits" => some (.submits (n 0) (o.drop 4))
  | "delivers" => some (.delivers o)
  | "carries" => some (.carries (n 0))
  | "determines COUNT" => some (.determines (n 0))
  | "integrity verified" => some (.verified (b 0))
  | "X-MAC" => some (.computesXMac o)
  | "unknown session" => some .sessionUnknown
  | "carries no IP" => some .carriesNoIp
  | "stores" => some .stores
  | "discards" => some .discards
  | "decompresses to" => some (.decompressesTo o)
  | "decompression fails" => some .decompressionFails
  | "processes" => some (.processes (l.filterMap (PdcpStep.all[·]?)))
  | "protects" => (PdcpStep.all[n 0]?).bind fun s => if n 1 == 0 then some (.protects s none) else (KeyName.all[n 4]?).map fun k => .protects s (some ⟨⟨n 2, n 3⟩, k, n 5, n 6, n 7, n 8, n 9⟩)
  | "target ROHC" => some (.usesTargetRohc (b 0))
  | "pending in all" => some (.pendingInAll (n 0))
  | "says message type" => some .saysMessageType
  | "associates COUNT" => some (.associates (n 0) (n 1))
  | "initially" => (CountVariable.all[n 0]?).map (.initially · (n 1))
  | "has" => (CountVariable.all[n 0]?).map (.has · (n 1))
  | "maintains" => some (.maintains (l.filterMap (CountVariable.all[·]?)))
  | "maintains timers" => some (.maintainsTimers (l.filterMap (PdcpTimer.all[·]?)))
  | "starts t-Reordering" => some .starts
  | "stops t-Reordering" => some .stops
  | "runs t-Reordering" => some (.runs (b 0))
  | "discard timer" => some (.timerOf (n 0) (if n 1 == 0 then none else PdcpTimer.all[n 2]?))
  | "restarts discard timer" => some (.restartsTimerOf (n 0) (b 1))
  | "keeps SDU" => some (.keepsSdu (n 0) (b 1))
  | "keeps in all" => some (.keepsInAll (n 0))
  | "keeps PDUs" => some (.keepsPdus (n 0))
  | "exists" => some (.exists_ (b 0))
  | "resets" => (CompressionPart.all[n 0]?).map (.resets · (b 1))
  | "decompresses stored SDUs" => (CompressionPart.all[n 0]?).map (.decompressesStored · (b 1))
  | "ROHC state" => (RohcState.all[n 1]?).map (.rohcIn (b 0) · (b 2))
  | "UDC buffer" => some (.bufferIs o)
  | "contexts" => (CompressionPart.all[n 0]?).map (.contexts · (n 1))
  | "new flow" => (CompressionPart.all[n 0]?).bind fun p => (NewFlowChoice.all[n 1]?).map (.newFlow p)
  | "LARGE_CIDS" => some (.largeCids (b 0))
  | "ROHC profile" => some (.usesProfile (n 0))
  | "ROHC segmentation" => some (.segmentsRohc (b 0))
  | "indicates integrity failure" => some (.indicatesFailure (b 0))
  | "tells lower layer" => (LowerIndication.ofNumbers (n 2) (n 3) (n 4)).map (.tells (n 0) · (b 1))
  | "gives feedback" => (ControlKind.all[n 0]?).map (.givesFeedback · (o.drop 8) (b 1))
  | "duplicates" => some (.duplicates (b 0) ((numbersOf o).drop 1))
  | "triggers report" => (ControlKind.all[n 0]?).map (.triggers · (b 1))
  | "considers delivered" => some (.considersDelivered (numbersOf o))
  | "considers discarded" => some (.considersDiscarded (numbersOf o))
  | "counts" => let r := (numbersOf o).drop 3; some (.counts (.ofCode (n 0)) (r.take (n 2)) (r.drop (n 2)) (n 1))
  | "tells volume" => (VolumeShare.all[n 2]?).map (.tellsVolume (.ofCode (n 0)) (n 1))
  | "serves" => some (.serves (n 0) (n 1))
  | "has functions" => some (.hasSets (n 0) (n 1) (n 2))
  | "has instances" => (CompressionPart.all[n 0]?).map (.hasInstances · (n 1))
  | "ROHC CID" => some (.usesCid (n 0))
  | "feedback refers to" => (CompressionPart.all[n 0]?).map .feedbackFor
  | "MAC-I" => some (.computesMacI o)
  | "session" => some (.sessionIs (n 0))
  | "feedback generated" => some (.feedbackGenerated (b 0))
  | "UDC block gives" => some (.blockGives o)
  | "rate too high for UDC" => some (.rateTooHigh (b 0))
  | "ROHC O-mode" => some (.rohcInOMode (b 0))
  | "stores in all" => some (.storesInAll (n 0))
  | "ROHC header" => some (.rohcHeader o)
  | _ => none

/-- What an event says about an entity. -/
def PdcpAct.of (entity : String) : Event → Option (Nat × PdcpAct)
  | .inside n _ node words o => if node == entity then (PdcpAct.ofWords words o).map (n, ·) else none
  | .packet p => if p.proto != "nr-pdcp" then none else let o := p.plain.getD p.data
    if p.src == entity then some (p.number, .submits 0 o) else if p.dst == entity then some (p.number, .receives 0 o) else none

/-! ## Writing well-formed PDUs (38.323 6.2) -/

/-- A sidelink DRB for groupcast or broadcast, or the sidelink SRB0 or SRB4: their Data PDU has a format of its own. -/
def PdcpConfig.plainSidelink (c : PdcpConfig) : Bool := c.bearer == .slSrb0 || c.bearer == .slSrb4 || (c.bearer == .slDrb && c.scope != .unicast)

/-- A PDCP Data PDU of this bearer, with an SN of `bits` bits. `data`: the Data field. `type`, `session`: the SDU type and the KNRP-sess ID, only written where the format has them. `mac`: the MAC-I, `[]` when there is none.
For an SRB of Uu, the MAC-I is always there: four octets of 0 when integrity protection is not configured. -/
def dataPdu (c : PdcpConfig) (bits sn : Nat) (data : Octets) (mac : Octets := if c.bearer = .srb then [0, 0, 0, 0] else []) (type : SduType := .ip) (session : Nat := 0) : Octets :=
  let t := placeIn SduType.all type
  let header : Octets := if c.plainSidelink then octets 2 (t * 8192 + sn) else match c.bearer with
    | .srb => octets 2 sn
    | .drb | .mrb => if bits = 12 then octets 2 (32768 + sn) else octets 3 (8388608 + sn)
    | .slDrb => (if bits = 12 then octets 2 (32768 + t * 4096 + sn) else octets 3 (8388608 + t * 1048576 + sn)) ++ octets 2 session
    | _ => octets 2 sn ++ octets 2 session
  header ++ data ++ mac

/-- Eight bits of a bitmap in each octet, the first bit being the most significant; filled up with 0. -/
def bitmapOctets : Nat → List Bool → Octets
  | 0, _ => []
  | _, [] => []
  | n + 1, l => ((List.range 8).foldl (fun s i => s * 2 + truth (l.getD i false)) 0).toUInt8 :: bitmapOctets n (l.drop 8)

/-- A PDCP status report. `bits`: the first bit is about the SDU with COUNT = FMC + 1; `true`: it was received. -/
def statusReport (fmc : Nat) (bits : List Bool) : Octets := 0x00 :: octets 4 fmc ++ bitmapOctets bits.length bits

/-- A PDCP SN gap report. `bits`: the first bit is about the SDU with COUNT = FDC + 1; `true`: it is discarded. -/
def gapReport (fdc : Nat) (bits : List Bool) : Octets := 0x40 :: octets 4 fdc ++ bitmapOctets bits.length bits

/-- A PDCP Control PDU for interspersed ROHC feedback, or for EHC feedback. -/
def feedbackPdu (kind : ControlKind) (feedback : Octets) : Octets := octets 1 (placeIn ControlKind.all kind * 16) ++ feedback

/-- A PDCP Control PDU for UDC feedback. -/
def udcFeedbackPdu (error : Bool) : Octets := [if error then 0x38 else 0x30]

/-! What is said is read back as it was said. -/

example : ∀ a ∈ ([.configured {
      bearer := .slDrb, scope := .broadcast, links := [⟨.am, true⟩, ⟨.srap, false⟩], splitSecondary := some 1, duplicationState := [1, 2], security := ⟨some ⟨1, 2⟩, none⟩, reportingThresholds := [5, 9],
      rohcSend := some ⟨3, [1, 2]⟩, ehcMaxCid := some 4, udc := some ⟨16, true, some [1, 255]⟩, continuation := some ⟨1, 2, 3, 4⟩, initialDeliv := some 70000, countSynchronized := false },
    .reconfigured { bearer := .drb, daps := true, targetSecurity := ⟨none, some ⟨3, 4⟩⟩ }, .upperLayersUnseen, .establishmentAsked, .reestablishmentAsked { bearer := .srb }, .releaseAsked, .suspendAsked, .recoveryAsked [1, 0],
    .switchAsked, .sduFromAbove 70000 [1, 2, 3] { type := .arp, pduSet := some 4, lowImportance := true, sdapControl := true, carriesIp := false, securityCommand := true }, .discardAsked, .discardExpires 3, .remaining 3 5,
    .confirmed 1 2, .receives 1 [7], .reorderingExpires, .reorderingChanged, .lowImportanceDiscard true, .duplicationForBearer true, .duplicationForLinks false [1, 2], .feedbackMade .ehcFeedback true [5],
    .securityIs true false, .settled] : List PdcpAct), PdcpAct.of "e" (say 5 0 "e" a) = some (5, a) := by decide +kernel
example : ∀ a ∈ ([.submits 2 [8, 9], .delivers [1], .carries 3, .determines 4096, .verified false, .computesXMac [1, 2, 3, 4], .sessionUnknown, .carriesNoIp, .stores, .discards, .decompressesTo [4], .decompressionFails,
    .processes [.ehc, .ciphering], .protects .ciphering none, .protects .integrity (some ⟨⟨1, 2⟩, .nrpik, 3, 4, 1, 0, 9⟩), .usesTargetRohc true, .pendingInAll 500, .saysMessageType, .associates 1 2, .initially .rxDeliv 5,
    .has .rxReord 6, .maintains [.txNext, .rxNext], .maintainsTimers [.reordering], .starts, .stops, .runs true, .timerOf 4 none, .timerOf 4 (some .discardLowImportance), .restartsTimerOf 4 false] : List PdcpAct),
    PdcpAct.of "e" (say 5 0 "e" a) = some (5, a) := by decide +kernel
example : ∀ a ∈ ([.keepsSdu 4 true, .keepsInAll 0, .keepsPdus 3, .decompressesStored .ehcReceive true,
    .exists_ false, .resets .ehcReceive true, .rohcIn true .ir true, .bufferIs [0, 0], .contexts .rohcSend 15, .newFlow .ehcSend .uncompressed, .largeCids true, .usesProfile 257, .segmentsRohc false, .indicatesFailure true,
    .tells 1 (.delayReporting 4 2) true, .tells 0 .discardDuplicates false, .givesFeedback .udcFeedback [3] true, .duplicates true [1], .triggers .gapReport true, .considersDelivered [1, 2], .considersDiscarded [3],
    .counts (.delayStatusThreshold 2) [1, 2] [3] 4, .tellsVolume .bufferStatus 1 .exceptControl, .serves 1 1, .hasSets 2 2 2, .hasInstances .rohcReceive 2] : List PdcpAct), PdcpAct.of "e" (say 5 0 "e" a) = some (5, a) := by decide +kernel
example : ∀ a ∈ ([.usesCid 16, .feedbackFor .rohcSend, .computesMacI [1, 2, 3, 4], .sessionIs 70, .feedbackGenerated false, .blockGives [6, 7], .rateTooHigh true, .rohcInOMode true, .storesInAll 2, .rohcHeader [5]] : List PdcpAct), PdcpAct.of "e" (say 5 0 "e" a) = some (5, a) := by decide +kernel

end FiveG.NrPdcp
