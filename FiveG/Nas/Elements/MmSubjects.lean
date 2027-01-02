import FiveG.Nas.Elements.MmCommon
import FiveG.Nas.Elements.MmFirst
import FiveG.Nas.Elements.MmSecond
import FiveG.Nas.Elements.MmThird
import FiveG.Nas.Elements.MmFourth
import FiveG.Nas.Elements.MmFifth
import FiveG.Nas.Elements.MmPolicy
import FiveG.Nas.Elements.MmLists
import FiveG.Nas.Story

/-! The rules on the elements of 24.501 9.11.2, 9.11.3 and D.6 by subject, each with a course of events in which all are at work and none is broken. -/
namespace FiveG.Nas

/-- A UE and the network that write elements common to both protocols (24.501 9.11.2). -/
def mmCommonWritten : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.2.8" [1, 0, 0, 7, 1, 0, 0, 8]), (.deed, writesMmElement "9.11.2.10" [64, 1, 1, 112, 0, 1, 9])] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, writesMmElement "9.11.2.1A" [1]), (.deed, writesMmElement "9.11.2.7" [5]), (.deed, writesMmElement "9.11.2.18" [1])] ++ ends)
def mmCommonCoding : Subject where
  title := "NAS: how information elements common to both protocols are written"
  members := [⟨mmCommonFollowTheirFigure.watch⟩, ⟨mmCommonLengthsAreInRange.watch⟩, ⟨mmCommonSpareBitsAreZero.watch⟩, ⟨mmCommonValuesAsDemanded.watch⟩, ⟨mmCommonValuesMayBeSo.watch⟩]
  scenario := mmCommonWritten
  together := Or.inr (by decide +kernel)

/-- What the nodes say of elements common to both protocols (24.501 9.11.2) and do with them. -/
def mmCommonUsed : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.2.7" [5]), (.deed, meansByMm "9.11.2.7" "the sequence number is coded as 9.10 says"), (.deed, treatsMmElement "ignores the service-level-AA parameter" "unknown IEI in its type"), (.deed, treatsMmElement "ignores octets 9 and 10 of the S1 mode to N1 mode NAS transparent container" "")] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [] ++ ends)
def mmCommonHandling : Subject where
  title := "NAS: what information elements common to both protocols mean and what is done with them"
  members := [⟨mmCommonMeanWhatTheTextSays.watch⟩, ⟨mmCommonNodesTreatThemAsTold.watch⟩, ⟨mmCommonUeMayTreatsThemAsTold.watch⟩]
  scenario := mmCommonUsed
  together := Or.inr (by decide +kernel)

/-- A UE and the network that write elements of 24.501 9.11.3.1 to 9.11.3.18. -/
def mmFirstWritten : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.7" [9]), (.deed, writesMmElement "9.11.3.1" [3, 240, 0, 0, 0, 0, 0, 0, 0, 10]), (.deed, writesMmElement "9.11.3.4" [1, 0, 241, 16, 240, 255, 0, 0, 33, 67])] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, writesMmElement "9.11.3.6" [9]), (.deed, writesMmElement "9.11.3.9" [32, 0, 241, 16, 0, 0, 1])] ++ ends)
def mmFirstCoding : Subject where
  title := "NAS: how information elements of 24.501 9.11.3.1 to 9.11.3.18 are written"
  members := [⟨mmFirstFollowTheirFigure.watch⟩, ⟨mmFirstLengthsAreInRange.watch⟩, ⟨mmFirstSpareBitsAreZero.watch⟩, ⟨mmFirstValuesAsDemanded.watch⟩, ⟨mmFirstValuesShouldBeSo.watch⟩]
  scenario := mmFirstWritten
  together := Or.inr (by decide +kernel)

/-- What the nodes say of elements of 24.501 9.11.3.1 to 9.11.3.18 and do with them. -/
def mmFirstUsed : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.10" [0, 0]), (.deed, meansByMm "9.11.3.10" "the contents give the security features defined for 5GS, as in 33.501"), (.deed, takesMmValue "9.11.3.2" "Cause value" 0 111), (.deed, treatsMmElement "keeps the MCC and MNC of the TAI that it writes as deleted" "deletion of a TAI"), (.deed, treatsMmElement "takes octets 4, 5 and 6 of the 5GS network feature support as all zero" "contents of one octet received"), (.deed, treatsMmElement "transmits the stored digits in full hexadecimal" "stored MCC with a digit above 9")] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, treatsMmElement "writes only two digits of the MNC in a TAI sent over the radio" "PCS 1900 in North America"), (.deed, treatsMmElement "ignores the RSLPVU and RSLPPU bits" "both bits 0 in a 5GMM capability")] ++ ends)
def mmFirstHandling : Subject where
  title := "NAS: what information elements of 24.501 9.11.3.1 to 9.11.3.18 mean and what is done with them"
  members := [⟨mmFirstMeanWhatTheTextSays.watch⟩, ⟨mmFirstUnusedValuesAreTakenAsTold.watch⟩, ⟨mmFirstNodesTreatThemAsTold.watch⟩, ⟨mmFirstNetworkMayTreatsThemAsTold.watch⟩, ⟨mmFirstNetworkTreatsThemAsTold.watch⟩, ⟨mmFirstUeTreatsThemAsTold.watch⟩, ⟨mmFirstUeShouldTreatsThemAsTold.watch⟩]
  scenario := mmFirstUsed
  together := Or.inr (by decide +kernel)

/-- A UE and the network that write elements of 24.501 9.11.3.18A to 9.11.3.37A. -/
def mmSecondWritten : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.20" [9]), (.deed, writesMmElement "9.11.3.32" [7])] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, writesMmElement "9.11.3.37" [8, 1, 0, 0, 7, 1, 0, 0, 8]), (.deed, writesMmElement "9.11.3.18A" [8, 0, 241, 16, 1, 0, 0, 0, 9])] ++ ends)
def mmSecondCoding : Subject where
  title := "NAS: how information elements of 24.501 9.11.3.18A to 9.11.3.37A are written"
  members := [⟨mmSecondFollowTheirFigure.watch⟩, ⟨mmSecondLengthsAreInRange.watch⟩, ⟨mmSecondSpareBitsAreZero.watch⟩, ⟨mmSecondValuesAsDemanded.watch⟩, ⟨mmSecondValuesMayBeSo.watch⟩]
  scenario := mmSecondWritten
  together := Or.inr (by decide +kernel)

/-- What the nodes say of elements of 24.501 9.11.3.18A to 9.11.3.37A and do with them. -/
def mmSecondUsed : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.24" [1]), (.deed, meansByMm "9.11.3.24" "the container holds an EPS NAS message of 24.301"), (.deed, treatsMmElement "ignores the data type of the CIoT small data container" "spare value of it"), (.deed, treatsMmElement "stores the complete list of ciphering data sets" "16 at most in it")] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, takesMmValue "9.11.3.18D" "Control plane service type value" 4 0), (.deed, treatsMmElement "considers the first 8 LADN DNN values" "more than 8 in a LADN indication")] ++ ends)
def mmSecondHandling : Subject where
  title := "NAS: what information elements of 24.501 9.11.3.18A to 9.11.3.37A mean and what is done with them"
  members := [⟨mmSecondMeanWhatTheTextSays.watch⟩, ⟨mmSecondUnusedValuesAreTakenAsTold.watch⟩, ⟨mmSecondNodesTreatThemAsTold.watch⟩, ⟨mmSecondNetworkTreatsThemAsTold.watch⟩, ⟨mmSecondUeTreatsThemAsTold.watch⟩]
  scenario := mmSecondUsed
  together := Or.inr (by decide +kernel)

/-- A UE and the network that write elements of 24.501 9.11.3.38 to 9.11.3.53A. -/
def mmThirdWritten : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.47" [1]), (.deed, writesMmElement "9.11.3.50" [1])] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, writesMmElement "9.11.3.46" [17, 1]), (.deed, writesMmElement "9.11.3.49" [96, 0, 241, 16])] ++ ends)
def mmThirdCoding : Subject where
  title := "NAS: how information elements of 24.501 9.11.3.38 to 9.11.3.53A are written"
  members := [⟨mmThirdFollowTheirFigure.watch⟩, ⟨mmThirdLengthsAreInRange.watch⟩, ⟨mmThirdSpareBitsAreZero.watch⟩, ⟨mmThirdValuesAsDemanded.watch⟩]
  scenario := mmThirdWritten
  together := Or.inr (by decide +kernel)

/-- What the nodes say of elements of 24.501 9.11.3.38 to 9.11.3.53A and do with them. -/
def mmThirdUsed : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.41" [5]), (.deed, meansByMm "9.11.3.41" "the value is coded as the PDU session identity of 24.007"), (.deed, treatsMmElement "ignores the optional IE of a payload container entry" "unknown IEI in its type"), (.deed, treatsMmElement "ignores the MCC and MNC of the list" "list of whole PLMNs"), (.deed, treatsMmElement "ignores the event notification indicator" "type from 1 to 255")] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, takesMmValue "9.11.3.47" "Request type value" 0 1), (.deed, treatsMmElement "takes an MA PDU request as an initial request" "network without MA PDU sessions")] ++ ends)
def mmThirdHandling : Subject where
  title := "NAS: what information elements of 24.501 9.11.3.38 to 9.11.3.53A mean and what is done with them"
  members := [⟨mmThirdMeanWhatTheTextSays.watch⟩, ⟨mmThirdUnusedValuesAreTakenAsTold.watch⟩, ⟨mmThirdNodesTreatThemAsTold.watch⟩, ⟨mmThirdNetworkTreatsThemAsTold.watch⟩, ⟨mmThirdUeMayTreatsThemAsTold.watch⟩, ⟨mmThirdUeTreatsThemAsTold.watch⟩]
  scenario := mmThirdUsed
  together := Or.inr (by decide +kernel)

/-- A UE and the network that write elements of 24.501 9.11.3.54 to 9.11.3.86. -/
def mmFourthWritten : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.54" [224, 224]), (.deed, writesMmElement "9.11.3.77" [3, 2, 0])] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, writesMmElement "9.11.3.81" [1]), (.deed, writesMmElement "9.11.3.75" [16, 5, 19, 1, 0, 128, 1, 0, 0, 7, 1, 0, 0, 8])] ++ ends)
def mmFourthCoding : Subject where
  title := "NAS: how information elements of 24.501 9.11.3.54 to 9.11.3.86 are written"
  members := [⟨mmFourthFollowTheirFigure.watch⟩, ⟨mmFourthLengthsAreInRange.watch⟩, ⟨mmFourthSpareBitsAreZero.watch⟩, ⟨mmFourthValuesAsDemanded.watch⟩, ⟨mmFourthValuesMayBeSo.watch⟩]
  scenario := mmFourthWritten
  together := Or.inr (by decide +kernel)

/-- What the nodes say of elements of 24.501 9.11.3.54 to 9.11.3.86 and do with them. -/
def mmFourthUsed : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.84" [1, 2]), (.deed, meansByMm "9.11.3.84" "the two times are the shortest and the longest registration wait time, coded as octet 2 of a GPRS timer of 24.008 10.5.7.3"), (.deed, takesMmValue "9.11.3.69" "Deletion request" 2 0), (.deed, treatsMmElement "takes the paging subgroup ID as 0" "value above 7 in a paging subgroup ID"), (.deed, treatsMmElement "stores the complete list of extended rejected S-NSSAIs" "8 at most in it")] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, treatsMmElement "stores octets 7 to 10 of the UE security capability as they are" "octets 7 to 10 received")] ++ ends)
def mmFourthHandling : Subject where
  title := "NAS: what information elements of 24.501 9.11.3.54 to 9.11.3.86 mean and what is done with them"
  members := [⟨mmFourthMeanWhatTheTextSays.watch⟩, ⟨mmFourthUnusedValuesAreTakenAsTold.watch⟩, ⟨mmFourthNodesTreatThemAsTold.watch⟩, ⟨mmFourthNetworkTreatsThemAsTold.watch⟩, ⟨mmFourthUeTreatsThemAsTold.watch⟩]
  scenario := mmFourthUsed
  together := Or.inr (by decide +kernel)

/-- A UE and the network that write elements of 24.501 9.11.3.87 to 9.11.3.112. -/
def mmFifthWritten : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.89" [1, 2, 3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 1])] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, writesMmElement "9.11.3.88" [1]), (.deed, writesMmElement "9.11.3.97" [1, 1, 1, 2]), (.deed, writesMmElement "9.11.3.103" [])] ++ ends)
def mmFifthCoding : Subject where
  title := "NAS: how information elements of 24.501 9.11.3.87 to 9.11.3.112 are written"
  members := [⟨mmFifthFollowTheirFigure.watch⟩, ⟨mmFifthLengthsAreInRange.watch⟩, ⟨mmFifthSpareBitsAreZero.watch⟩, ⟨mmFifthValuesAsDemanded.watch⟩]
  scenario := mmFifthWritten
  together := Or.inr (by decide +kernel)

/-- What the nodes say of elements of 24.501 9.11.3.87 to 9.11.3.112 and do with them. -/
def mmFifthUsed : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.89" [1, 2, 3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 1]), (.deed, meansByMm "9.11.3.89" "the relay service code and Nonce_1 are those of 24.554"), (.deed, takesMmValue "9.11.3.107" "ASKT" 2 0), (.deed, treatsMmElement "takes the UE paging probability of an LP-WUSPS assistance information as above 95 % and up to 100 %" "value above 10100"), (.deed, treatsMmElement "stores the complete extended LADN information" "8 at most in it")] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.omission, treatsMmElement "gives in an NSAG an S-NSSAI that is not in the configured NSSAI" "NSAG information sent")] ++ ends)
def mmFifthHandling : Subject where
  title := "NAS: what information elements of 24.501 9.11.3.87 to 9.11.3.112 mean and what is done with them"
  members := [⟨mmFifthMeanWhatTheTextSays.watch⟩, ⟨mmFifthUnusedValuesAreTakenAsTold.watch⟩, ⟨mmFifthNodesTreatThemAsTold.watch⟩, ⟨mmFifthNetworkTreatsThemAsTold.watch⟩, ⟨mmFifthUeTreatsThemAsTold.watch⟩]
  scenario := mmFifthUsed
  together := Or.inr (by decide +kernel)

/-- A UE and the network that write elements of UE policy delivery (24.501 D.6). -/
def mmPolicyWritten : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "D.6.5" [3]), (.deed, writesMmElement "D.6.4" [])] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, writesMmElement "D.6.2" [0, 11, 0, 241, 16, 0, 6, 0, 1, 0, 2, 1, 9]), (.deed, writesMmElement "D.6.7" [1])] ++ ends)
def mmPolicyCoding : Subject where
  title := "NAS: how information elements of UE policy delivery are written"
  members := [⟨mmPolicyFollowTheirFigure.watch⟩, ⟨mmPolicyLengthsAreInRange.watch⟩, ⟨mmPolicySpareBitsAreZero.watch⟩, ⟨mmPolicyValuesAsDemanded.watch⟩]
  scenario := mmPolicyWritten
  together := Or.inr (by decide +kernel)

/-- What the nodes say of elements of UE policy delivery (24.501 D.6) and do with them. -/
def mmPolicyUsed : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "D.6.7" [1]), (.deed, meansByMm "D.6.7" "the UE may not accept a URSP signalled by an SNPN that it did not subscribe to"), (.deed, takesMmValue "D.6.3" "Cause" 1 111), (.deed, treatsMmElement "gives the PLMN ID part of the SNPN identity in the UE policy section management subresult" "UE in SNPN access operation mode")] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, treatsMmElement "gives the PLMN ID part of its SNPN identity in the UE policy section management sublist" "PCF in an SNPN")] ++ ends)
def mmPolicyHandling : Subject where
  title := "NAS: what information elements of UE policy delivery mean and what is done with them"
  members := [⟨mmPolicyMeanWhatTheTextSays.watch⟩, ⟨mmPolicyUnusedValuesAreTakenAsTold.watch⟩, ⟨mmPolicyNetworkTreatsThemAsTold.watch⟩, ⟨mmPolicyUeTreatsThemAsTold.watch⟩]
  scenario := mmPolicyUsed
  together := Or.inr (by decide +kernel)

/-- A UE that lists two LADN DNNs, and the network that gives a tracking area identity list. -/
def mmListsWritten : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, writesMmElement "9.11.3.29" [2, 1, 0x61, 2, 1, 0x62])] ++ ends)
  ++ story 2000 "AMF1" (know [isNetwork] ++ [(.deed, writesMmElement "9.11.3.9" [0x20, 0, 0xf1, 0x10, 0, 0, 1])] ++ ends)
def mmListsAsAWhole : Subject where
  title := "NAS: how many tracking areas a list holds and which entries differ"
  members := [⟨mmListsHoldAtMost16Tais.watch⟩, ⟨mmEntriesAreDifferent.watch⟩]
  scenario := mmListsWritten
  together := Or.inr (by decide +kernel)

end FiveG.Nas
