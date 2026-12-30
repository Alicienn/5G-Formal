import FiveG.Pfcp.AccessPerformance
import FiveG.Pfcp.GroupServices
import FiveG.Pfcp.LowLatency
import FiveG.Pfcp.RuleScenarios
import FiveG.Pfcp.SessionServices
import FiveG.Pfcp.SmfSets
import FiveG.Pfcp.TimeSensitive

/-! Courses of events for the subjects of the services of 5.20 to 5.31: in each, an SMF and a UPF with all the features use all the options of the subject, and break no rule. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- MA PDU sessions and their tunnels: every occasion of these rules. -/
def steeringCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [ie 113 [5], group 220 [ie 223 [1], ie 330 [4]], group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 170 [0, 1]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  does "smf" (.serves .servesBothAccesses [.bothInFiveG] true), does "smf" (.serves .servesBothAccesses [.threeGppInEpc, .ueSupportsTheCombination] true),
  does "smf" (.serves .servesBothAccesses [.nonThreeGppInEpc, .ueSupportsTheCombination] true), does "smf" (.serves .usesTheNonThreeGppAccess [.untrustedAccess] true),
  does "smf" (.serves .usesTheNonThreeGppAccess [.trustedAccess] true), does "smf" (.serves .usesTheNonThreeGppAccess [.wirelineAccess] true), does "upf" (.serves .steersAFlowInTwoWays [.flowOfAnMaSession] false),
  does "upf" (.serves .speaksTheMultipathProtocol [.mptcpUsed] true), does "upf" (.serves .speaksTheMultipathProtocol [.mpquicUsed] true),
  establish 2 102 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 170 [0, 1]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  does "smf" (.pursues .multiAccessSession [] [1]), established 2 102 502 [],
  establish 3 103 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 3]], group 1 [ie 56 [0, 2], group 2 [ie 20 [0], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 3]], group 1 [ie 56 [0, 3], group 2 [ie 20 [1]], ie 170 [0, 1]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]], group 3 [ie 108 [0, 0, 0, 3], ie 44 [2, 0], group 4 [ie 42 [1]]]],
  does "smf" (.pursues .oneAccessInEpc [1, 2, 3] []), does "smf" (.pursues .eachAccessAnchored [1, 2, 3] []), established 3 103 503 [], does "smf" (.serves .usesThisTunnel [.accessInFiveG, .overN3OrN9] true),
  does "smf" (.serves .usesThisTunnel [.accessInEpc, .overS5S8] true), does "smf" (.serves .usesThisTunnel [.accessInEpc, .overS2b] true), does "smf" (.serves .addsTunnelsForBearers [.accessInEpc] true),
  does "smf" (.serves .addsPdrsAndFarsForBearers [.accessInEpc] true),
  establish 4 104 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 170 [0, 1]], group 1 [ie 56 [0, 2], group 2 [ie 20 [1]], ie 170 [0, 2]], group 1 [ie 56 [0, 3], group 2 [ie 20 [1]], ie 170 [0, 3]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]], group 165 [ie 170 [0, 2], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]], group 165 [ie 170 [0, 3], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 3], ie 174 [2]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]], group 3 [ie 108 [0, 0, 0, 3], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 3, 10, 0, 1, 3]]]],
  does "smf" (.pursues .flowsOnBearers [1, 2, 3] [2, 5, 5, 6]), does "smf" (.pursues .flowsOnBearers [1, 2, 3] [2, 5, 5, 6]), established 4 104 504 []])

/-- Steering functionalities and multipath proxies: every occasion of these rules. -/
def proxiesCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [group 220 [ie 222 [1], ie 330 [3], ie 224 [1, 0]]], does "smf" (.pursues .steeringNeeded [] [1, 2, 3]),
  established 1 101 501 [group 221 [group 225 [ie 228 [2, 1, 0, 80, 10, 0, 0, 1], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]], group 331 [ie 332 [2, 4, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]], group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]]]],
  establish 2 102 [group 220 [ie 223 [1], ie 330 [4]]], does "smf" (.pursues .steeringNeeded [] [0, 4]),
  established 2 102 502 [group 221 [group 226 [ie 231 [1]], group 331 [ie 332 [2, 5, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]]]], establish 3 103 [group 220 [ie 330 [1]]],
  established 3 103 503 [group 221 [group 331 [ie 332 [2, 2, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]]]], establish 4 104 [group 220 [ie 222 [1], ie 330 [3], ie 224 [1, 0]]],
  established 4 104 504 [group 221 [group 225 [ie 228 [2, 1, 0, 80, 10, 0, 0, 1], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]], group 331 [ie 332 [2, 4, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]], group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]]]],
  does "smf" (.serves .changesTheAtsssControl [.steeringRulesUpdated] true), establish 5 105 [ie 113 [1], group 220 [ie 222 [1], ie 330 [3], ie 224 [1, 0]]],
  established 5 105 505 [group 221 [group 225 [ie 228 [2, 1, 0, 80, 10, 0, 0, 1], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]], group 331 [ie 332 [2, 4, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]], group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]]]],
  establish 6 106 [ie 113 [3], group 220 [ie 223 [1], ie 330 [2]]],
  established 6 106 506 [group 221 [group 226 [ie 231 [1]], group 331 [ie 332 [3, 3, 0, 80, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ie 229 [15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]]],
  establish 7 107 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 3], ie 265 [1]], group 3 [ie 108 [0, 0, 0, 3], ie 44 [2, 0], group 4 [ie 42 [1]]]],
  does "smf" (.pursues .multipathUplink [1] [1]), established 7 107 507 [],
  establish 8 108 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 3], ie 265 [2]], group 3 [ie 108 [0, 0, 0, 3], ie 44 [2, 0], group 4 [ie 42 [1]]]],
  does "smf" (.pursues .multipathUplink [1] [2]), established 8 108 508 [], does "upf" (.serves .proxiesTheConnection [.mptcpUsed] true), does "upf" (.serves .proxiesTheConnection [.mpquicUsed] true),
  does "upf" (.serves .handsToTheProxy [.mptcpTraffic] true), does "upf" (.serves .usesTheSessionEntry [.mptcpTraffic] true), does "upf" (.serves .usesTheSessionEntry [.mpquicTraffic] true),
  does "upf" (.storesProxyEntry ⟨.mptcp, true, [.linkAddresses, .remoteHost, .routableAddress, .sourcePort]⟩),
  does "upf" (.storesProxyEntry ⟨.mpquicUdp, true, [.linkAddresses, .proxyAddress, .remoteHost, .ueAddress, .routableAddress, .sourcePort, .flowId]⟩), does "upf" (.serves .translatesWithARoutableAddress [.mptcpUsed] true),
  does "upf" (.serves .translatesWithARoutableAddress [.mpquicUsed] true), does "upf" (.serves .detectsMultipathByThePdr [.uplinkMultipath] true), does "upf" (.serves .detectsMultipathByItsAddresses [.uplinkMultipath] true),
  does "upf" (.serves .detectsMultipathByTheMar [.downlinkMultipath] true), does "upf" (.serves .detectsMultipathByItsDestination [.downlinkMultipath] true), establish 9 109 [ie 113 [1], group 220 [ie 330 [3]]],
  established 9 109 509 [group 221 [group 331 [ie 332 [2, 2, 0, 80, 2, 2, 2, 2], ie 332 [2, 3, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]]]], establish 10 110 [ie 113 [1], group 220 [ie 330 [3]]],
  established 10 110 510 [group 221 [group 331 [ie 332 [2, 4, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]]]], establish 11 111 [ie 113 [3], group 220 [ie 330 [3]]],
  established 11 111 511 [group 221 [group 331 [ie 332 [3, 4, 0, 80, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ie 229 [15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]]],
  establish 12 112 [ie 113 [5], group 220 [ie 330 [4]]],
  established 12 112 512 [group 221 [group 331 [ie 332 [3, 5, 0, 80, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ie 229 [15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]]],
  does "upf" (.serves .sendsTheUnwrappedPayload [.mpquicUplink] true), does "upf" (.serves .wrapsThePayload [.mpquicDownlink] true), does "upf" (.serves .usesTheConnectionOfTheFlow [.mpquicDownlink] true),
  does "upf" (.serves .usesTheFamilyOfTheConnection [.mpquicUplink, .udpInADualStackSession] true)])

/-- Access performance and access availability: every occasion of these rules. -/
def performanceCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [group 220 [ie 223 [1], ie 224 [5, 2, 5, 6]]], does "smf" (.pursues .performanceMeasured [] [1, 5, 6]),
  established 1 101 501 [group 221 [group 226 [ie 231 [1]], group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]], group 227 [ie 124 [5], ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]], group 227 [ie 124 [6], ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]]]],
  establish 2 102 [group 220 [ie 223 [1], ie 224 [1, 0]]], does "smf" (.pursues .performanceMeasured [] [0]), established 2 102 502 [group 221 [group 226 [ie 231 [1]], group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]]]],
  establish 3 103 [group 220 [ie 223 [1], ie 224 [3, 0]], group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 170 [0, 1]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [1], group 166 [ie 108 [0, 0, 0, 1]], group 167 [ie 108 [0, 0, 0, 2]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  does "smf" (.pursues .smallestDelayWithoutPmf [] []), established 3 103 503 [group 221 [group 226 [ie 231 [1]], group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]]]], establish 4 104 [ie 113 [1], group 220 [ie 224 [5, 2, 5, 6]]],
  established 4 104 504 [group 221 [group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]], group 227 [ie 124 [5], ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]], group 227 [ie 124 [6], ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]]]],
  establish 5 105 [ie 113 [5], group 220 [ie 224 [1, 0]]], established 5 105 505 [group 221 [group 227 [ie 230 [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]]],
  establish 6 106 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]],
  does "smf" (.pursues .guaranteedWithoutRedundancy [1] []), established 6 106 506 [],
  establish 7 107 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 212 [ie 215 [1], group 216 [ie 217 [1]]]],
  established 7 107 507, report 8 107 [ie 39 [32], group 214 [ie 215 [1], group 218 [ie 219 [5]]]], does "upf" (.pursues .accessChangeDetected [] [1, 1]), reported 8 507,
  establish 9 109 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 170 [0, 1]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  established 9 109 509, modify 10 509 [group 169 [ie 170 [0, 1], ie 176 []]], does "smf" (.pursues .accessGone [1] [1]), modified 10 109,
  establish 11 111 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 170 [0, 1]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]],
  established 11 111 511, modify 12 511 [group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]], group 169 [ie 170 [0, 1], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]]],
  does "smf" (.pursues .accessAdded [1] [1]), modified 12 111,
  establish 13 113 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 170 [0, 1]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  established 13 113 513, modify 14 513 [ie 219 [1]], does "smf" (.pursues .accessLost [] [1]), modified 14 113,
  establish 15 115 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 170 [0, 1]], group 165 [ie 170 [0, 1], ie 171 [0], ie 172 [0], group 166 [ie 108 [0, 0, 0, 1], ie 174 [1]], group 167 [ie 108 [0, 0, 0, 2], ie 174 [2]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  established 15 115 515, modify 16 515 [ie 219 [5]], does "smf" (.pursues .accessBack [] [1]), modified 16 115, does "upf" (.serves .sendsOnTheRemovedAccess [.accessRemoved] false),
  does "upf" (.serves .sendsOnTheLostAccess [.toldUnavailable] false), does "upf" (.serves .measuresTheRtt [.byTheUe] true), does "upf" (.serves .measuresTheRtt [.byTheUpf] true),
  does "upf" (.serves .measuresTheLoss [.byTheUe] true), does "upf" (.serves .measuresTheLoss [.byTheUpf] true), does "upf" (.serves .reportsAnAccess [.byTheUe] true), does "upf" (.serves .givesAssistanceData [.byTheUe] true),
  does "upf" (.serves .asksAboutDuplication [.byTheUpf] true), does "upf" (.serves .usesAnotherFlowForPmfp [.pmfpExchanged] false), does "upf" (.serves .learnsTheFlowOfThePmf [.pmfpReceived] true),
  does "upf" (.serves .handsToThePmf [.pmfpReceived] true), does "upf" (.serves .learnsTheAddressOfThePmf [.pmfpReceived] true), does "upf" (.serves .sendsPmfpOnTheLearntFlow [.pmfpToSend] true),
  does "upf" (.serves .usesTheAddressOfThePmf [.pmfpToSend] true), does "upf" (.serves .appliesTheSplitOfTheUe [.balancedWithAssistance, .assistanceDataReceived] true),
  does "upf" (.serves .keepsTheOriginalSplit [.splitOfTheUeApplied] true), does "upf" (.serves .returnsToTheOriginalSplit [.assistanceEnded] true), does "upf" (.serves .suspendsDuplication [.redundantSteering] true),
  does "upf" (.serves .resumesDuplication [.redundantSteering, .duplicationSuspended] true)])

/-- UPFs controlled by a set of SMFs: every occasion of these rules. -/
def setsCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [ie 178 [2, 10, 0, 0, 3], group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]],
  does "upf" (.serves .supportsSeveralAssociations [.controlledBySmfSets] true), does "upf" (.serves .supportsOneAssociation [.controlledBySmfSets] true),
  goes "smf" "upf" (nodeMessage .associationSetupRequest 2 [ie 60 [2, 3, 115, 101, 116], ie 96 [0, 0, 0, 1], ie 89 [8]]), does "smf" (.pursues .setWideAssociation [] [3, 115, 101, 116]),
  does "smf" (.serves .setsUpASecondAssociation [.oneAssociationForTheSet] false), goes "smf" "upf" (nodeMessage .associationSetupRequest 3 [ie 60 [0, 10, 0, 0, 1], ie 96 [0, 0, 0, 1], ie 89 [32], ie 180 [0, 3, 115, 101, 116]]),
  does "smf" (.pursues .ownAssociation [] [3, 115, 101, 116]), does "smf" (.serves .setsUpItsAssociation [.inTheSet] true), does "smf" (.serves .releasesItsAssociation [.leftTheSet] true),
  does "smf" (.assignsFseid ⟨[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], [[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 9]]⟩), does "smf" (.serves .changesTheSessionOfAnother [.oneAssociationForTheSet] true),
  does "smf" (.serves .changesTheSessionOfAnother [.associationForEachSmf] true), does "smf" (.serves .changesTheAssociationOfTheSet [.oneAssociationForTheSet] true),
  does "upf" (.serves .allowsTheOtherSmf [.otherSmfOfTheSetAsks] true),
  establish 4 104 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 4 104 504,
  modify 5 504 [ie 60 [0, 10, 0, 0, 3]], does "smf" (.pursues .takesControl [] [0, 10, 0, 0, 3]), modified 5 104,
  establish 6 106 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 6 106 506,
  modify 7 506 [ie 57 [2, 0, 0, 0, 0, 0, 0, 0, 70, 10, 0, 0, 3]], does "smf" (.pursues .movesTheSession [] []), modified 7 106])

/-- From one SMF of a set to another: every occasion of these rules. -/
def takeoverCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 1 101 501,
  report 901 101 [ie 39 [64]], goes "smf" "upf" (sessionMessage .sessionReportResponse 501 901 [causeIs 78, ie 178 [2, 10, 0, 0, 3]]), does "upf" (.serves .turnsToAnotherEntity [.smfDoesNotRespond] true),
  does "upf" (.serves .turnsToAnotherEntity [.errorFromTheSmf] true), does "upf" (.serves .turnsToAnotherEntity [.heartbeatFailed, .associationForEachSmf] true), does "upf" (.choosesAlternative ⟨true, true, true, .preferred⟩),
  does "upf" (.choosesAlternative ⟨false, false, true, .other⟩), does "upf" (.choosesAlternative ⟨true, false, false, .foundByTheName⟩),
  establish 2 102 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 2 102 502,
  report 3 0 [ie 39 [64], ie 57 [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1]], does "upf" (.pursues .towardsAnotherEntity [] [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1]), reported 3 502,
  establish 4 104 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 4 104 504,
  report 5 0 [ie 39 [64], ie 57 [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], ie 161 [2], ie 382 [1]], does "upf" (.pursues .sessionTurnedAway [] [2]), does "upf" (.pursues .sessionTurnedAway [] [2]), reported 5 504,
  establish 6 106 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 6 106 506,
  report 7 0 [ie 39 [1], group 83 [ie 56 [0, 1]], ie 57 [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1]], does "upf" (.pursues .sessionTurnedAway [] [1]), reported 7 506,
  does "smf" (.serves .takesTheSessionOver [.askedWithTheOldFseid] true), does "smf" (.serves .redirectsTheRequest [.sessionRequestOfTheUpf] true), does "smf" (.serves .forwardsTheRequest [.sessionRequestOfTheUpf] true),
  establish 8 108 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 8 108 508,
  report 9 108 [ie 39 [64]], goes "smf" "upf" (sessionMessage .sessionReportResponse 508 9 [ie 19 [1], ie 57 [2, 0, 0, 0, 0, 0, 0, 0, 70, 10, 0, 0, 3], ie 21 [1, 0, 0, 0, 9, 10, 0, 0, 3]]),
  does "smf" (.pursues .answersInstead [] [10, 0, 0, 3]), does "smf" (.pursues .answersInstead [] [10, 0, 0, 3]), does "upf" (.handles .sendsToTheNewTunnel [.newTunnelToTheSmf] true)])

/-- Restoration within a set of SMFs: every occasion of these rules. -/
def restorationCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [ie 291 [103, 49], group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]],
  does "upf" (.serves .startsTheSmfRestoration [.heartbeatFailed] true), does "upf" (.serves .movesItsSessions [.associationReleased, .anotherAssociationRemains] true),
  does "upf" (.serves .movesItsSessions [.failedPeerRemoved, .anotherAssociationRemains] true), does "upf" (.serves .removesTheAssociation [.associationForEachSmf, .peerFailed] true),
  does "smf" (.serves .updatesItsSetId [.movesToAnotherSet] true), does "upf" (.serves .keepsTheSessionsOfTheSmf [.newSetIdReceived] true), does "upf" (.serves .usesTheNewSetId [.newSetIdReceived] true),
  does "upf" (.serves .storesTheGroupId [.groupIdReceived] true), does "smf" (.serves .asksToMoveSessions [.byFqCsid] true), does "smf" (.serves .asksToMoveSessions [.byGroupId] true),
  does "smf" (.serves .asksToMoveSessions [.byCpAddress] true)])

/-- 5G VN groups and IPTV: every occasion of these rules. -/
def groupsCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], ie 23 [1, 0, 0, 1, 97]], ie 95 [0], ie 108 [0, 0, 0, 1]], group 1 [ie 56 [0, 2], group 2 [ie 20 [4], ie 22 [103]], ie 108 [0, 0, 0, 2]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [5], ie 22 [103]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  does "smf" (.pursues .groupMember [1, 2] [103]), established 1 101 501 [], establish 2 102 [group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [5]]]], established 2 102 502 [],
  does "smf" (.serves .forwardsGroupUnicast [.groupForwardingAnnounced] true), does "smf" (.serves .forwardsGroupBroadcast [.groupForwardingAnnounced] true),
  does "smf" (.serves .correlatesTheGroupSessions [.groupForwardingAnnounced, .overN19] true), does "smf" (.serves .givesTheMacAddresses [.groupForwardingAnnounced, .ethernetGroupUnicast] true),
  does "smf" (.serves .reliesOnMacLearning [.groupForwardingAnnounced, .ethernetGroupUnicast] true),
  establish 3 103 [group 1 [ie 56 [0, 1], group 2 [ie 20 [4], ie 142 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]],
  does "smf" (.pursues .learnsMacsOfTheGroup [1] []), established 3 103 503 [], does "smf" (.serves .usesTheGroupForAPin [.severalPegcs] true), does "smf" (.serves .switchesPinTrafficLocally [.pegcsOnOneUpf] true),
  does "smf" (.serves .forwardsPinTrafficOverN6 [.pinToTheDn] true),
  establish 4 104 [group 1 [ie 56 [0, 1], ie 29 [0, 0, 0, 5], group 2 [ie 20 [0], ie 21 [5], ie 23 [1, 0, 0, 1, 97]], ie 95 [0], ie 108 [0, 0, 0, 1]], group 1 [ie 56 [0, 2], ie 29 [0, 0, 0, 255], group 2 [ie 20 [0], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 2]], group 1 [ie 56 [0, 3], ie 29 [0, 0, 0, 5], group 2 [ie 20 [4]], ie 108 [0, 0, 0, 3]], group 1 [ie 56 [0, 4], ie 29 [0, 0, 0, 5], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 3]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [5]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [1]]], group 3 [ie 108 [0, 0, 0, 3], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 3, 10, 0, 1, 3]]]],
  does "smf" (.pursues .memberWithoutN6 [1, 2, 3, 4] []), established 4 104 504 [], does "upf" (.serves .handlesOtherTrafficInternally [.groupOfUesOnly] false),
  establish 5 105 [group 1 [ie 56 [0, 1], group 2 [ie 20 [4]], ie 108 [0, 0, 0, 1]], group 1 [ie 56 [0, 2], group 2 [ie 20 [1], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 2]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [1], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [5]]]],
  does "smf" (.pursues .groupLevelSession [] []), established 5 105 505 [], does "upf" (.serves .terminatesIgmpAndMld [.iptvSupported] true), does "upf" (.serves .actsAsAMulticastRouter [.iptvSupported] true),
  does "upf" (.serves .replicatesToTheMembers [.iptvSupported, .sessionJoined] true), does "upf" (.serves .notifiesJoinsAndLeaves [.iptvSupported, .joinReportsAsked] true),
  establish 6 106 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]], ie 95 [0], group 188 [ie 191 [2, 239, 0, 0, 1]], ie 108 [0, 0, 0, 1], ie 81 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [32, 0]], group 6 [ie 81 [0, 0, 0, 1], ie 62 [4], ie 37 [0, 64, 0]]],
  does "smf" (.pursues .multicastControl [1] [1, 1]), does "smf" (.pursues .multicastControl [1] [1, 1]), does "smf" (.pursues .multicastControl [1] [1, 1]), established 6 106 506 [],
  establish 7 107 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0]], ie 106 [109, 108, 100], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [64, 0]]], does "smf" (.pursues .multicastControl [1] [2, 0]),
  established 7 107 507 [],
  establish 8 108 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1], group 188 [ie 191 [8]]], ie 108 [0, 0, 0, 1], ie 109 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 7 [ie 109 [0, 0, 0, 1], ie 25 [0]]],
  does "smf" (.pursues .multicastDelivery [1] []), does "smf" (.pursues .multicastDelivery [1] []), established 8 108 508 [], does "upf" (.serves .addsTheSessionToTheTree [.joinAccepted] true),
  does "upf" (.serves .removesTheSessionFromTheTree [.leaveRequested] true),
  establish 9 109 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], ie 23 [1, 0, 0, 34, 112, 101, 114, 109, 105, 116, 32, 111, 117, 116, 32, 50, 32, 102, 114, 111, 109, 32, 97, 110, 121, 32, 116, 111, 32, 97, 115, 115, 105, 103, 110, 101, 100, 32]], ie 95 [0], group 188 [ie 191 [2, 239, 0, 0, 1]], ie 108 [0, 0, 0, 1], ie 81 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [32, 0]], group 6 [ie 81 [0, 0, 0, 1], ie 62 [4], ie 37 [0, 64, 0]]],
  established 9 109 509, report 10 109 [ie 39 [2], group 80 [ie 81 [0, 0, 0, 1], ie 104 [0, 0, 0, 0], ie 63 [0, 64, 0], group 189 [ie 191 [2, 239, 0, 0, 1], ie 192 [2, 10, 0, 0, 7]]]],
  does "upf" (.pursues .joinReport [1] [239, 0, 0, 1, 10, 0, 0, 7]), reported 10 509])

/-- Redundant transmission: every occasion of these rules. -/
def redundancyCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], group 255 [ie 21 [5], ie 22 [98]]], ie 95 [0], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 1], group 4 [ie 42 [1]]]],
  does "smf" (.pursues .redundantUplink [1] []), does "smf" (.pursues .redundantUplink [1] []), established 1 101 501 [],
  establish 2 102 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [130, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]], group 270 [ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2], ie 22 [98]]]],
  does "smf" (.pursues .redundantDownlink [1] [98]), established 2 102 502 [],
  establish 3 103 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [1]]]], established 3 103 503,
  modify 4 503 [group 9 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], group 255 [ie 21 [5]]]], group 10 [ie 108 [0, 0, 0, 1], ie 44 [2, 1]]], does "smf" (.pursues .redundantUplink [1] []), modified 4 103,
  establish 5 105 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], group 255 [ie 21 [5]]], ie 95 [0], ie 108 [0, 0, 0, 1]], group 1 [ie 56 [0, 2], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 2]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 1], group 4 [ie 42 [1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [130, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]], group 270 [ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  established 5 105 505, modify 6 505 [group 9 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], ie 255 []]], group 10 [ie 108 [0, 0, 0, 1], ie 44 [2, 0]], group 10 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], ie 270 []]],
  does "smf" (.pursues .redundancyEnds [1, 2] [1]), modified 6 105, does "upf" (.serves .freesTheSecondTunnel [.redundancyRemoved] true), does "upf" (.serves .stopsRedundancy [.redundancyRemoved] true),
  does "upf" (.makesARedundantCopy ⟨7, 7, [(84, [1]), (22, [97]), (30, [9])], [(84, [2])], [(84, [2]), (22, [97]), (30, [9])]⟩),
  does "smf" (.serves .selectsForRedundantTransport [.redundantTransportAnnounced, .sessionBeingEstablished] true)])

/-- Monitoring the delay of QoS flows: every occasion of these rules. -/
def delaysCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], ie 124 [5]], ie 95 [0], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [1]]], group 212 [ie 215 [1], group 242 [ie 124 [5], ie 243 [1], ie 244 [3], ie 245 [1, 0, 0, 0, 9], ie 64 [0, 0, 0, 9]]]],
  does "smf" (.pursues .delayMonitored [] [1, 3, 5]), established 1 101 501 [], does "smf" (.serves .asksForDelayMonitoring [.flowMonitoringAnnounced] true),
  establish 2 102 [group 212 [ie 215 [1], group 242 [ie 124 [5], ie 243 [1], ie 244 [2], ie 64 [0, 0, 0, 9]]]], established 2 102 502 [], does "upf" (.sendsAMonitoringPacket ⟨true, true, true, true, 5, [5], false⟩),
  does "upf" (.sendsAMonitoringPacket ⟨false, false, true, true, 5, [5], false⟩), does "upf" (.sendsAMonitoringPacket ⟨true, true, false, true, 5, [5], true⟩), does "upf" (.serves .measuresTheDelay [.monitoredUplinkPacket] true),
  does "upf" (.serves .reportsTheDelay [.delayBeyondItsThreshold, .eventReportingAsked] true), does "upf" (.serves .reportsTheDelay [.measurementPeriodOver, .periodicReportingAsked] true),
  does "upf" (.serves .reportsTheDelay [.monitoringStopped] true), does "upf" (.serves .reportsTheMissingDelay [.noTimeStampForAPeriod, .eventReportingAsked] true),
  does "upf" (.serves .reportsTheMissingDelay [.noTimeStampForAPeriod, .periodicReportingAsked] true), does "upf" (.serves .comparesWithTheNewLimits [.newMonitoringLimits] true),
  does "upf" (.serves .reportsADelayAgain [.waitingTimeOver] true),
  establish 3 103 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 3 103 503,
  report 4 103 [ie 39 [32], group 214 [ie 215 [1], group 247 [ie 124 [5], ie 248 [1, 0, 0, 0, 9], ie 156 [0, 0, 0, 1]], group 247 [ie 124 [6], ie 248 [1, 0, 0, 0, 9], ie 156 [0, 0, 0, 1]]]],
  does "upf" (.pursues .delayReported [] [1, 5, 6]), does "upf" (.pursues .delayReported [] [1, 5, 6]), reported 4 503])

/-- Monitoring the delay of GTP-U paths: every occasion of these rules. -/
def pathsCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "smf" (.serves .asksForPathMonitoring [.pathMonitoringKnown] true),
  goes "smf" "upf" (nodeMessage .associationUpdateRequest 1 [group 238 [ie 103 [10, 10, 0, 0, 9, 0, 1, 97], ie 237 [3], ie 30 [184, 252], ie 64 [0, 0, 0, 9], ie 234 [0, 0, 0, 5]]]),
  does "smf" (.pursues .pathsMonitored [1] [3, 184]), does "upf" (.serves .sendsEchoRequests [.pathMonitoringAsked] true), does "upf" (.serves .monitorsEveryMatchingPath [.pathsNamedByInterface] true),
  does "upf" (.serves .reportsThePathDelay [.immediateReportAsked] true), does "upf" (.serves .reportsThePathDelay [.pathPeriodOver] true), does "upf" (.serves .reportsThePathDelay [.pathThresholdExceeded, .firstPathReport] true),
  does "upf" (.serves .reportsThePathDelay [.pathThresholdExceeded, .pathWaitingTimeOver] true), does "upf" (.serves .reportsAThresholdAgain [.pathThresholdExceeded, .pathWaitingTimeOver] true),
  does "upf" (.computesAPathDelay ⟨100, 7, 57⟩),
  goes "upf" "smf" (nodeMessage .nodeReportRequest 2 [ie 60 [0, 10, 0, 0, 2], ie 101 [8], group 239 [ie 103 [2, 10, 0, 0, 9], ie 237 [2], ie 156 [0, 0, 0, 1], group 240 [ie 234 [0, 0, 0, 6]]]]),
  does "upf" (.pursues .pathDelayReported [] [2, 10, 0, 0, 9]),
  establish 3 103 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], ie 124 [5]], ie 95 [0], ie 108 [0, 0, 0, 1], group 271 [ie 103 [2, 10, 0, 0, 9]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [1]]], group 212 [ie 215 [1], group 242 [ie 124 [5], ie 243 [9], ie 244 [2], ie 64 [0, 0, 0, 9]]]],
  does "smf" (.pursues .delayMonitoredByPaths [1] [1, 5]), established 3 103 503 [],
  establish 4 104 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5], ie 124 [5]], ie 95 [0], ie 108 [0, 0, 0, 1], group 271 [ie 103 [2, 10, 0, 0, 9]]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [1]]]],
  does "smf" (.pursues .delayMonitoredByPaths [1] [0]), established 4 104 504 [], does "smf" (.serves .monitorsByPaths [.delayWanted] true), does "upf" (.addsAPathDelay ⟨12, 5, 17, true, none, none⟩),
  does "upf" (.addsAPathDelay ⟨17, 6, 23, false, some 40, some 63⟩)])

/-- 5GS bridges and routers: every occasion of these rules. -/
def bridgesCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [ie 194 [1]], established 1 101 501 [group 195 [ie 196 [0, 0, 0, 1], ie 198 [1, 0, 0, 0, 0, 0, 0, 0, 0]]], does "smf" (.serves .asksForLocalSwitching [.ueToUeTsc] true),
  establish 2 102 [ie 194 [1], ie 159 [3, 97, 98, 99], ie 257 [1], group 1 [ie 56 [0, 1], group 2 [ie 20 [1], ie 22 [97]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]],
  does "smf" (.pursues .timeSensitiveSession [] [1]), does "smf" (.pursues .timeSensitiveSession [] [1]), established 2 102 502 [group 195 [ie 196 [0, 0, 0, 1], ie 198 [1, 0, 0, 0, 0, 0, 0, 0, 0]]],
  establish 3 103 [ie 194 [2], group 1 [ie 56 [0, 1], group 2 [ie 20 [1], ie 22 [97]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]],
  does "smf" (.pursues .timeSensitiveSession [] [2]), established 3 103 503 [group 195 [ie 196 [0, 0, 0, 1], ie 198 [1, 0, 0, 0, 0, 0, 0, 0, 0]]], establish 4 104 [ie 194 [1]],
  established 4 104 504 [group 195 [ie 196 [0, 0, 0, 1], ie 198 [1, 0, 0, 0, 0, 0, 0, 0, 0]]], does "upf" (.serves .givesTheRouterId [.forADeterministicNetwork] true),
  does "upf" (.serves .usesConfiguredIdentities [.identitiesConfigured] true),
  establish 5 105 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1], ie 22 [97]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 5 105 505,
  modify 6 505 [group 199 [ie 202 [7], ie 197 [0, 0, 0, 1]], group 199 [ie 202 [7], ie 197 [0, 0, 0, 2]], group 199 [ie 266 [7]]], does "smf" (.pursues .managementTransferred [1, 2] [1]), modified 6 105,
  establish 7 107 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1], ie 22 [97]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 7 107 507,
  report 8 107 [ie 39 [16], group 201 [ie 202 [7], ie 197 [0, 0, 0, 1]]], does "upf" (.pursues .managementTransferred [1] [0]), reported 8 507, does "upf" (.serves .sendsManagementInformation [.fromTheSmf, .sessionOfTheNwTt] true),
  does "upf" (.serves .sendsManagementInformation [.fromTheUpf, .sessionOfTheNwTt, .noDirectReports] true),
  establish 9 109 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1], ie 22 [97]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 9 109 509,
  modify 10 509 [group 199 [group 295 [ie 296 [97, 98], ie 297 [99]]]], does "smf" (.pursues .directManagementReports [] [99]), modified 10 109,
  does "upf" (.serves .reportsEventsDirectly [.managementEvent, .directReportsAsked] true), does "upf" (.serves .reportsEventsToTheSmf [.managementEvent, .noDirectReports] true)])

/-- Clock drift: every occasion of these rules. -/
def clocksCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "smf" (.serves .asksForTheClockDrift [.timeFeatures] true), goes "smf" "upf" (nodeMessage .associationUpdateRequest 1 [group 203 [ie 204 [3], ie 206 [5], ie 207 [0, 0, 0, 0, 0, 0, 0, 100], ie 208 [0, 0, 0, 9]]]),
  does "upf" (.serves .measuresEveryTimeDomain [.noTimeDomainNamed] true), does "upf" (.serves .measuresTheConfiguredDomain [.configuredDomainAsked] true), does "upf" (.serves .reportsTheClockDrift [.driftBeyondItsThreshold] true),
  goes "upf" "smf" (nodeMessage .nodeReportRequest 2 [ie 60 [0, 10, 0, 0, 2], ie 101 [4], group 205 [ie 206 [5], ie 209 [0, 0, 0, 0, 0, 0, 0, 120]]]), does "upf" (.pursues .driftReported [] [5]),
  does "upf" (.fact .networkInstanceAvailable true), goes "upf" "smf" (nodeMessage .nodeReportRequest 900 [ie 60 [0, 10, 0, 0, 2], ie 101 [4], group 205 [ie 206 [5], ie 22 [97], ie 209 [0, 0, 0, 0, 0, 0, 0, 120]]]),
  does "upf" (.fact .networkInstanceAvailable false)])

/-- The TSN talker and listener of a UPF: every occasion of these rules. -/
def talkersCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "smf" (.serves .speaksWithTheTalker [.talkerAnnounced] true), establish 1 101 [ie 336 [7]], established 1 101 501 [ie 336 [8]], establish 2 102 [ie 336 [7]], established 2 102 502 [ie 336 [8]]])

/-- IPUPS between PLMNs: every occasion of these rules. -/
def bordersCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "upf" (.serves .appliesIpups [.overN9BetweenPlmns, .policyAsksForIpups] true),
  establish 1 101 [group 1 [ie 56 [0, 1], group 2 [ie 20 [0], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 1]], group 1 [ie 56 [0, 2], group 2 [ie 20 [1], ie 21 [5]], ie 95 [0], ie 108 [0, 0, 0, 2]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [1], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]], group 3 [ie 108 [0, 0, 0, 2], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2]]]],
  does "smf" (.pursues .trafficBetweenPlmns [1, 2] []), established 1 101 501 []])

/-- Downlink data delivery status and Reliable Data Service: every occasion of these rules. -/
def deliveryCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [4, 2]]], does "smf" (.pursues .deliveryStatus [1] [1]), established 1 101 501 [],
  establish 2 102 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [1, 4]]], does "smf" (.pursues .deliveryStatus [1] [4]), established 2 102 502 [],
  establish 3 103 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [4, 4]]], does "smf" (.pursues .deliveryStatus [1] [2]), established 3 103 503 [],
  establish 4 104 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [4, 2]]], established 4 104 504, report 5 104 [ie 39 [1], group 83 [ie 56 [0, 1], ie 260 [2]]],
  does "upf" (.pursues .statusReported [1] [2]), reported 5 504, establish 6 106 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [1, 4]]], established 6 106 506,
  report 7 106 [ie 39 [1], group 83 [ie 56 [0, 1]]], does "upf" (.pursues .statusReported [1] [0]), reported 7 506, does "smf" (.serves .usesReliableData [.unstructuredSession] true),
  does "smf" (.serves .usesReliableData [.nonIpConnection] true), does "smf" (.serves .asksForReliableData [.ueSaidReliableData, .reliableDataAnnounced] true),
  does "upf" (.serves .confirmsReliableData [.reliableDataAccepted] true), does "upf" (.serves .wrapsInReliableData [.reliableDataAccepted] true),
  does "smf" (.serves .tellsTheUeOfReliableData [.reliableDataAccepted, .reliableDataConfigured] true)])

/-- Pause of Charging in the user plane: every occasion of these rules. -/
def pausesCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "smf" (.serves .asksToSendThePause [.bothPause, .peersPause, .droppedThresholdGiven] true), does "smf" (.serves .asksToObeyThePause [.bothPause, .chargingUrr] true),
  does "upf" (.serves .sendsTheStartOfThePause [.droppedThresholdReached] true), does "upf" (.serves .stopsTheMeasurement [.obeysThePause, .pauseIndicated] true),
  does "upf" (.serves .stopsTheMeasurement [.obeysThePause, .sumpcReceived] true), does "upf" (.serves .stopsTheMeasurement [.obeysThePause, .updateWithInam, .ciamSet] true),
  does "upf" (.serves .resumesTheMeasurement [.obeysThePause, .rumucReceived] true), does "upf" (.serves .resumesTheMeasurement [.obeysThePause, .updateWithoutInam, .ciamSet] true),
  does "upf" (.serves .startsTheMeasurement [.urrCreated, .obeysThePause] true), does "upf" (.serves .startsTheMeasurement [.urrCreated] true), does "upf" (.serves .resumesTheMeasurement [.updateWithoutInam] true), does "upf" (.serves .resumesTheMeasurement [.updateWithoutMeasurement] true), does "upf" (.serves .startsTheMeasurement [.urrCreated, .obeysThePause, .ciamSet, .createdWithInam] false),
  does "upf" (.serves .startsTheMeasurement [.urrCreated, .obeysThePause, .sumpcReceived] false), does "upf" (.serves .followsTheInactiveFlag [.obeysThePause, .ciamCleared] false),
  does "smf" (.serves .instructsTheDroppedReport [.pauseOfChargingUsed] true), does "smf" (.serves .asksThePeerToPause [.pauseOfChargingUsed, .pauseStartsOrStops] true),
  does "smf" (.serves .setsTheMeasurement [.pauseOfChargingUsed, .pauseStartsOrStops] true)])

/-- L2TP: every occasion of these rules. -/
def l2tpCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 101 [group 277 [ie 284 [1]], group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]],
  goes "upf" "smf" (sessionMessage .sessionEstablishmentResponse 101 1 [ie 60 (nodeId 2), causeIs 82]),
  establish 2 102 [group 277 [ie 282 [1], ie 283 [2], ie 287 [5, 220], ie 284 [3], ie 278 [0]], group 276 [ie 280 [10, 0, 0, 5], ie 313 [9]]], does "smf" (.pursues .l2tpSession [] [11]), does "smf" (.pursues .l2tpSession [] [11]),
  established 2 102 502 [group 279 [ie 280 [10, 0, 0, 5]]], establish 3 103 [group 277 [ie 282 [1], ie 283 [2], ie 287 [5, 220], ie 284 [3], ie 278 [0]]], established 3 103 503 [group 279 [ie 280 [10, 0, 0, 5]]],
  establish 4 104 [group 277 [ie 282 [1], ie 283 [2], ie 287 [5, 220], ie 284 [3], ie 278 [0]]], established 4 104 504 [group 279 [ie 280 [10, 0, 0, 5], ie 285 [10, 0, 0, 6]]],
  does "smf" (.serves .asksForAnL2tpSession [.l2tpWanted] true), does "upf" (.serves .sharesTheL2tpTunnel [.sameInstanceAndParameters] true), does "upf" (.serves .actsAsTheLac [.l2tpUsed] true),
  does "upf" (.serves .setsUpTheL2tpSessionOnly [.existingL2tpTunnelTaken] true), does "upf" (.serves .setsUpTunnelAndSession [.noExistingL2tpTunnelTaken] true),
  does "upf" (.serves .forwardsThroughTheL2tpTunnel [.uplinkOfAnL2tpSession] true), does "upf" (.serves .releasesTheL2tpSession [.l2tpSessionDeleted] true), does "upf" (.serves .endsTheAffectedSessions [.lnsEndsTheSession] true),
  does "upf" (.serves .endsTheAffectedSessions [.lnsEndsTheTunnel] true), does "upf" (.serves .endsTheAffectedSessions [.lnsIsLost] true), does "upf" (.serves .releasesTheL2tpTunnel [.noL2tpSessionLeft] true),
  establish 5 105 [group 1 [ie 56 [0, 1], group 2 [ie 20 [1]], ie 108 [0, 0, 0, 1]], group 3 [ie 108 [0, 0, 0, 1], ie 44 [2, 0], group 4 [ie 42 [0], ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1]]]], established 5 105 505,
  report 6 105 [ie 39 [64], ie 161 [1], ie 19 [85]], does "upf" (.pursues .endedWithL2tp [] []), reported 6 505])

end FiveG.Pfcp
