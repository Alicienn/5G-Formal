import FiveG.CommonData.QosTypes

/-! The common data types about trace, minimization of drive tests and measurement of the quality of experience (29.571 5.6). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- Texts separated by hyphens, each of them as its test asks. -/
def isHyphenated (tests : List (String → Bool)) (s : String) : Bool := let l := cut '-' s; l.length == tests.length && (l.zip tests).all fun (a, f) => f a
def traceSimpleTypes : List (String × CommonForm) := [
  ("PhysCellId", .whole (some 0) (some 1007)), ("ArfcnValueNR", .whole (some 0) (some 3279165)), ("QoeReference", .such (isHyphenated [digitsIn 3 3, digitsIn 2 3, hexIn 6 6])),
  ("MdtAlignmentInfo", .such (isHyphenated [digitsIn 3 3, digitsIn 2 3, hexIn 6 6, hexIn 4 4]))]

/-- What a trace, an MDT job or a measurement of the experience is about. -/
def traceEnumerations : List CommonEnumeration := [
  ⟨"TraceDepth", "5.6.3.1", [("MINIMUM", "minimum"), ("MEDIUM", "medium"), ("MAXIMUM", "maximum"), ("MINIMUM_WO_VENDOR_EXTENSION", "minimum, without the extensions of vendors"),
    ("MEDIUM_WO_VENDOR_EXTENSION", "medium, without the extensions of vendors"), ("MAXIMUM_WO_VENDOR_EXTENSION", "maximum, without the extensions of vendors")]⟩,
  ⟨"JobType", "5.6.3.3", [("IMMEDIATE_MDT_ONLY", "immediate MDT"), ("LOGGED_MDT_ONLY", "logged MDT"), ("TRACE_ONLY", "trace"), ("IMMEDIATE_MDT_AND_TRACE", "immediate MDT and trace"),
    ("LOGGED_MBSFN_MDT", "logged MDT of MBSFN"), ("5GC_UE_LEVEL_MEASUREMENTS_ONLY", "measurements of the 5G core for a UE"),
    ("TRACE_AND_5GC_UE_LEVEL_MEASUREMENTS_ONLY", "trace, and measurements of the 5G core for a UE"), ("IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS", "immediate MDT, and measurements of the 5G core for a UE"),
    ("TRACE_IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS", "trace, immediate MDT, and measurements of the 5G core for a UE")]⟩,
  ⟨"ReportTypeMdt", "5.6.3.4", [("PERIODICAL", "at regular times"), ("EVENT_TRIGGED", "when an event comes")]⟩,
  ⟨"MeasurementLteForMdt", "5.6.3.5", [("M1", "M1"), ("M2", "M2"), ("M3", "M3"), ("M4_DL", "M4, downlink"), ("M4_UL", "M4, uplink"), ("M5_DL", "M5, downlink"), ("M5_UL", "M5, uplink"), ("M6_DL", "M6, downlink"),
    ("M6_UL", "M6, uplink"), ("M7_DL", "M7, downlink"), ("M7_UL", "M7, uplink"), ("M8", "M8"), ("M9", "M9")]⟩,
  ⟨"MeasurementNrForMdt", "5.6.3.6", [("M1", "M1"), ("M2", "M2"), ("M3", "M3"), ("M4_DL", "M4, downlink"), ("M4_UL", "M4, uplink"), ("M5_DL", "M5, downlink"), ("M5_UL", "M5, uplink"), ("M6_DL", "M6, downlink"),
    ("M6_UL", "M6, uplink"), ("M7_DL", "M7, downlink"), ("M7_UL", "M7, uplink"), ("M8", "M8"), ("M9", "M9")]⟩,
  ⟨"SensorMeasurement", "5.6.3.7", [("BAROMETRIC_PRESSURE", "air pressure"), ("UE_SPEED", "speed of the UE"), ("UE_ORIENTATION", "orientation of the UE")]⟩,
  ⟨"ReportingTrigger", "5.6.3.8", [("PERIODICAL", "at regular times"), ("EVENT_A2", "event A2"), ("EVENT_A2_PERIODIC", "at regular times after event A2"),
    ("ALL_RRM_EVENT_TRIGGERS", "every RRM event trigger that is configured, in LTE")]⟩,
  ⟨"EventForMdt", "5.6.3.11", [("OUT_OF_COVERAGE", "the UE is out of coverage"), ("A2_EVENT", "event A2")]⟩,
  ⟨"PositioningMethodMdt", "5.6.3.14", [("GNSS", "GNSS"), ("E_CELL_ID", "enhanced cell identity")]⟩,
  ⟨"QoeServiceType", "5.6.3.21", [("DASH", "streaming with DASH"), ("MTSI", "multimedia telephony over IMS"), ("VR", "virtual reality")]⟩,
  ⟨"AvailableRanVisibleQoeMetric", "5.6.3.22", [("APPLICATION_LAYER_BUFFER_LEVEL_LIST", "buffer levels of the application layer"), ("PLAYOUT_DELAY_FOR_MEDIA_STARTUP", "delay before the media starts to play")]⟩,
  ⟨"BluetoothRssi", "5.6.3.24", [("TRUE", "the UE has to measure the RSSI of Bluetooth")]⟩,
  ⟨"WlanRssi", "5.6.3.25", [("TRUE", "the UE has to measure the RSSI of WLAN")]⟩,
  ⟨"WlanRtt", "5.6.3.26", [("TRUE", "the UE has to measure the RTT of WLAN")]⟩]
/-- Times and counts of an MDT job, and the measurements of the 5G core. -/
def traceCountEnumerations : List CommonEnumeration := [
  ⟨"ReportIntervalMdt", "5.6.3.9", [("120", "120 milliseconds"), ("240", "240 milliseconds"), ("480", "480 milliseconds"), ("640", "640 milliseconds"), ("1024", "1024 milliseconds"), ("2048", "2048 milliseconds"),
    ("5120", "5120 milliseconds"), ("10240", "10240 milliseconds"), ("60000", "60000 milliseconds"), ("360000", "360000 milliseconds"), ("720000", "720000 milliseconds"), ("1800000", "1800000 milliseconds"),
    ("3600000", "3600000 milliseconds")]⟩,
  ⟨"ReportAmountMdt", "5.6.3.10", [("1", "1 report"), ("2", "2 reports"), ("4", "4 reports"), ("8", "8 reports"), ("16", "16 reports"), ("32", "32 reports"), ("64", "64 reports"), ("infinity", "no end")]⟩,
  ⟨"LoggingIntervalMdt", "5.6.3.12", [("128", "1280 milliseconds"), ("256", "2560 milliseconds"), ("512", "5120 milliseconds"), ("1024", "10240 milliseconds"), ("2048", "20480 milliseconds"),
    ("3072", "30720 milliseconds"), ("4096", "40960 milliseconds"), ("6144", "61440 milliseconds")]⟩,
  ⟨"LoggingDurationMdt", "5.6.3.13", [("600", "600 seconds"), ("1200", "1200 seconds"), ("2400", "2400 seconds"), ("3600", "3600 seconds"), ("5400", "5400 seconds"), ("7200", "7200 seconds")]⟩,
  ⟨"CollectionPeriodRmmLteMdt", "5.6.3.15", [("1024", "1024 milliseconds"), ("1280", "1280 milliseconds"), ("2048", "2048 milliseconds"), ("2560", "2560 milliseconds"), ("5120", "5120 milliseconds"),
    ("10240", "10240 milliseconds"), ("60000", "60000 milliseconds")]⟩,
  ⟨"MeasurementPeriodLteMdt", "5.6.3.16", [("1024", "1024 milliseconds"), ("1280", "1280 milliseconds"), ("2048", "2048 milliseconds"), ("2560", "2560 milliseconds"), ("5120", "5120 milliseconds"),
    ("10240", "10240 milliseconds"), ("60000", "60000 milliseconds")]⟩,
  ⟨"ReportIntervalNrMdt", "5.6.3.17", [("120", "120 milliseconds"), ("240", "240 milliseconds"), ("480", "480 milliseconds"), ("640", "640 milliseconds"), ("1024", "1024 milliseconds"), ("2048", "2048 milliseconds"),
    ("5120", "5120 milliseconds"), ("10240", "10240 milliseconds"), ("20480", "20480 milliseconds"), ("40960", "40960 milliseconds"), ("60000", "60000 milliseconds"), ("360000", "360000 milliseconds"),
    ("720000", "720000 milliseconds"), ("1800000", "1800000 milliseconds"), ("3600000", "3600000 milliseconds")]⟩,
  ⟨"LoggingIntervalNrMdt", "5.6.3.18", [("1280", "1280 milliseconds"), ("2560", "2560 milliseconds"), ("5120", "5120 milliseconds"), ("10240", "10240 milliseconds"), ("20480", "20480 milliseconds"),
    ("30720", "30720 milliseconds"), ("40960", "40960 milliseconds"), ("61440", "61440 milliseconds"), ("320", "320 milliseconds"), ("640", "640 milliseconds"), ("infinity", "infinite")]⟩,
  ⟨"CollectionPeriodRmmNrMdt", "5.6.3.19", [("1024", "1024 milliseconds"), ("2048", "2048 milliseconds"), ("5120", "5120 milliseconds"), ("10240", "10240 milliseconds"), ("60000", "60000 milliseconds")]⟩,
  ⟨"LoggingDurationNrMdt", "5.6.3.20", [("600", "600 seconds"), ("1200", "1200 seconds"), ("2400", "2400 seconds"), ("3600", "3600 seconds"), ("5400", "5400 seconds"), ("7200", "7200 seconds")]⟩,
  ⟨"MeasurementType", "5.6.3.23", [("GTP_DELAYDLPSAUPFUEMEAN_SNSSAI_QFI", "GTP.DelayDlPsaUpfUeMean.SNSSAI.QFI"), ("GTP_DELAYULPSAUPFUEMEANEXCD1_SNSSAI_QFI", "GTP.DelayUlPsaUpfUeMeanExcD1.SNSSAI.QFI"),
    ("GTP_DELAYDLPSAUPFUEMEANINCD1_SNSSAI_QFI", "GTP.DelayDlPsaUpfUeMeanIncD1.SNSSAI.QFI"), ("GTP_DELAYULPSAUPFNGRANMEAN_SNSSAI_QFI", "GTP.DelayUlPsaUpfNgranMean.SNSSAI.QFI"),
    ("GTP_DELAYDLPSAUPFNGRANMEAN_SNSSAI_QFI", "GTP.DelayDlPsaUpfNgranMean.SNSSAI.QFI"), ("GTP_RTTDELAYPSAUPFNGRANMEAN", "GTP.RttDelayPsaUpfNgranMean"),
    ("GTP_RTTDELAYPSAUPFNGRANMEAN_SNSSAI", "GTP.RttDelayPsaUpfNgranMean_SNSSAI"), ("GTP_RTTDELAYPSAUPFNGRANMEAN_QFI", "GTP.RttDelayPsaUpfNgranMean_QFI"),
    ("GTP_RTTDELAYPSAUPFNGRANMEAN_SNSSAI_QFI", "GTP.RttDelayPsaUpfNgranMean_SNSSAI_QFI")]⟩]

def nullableTraceTypes : List (String × String) := [("TraceDepthRm", "TraceDepth")]

def immediateJobs : List String := ["IMMEDIATE_MDT_ONLY", "IMMEDIATE_MDT_AND_TRACE"]
def immediateJobsOfTheCore : List String := immediateJobs ++ ["IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS", "TRACE_IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS"]
def loggedJobs : List String := ["LOGGED_MDT_ONLY", "LOGGED_MBSFN_MDT"]
/-- The values of a job type that each configuration may have. -/
def jobTypesOf : List (String × List String) := [("TraceData", ["TRACE_ONLY"]), ("MdtConfiguration", immediateJobsOfTheCore ++ loggedJobs),
  ("UeLevelMeasurementsConfiguration", ["5GC_UE_LEVEL_MEASUREMENTS_ONLY", "TRACE_AND_5GC_UE_LEVEL_MEASUREMENTS_ONLY", "IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS", "TRACE_IMMEDIATE_MDT_AND_5GC_UE_LEVEL_MEASUREMENTS"])]

def hexText : CommonForm := .such (hexIn 1 1000000)
/-- MCC and MNC without anything between them, a hyphen, and the six digits of the Trace ID. -/
def isTraceReference : String → Bool := isHyphenated [digitsIn 5 6, hexIn 6 6]
def perNetwork (name type says : String) : CommonAttribute := free name (.mapFrom (one "PlmnId as text") (one type)) says
def namedNetworks : CommonForm := .listFrom 1 (some 4) (one "MeasurementName")
def amountPer (name key : String) : CommonAttribute := free name (.mapFrom (one key) (one "ReportAmountMdt")) ("reports to make of each measurement, " ++ name)
/-- Where the presence of an attribute of `MdtConfiguration` depends on others, its condition is in `mdtNeeds`. The attribute that its table calls `reportAmountPerMeasurementNR` is `reportAmountPerMeasurementNr` in the OpenAPI description. -/
def traceTypes : List CommonType := [
  ⟨"TraceData", "5.6.4.1", [need "traceRef" (.such isTraceReference) "trace reference", need "traceDepth" (one "TraceDepth") "trace depth", need "neTypeList" hexText "types of network elements", need "eventList" hexText "events that start the trace",
    loose "collectionEntityIpv4Addr" (one "Ipv4Addr") "IPv4 address of the collection entity", loose "collectionEntityIpv6Addr" (one "Ipv6Addr") "IPv6 address of the collection entity",
    free "traceReportingConsumerUri" (one "Uri") "URI of the consumer of the reports", free "interfaceList" hexText "interfaces to trace", held "jobType" (one "JobType") "job type"],
    [.someOf ["collectionEntityIpv4Addr", "collectionEntityIpv6Addr"]]⟩,
  ⟨"MdtConfiguration", "5.6.4.2", [need "jobType" (one "JobType") "job type", loose "reportType" (one "ReportTypeMdt") "how logged MDT reports", free "areaScope" (one "AreaScope") "area where data are collected",
    loose "measurementLteList" (many "MeasurementLteForMdt") "measurements to collect in LTE", loose "measurementNrList" (many "MeasurementNrForMdt") "measurements to collect in NR",
    free "sensorMeasurementList" (many "SensorMeasurement") "sensor measurements to collect in NR", free "sensorMeasurementLteList" (many "SensorMeasurement") "sensor measurements to collect in LTE",
    loose "reportingTriggerList" (many "ReportingTrigger") "reporting triggers", loose "reportInterval" (one "ReportIntervalMdt") "time between the regular measurements in LTE",
    loose "reportIntervalNr" (one "ReportIntervalNrMdt") "time between the regular measurements in NR", loose "reportAmount" (one "ReportAmountMdt") "reports to make in all",
    amountPer "reportAmountPerMeasurementLte" "MeasurementLteForMdt", amountPer "reportAmountPerMeasurementNR" "MeasurementNrForMdt", amountPer "reportAmountPerMeasurementNr" "MeasurementNrForMdt",
    loose "eventThresholdRsrp" (.whole (some 0) (some 97)) "threshold of RSRP in LTE", loose "eventThresholdRsrpNr" (.whole (some 0) (some 127)) "threshold of RSRP in NR",
    loose "eventThresholdRsrq" (.whole (some 0) (some 34)) "threshold of RSRQ in LTE", loose "eventThresholdRsrqNr" (.whole (some 0) (some 127)) "threshold of RSRQ in NR",
    loose "eventList" (many "EventForMdt") "events that start a measurement", loose "loggingInterval" (one "LoggingIntervalMdt") "time between the entries of the log in LTE",
    loose "loggingIntervalNr" (one "LoggingIntervalNrMdt") "time between the entries of the log in NR", loose "loggingDuration" (one "LoggingDurationMdt") "how long logging is valid in LTE",
    loose "loggingDurationNr" (one "LoggingDurationNrMdt") "how long logging is valid in NR", free "positioningMethod" (one "PositioningMethodMdt") "positioning method to use",
    free "addPositioningMethodList" (many "PositioningMethodMdt") "other positioning methods to use", loose "collectionPeriodRmmLte" (one "CollectionPeriodRmmLteMdt") "collection period in LTE",
    loose "collectionPeriodRmmNr" (one "CollectionPeriodRmmNrMdt") "collection period in NR", loose "measurementPeriodLte" (one "MeasurementPeriodLteMdt") "period for volume and throughput in LTE",
    free "mdtAllowedPlmnIdList" (.listFrom 1 (some 16) (one "PlmnId")) "PLMNs where the UE may measure and report",
    { name := "mbsfnAreaList", form := .listFrom 1 (some 8) (one "MbsfnArea"), says := "MBSFN areas to log", optional := true, barred := [("the job is for LTE", false)] },
    free "interFreqTargetList" (.listFrom 1 (some 8) (one "InterFreqTargetInfo")) "other frequencies to log", free "mnOnlyInd" .flagValue "whether the job is for the master node alone", loose "eventThresholdSinrNr" (.whole (some 0) (some 127)) "threshold of SINR in NR",
    free "bluetoothMeasurementNr" (one "BluetoothMeasurement") "Bluetooth measurements to collect in NR", free "bluetoothMeasurementLte" (one "BluetoothMeasurement") "Bluetooth measurements to collect in LTE",
    free "wlanMeasurementNr" (one "WlanMeasurement") "WLAN measurements to collect in NR", free "wlanMeasurementLte" (one "WlanMeasurement") "WLAN measurements to collect in LTE",
    free "sliceAreaScope" (.listFrom 1 (some 16) (one "SliceScopePerPlmn")) "slices of the job"],
    [.onlyWith "reportAmountPerMeasurementLte" ["reportAmount"], .onlyWith "reportAmountPerMeasurementNR" ["reportAmount"], .onlyWith "reportAmountPerMeasurementNr" ["reportAmount"], .onlyWith "addPositioningMethodList" ["positioningMethod"],
      .shuts "jobType" loggedJobs ["positioningMethod"], .shuts "jobType" ("LOGGED_MDT_ONLY" :: immediateJobsOfTheCore) ["mbsfnAreaList"]]⟩,
  ⟨"AreaScope", "5.6.4.3", [free "eutraCellIdList" (many "EutraCellId") "E-UTRA cells of the collection", free "nrCellIdList" (many "NrCellId") "NR cells of the collection", free "tacList" (many "Tac") "tracking areas of the collection",
    perNetwork "tacInfoPerPlmn" "TacInfo" "tracking areas in each PLMN", perNetwork "cagInfoPerPlmn" "CagInfo" "CAGs in each PLMN", perNetwork "nidInfoPerPlmn" "NidInfo" "SNPNs in each PLMN",
    perNetwork "cellIdNidInfoPerPlmn" "CellIdNidInfo" "cells of SNPNs in each PLMN", perNetwork "tacNidInfoPerPlmn" "TacNidInfo" "tracking areas of SNPNs in each PLMN", free "cagList" (many "CagId") "CAGs of the collection"], []⟩,
  ⟨"TacInfo", "5.6.4.4", [need "tacList" (many "Tac") "tracking areas"], []⟩,
  ⟨"MbsfnArea", "5.6.4.5", [free "mbsfnAreaId" (.whole (some 0) (some 255)) "the MBSFN area", free "carrierFrequency" (.whole (some 0) (some 262143)) "carrier frequency"], []⟩,
  ⟨"InterFreqTargetInfo", "5.6.4.6", [need "dlCarrierFreq" (one "ArfcnValueNR") "downlink frequency to log", free "cellIdList" (.listFrom 1 (some 32) (one "PhysCellId")) "cells to log on this frequency"], []⟩,
  ⟨"QmcConfigInfo", "5.6.4.7", [need "qoeReference" (one "QoeReference") "QoE reference", free "serviceType" (one "QoeServiceType") "service to measure", free "sliceScope" (many "Snssai") "slices to measure",
    free "areaScope" (one "QmcAreaScope") "area where data are collected", free "qoeCollectionEntityAddress" (one "IpAddr") "address where the records go", free "qoeTarget" (one "QoeTarget") "the UE to measure",
    free "mdtAlignmentInfo" (one "MdtAlignmentInfo") "MDT measurements to align with", free "availableRanVisibleQoeMetrics" (many "AvailableRanVisibleQoeMetric") "metrics that the RAN can see",
    free "containerForAppLayerMeasConfig" (one "Bytes") "configuration of the measurements in the application layer", free "mbsCommunicationServiceType" (one "MbsServiceType") "kind of MBS service to measure"], []⟩,
  ⟨"QmcAreaScope", "5.6.4.8", [free "nrCellIdList" (many "NrCellId") "NR cells of the collection", free "tacList" (many "Tac") "tracking area codes of the collection", free "taiList" (many "Tai") "tracking areas of the collection",
    free "plmnList" (many "PlmnId") "PLMNs of the collection"], []⟩,
  ⟨"QoeTarget", "5.6.4.9", [free "supi" (one "Supi") "SUPI of the UE to measure", free "imsi" (one "Imsi") "IMSI of the UE to measure"], []⟩,
  ⟨"CagInfo", "5.6.4.10", [need "cagList" (many "CagId") "CAGs"], []⟩, ⟨"NidInfo", "5.6.4.11", [need "nidList" (many "Nid") "network identifiers"], []⟩,
  ⟨"UeLevelMeasurementsConfiguration", "5.6.4.12", [need "jobType" (one "JobType") "job type", need "ueLevelMeasurementsList" (many "MeasurementType") "measurements of the core to make",
    free "granularityPeriod" (one "DurationSec") "length of each recording session in seconds"], []⟩,
  ⟨"CellIdNidInfo", "5.6.4.13", [need "cellIdNidList" (many "CellIdNid") "NR cells of SNPNs"], []⟩, ⟨"CellIdNid", "5.6.4.14", [need "cellId" (one "NrCellId") "the NR cell", need "nid" (one "Nid") "its network"], []⟩,
  ⟨"TacNidInfo", "5.6.4.15", [need "tacNidList" (many "TacNid") "tracking areas of SNPNs"], []⟩, ⟨"TacNid", "5.6.4.16", [need "tac" (one "Tac") "the tracking area", need "nid" (one "Nid") "its network"], []⟩,
  ⟨"BluetoothMeasurement", "5.6.4.17", [held "measurementNameList" namedNetworks "names of the Bluetooth configurations", free "bluetoothRssi" (one "BluetoothRssi") "RSSI measurement of Bluetooth for M8"], []⟩,
  ⟨"WlanMeasurement", "5.6.4.18", [held "measurementNameList" namedNetworks "names of the WLAN configurations", free "wlanRssi" (one "WlanRssi") "RSSI measurement of WLAN for M8", free "wlanRtt" (one "WlanRtt") "RTT measurement of WLAN for M9"], []⟩,
  ⟨"MeasurementName", "5.6.4.19", [loose "bluetoothName" words "local name in Bluetooth", loose "wlanName" words "SSID of the WLAN"], []⟩,
  ⟨"SliceScopePerPlmn", "5.6.4.20", [need "plmn" (one "PlmnId") "PLMN where data are collected", need "sliceScope" (.listFrom 1 (some 1024) (one "Snssai")) "slices"], []⟩]

/-- When an attribute of an MDT configuration shall be there. `jobs`: the job types; `lists`: for each of these attributes, the value or one of the values of its list is among those given; `told`: circumstances that hold together.
From: 29.571 5.6.4.2 -/
structure MdtNeed where
  attributes : List String
  jobs : List String
  lists : List (String × List String) := []
  told : List String := []
def byEventA2 : List (String × List String) := [("reportingTriggerList", ["EVENT_A2", "EVENT_A2_PERIODIC"])]
def atRegularTimes : String × List String := ("reportingTriggerList", ["PERIODICAL"])
def measuredM4M5 : List String := ["M4_DL", "M4_UL", "M5_DL", "M5_UL"]
/-- Of the measurements that the UE makes, the text names only M1; whether another one is of this sort is told. -/
def ueMeasures (network : String) : String := "the UE makes a measurement listed for " ++ network
def mdtNeeds : List MdtNeed := [
  ⟨["reportType"], ["LOGGED_MDT_ONLY"], [], []⟩, ⟨["measurementLteList"], immediateJobs, [], []⟩, ⟨["measurementNrList"], immediateJobsOfTheCore, [], []⟩,
  ⟨["reportingTriggerList"], immediateJobsOfTheCore, [("measurementLteList", ["M1"])], []⟩, ⟨["reportingTriggerList"], immediateJobsOfTheCore, [("measurementNrList", ["M1"])], []⟩,
  ⟨["reportingTriggerList"], immediateJobsOfTheCore, [], [ueMeasures "LTE"]⟩, ⟨["reportingTriggerList"], immediateJobsOfTheCore, [], [ueMeasures "NR"]⟩,
  ⟨["reportInterval"], immediateJobs, [atRegularTimes, ("measurementLteList", ["M1"])], []⟩, ⟨["reportInterval"], immediateJobs, [atRegularTimes], [ueMeasures "LTE"]⟩,
  ⟨["reportIntervalNr", "reportAmount"], immediateJobsOfTheCore, [atRegularTimes, ("measurementNrList", ["M1"])], []⟩, ⟨["reportIntervalNr", "reportAmount"], immediateJobsOfTheCore, [atRegularTimes], [ueMeasures "NR"]⟩,
  ⟨["reportAmount"], immediateJobsOfTheCore, [atRegularTimes, ("measurementLteList", ["M1"])], []⟩, ⟨["reportAmount"], immediateJobsOfTheCore, [atRegularTimes], [ueMeasures "LTE"]⟩,
  ⟨["eventThresholdRsrp", "eventThresholdRsrq"], immediateJobs, byEventA2, ["the job is for LTE"]⟩, ⟨["eventThresholdRsrpNr", "eventThresholdRsrqNr"], immediateJobsOfTheCore, byEventA2, ["the job is for NR"]⟩,
  ⟨["eventThresholdSinrNr"], immediateJobs, byEventA2, ["the job is for NR"]⟩, ⟨["eventList"], ["LOGGED_MDT_ONLY"], [("reportType", ["EVENT_TRIGGED"])], []⟩,
  ⟨["loggingInterval"], loggedJobs, [], ["the job is for LTE"]⟩, ⟨["loggingIntervalNr"], loggedJobs, [], ["the job is for NR"]⟩, ⟨["loggingDuration", "loggingDurationNr"], loggedJobs, [], []⟩,
  ⟨["collectionPeriodRmmLte"], immediateJobs, [("measurementLteList", ["M2", "M3"])], []⟩, ⟨["collectionPeriodRmmNr"], immediateJobsOfTheCore, [("measurementNrList", measuredM4M5)], []⟩,
  ⟨["measurementPeriodLte"], immediateJobs, [("measurementLteList", measuredM4M5)], []⟩]

def traceMeanings : List CommonMeaning := flagOf "MdtConfiguration" "mnOnlyInd" "the configuration is for the master node alone" "the configuration is for the master node and the secondary node" ++
  [⟨"InterFreqTargetInfo", "cellIdList", "", "the UE logs every cell of the frequency"⟩]

end FiveG.CommonData
