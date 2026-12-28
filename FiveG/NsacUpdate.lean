import FiveG.Http
import FiveG.Snssai
/-! 29.536: ACUpdateData, by which an NSACF is told new maximum numbers for a slice. -/
namespace FiveG.Nsac

/-- The slices that a request to update may speak of.
From: 29.536 6.1.6.2.13 -/
structure PlmnSlices where
  ofServingPlmn : List Snssai
  mappedInHomePlmn : List Snssai

/-- An ACUpdateData sent to an NSACF, before any check, and what became of it.
`slices` is known or not. `accepted`: the NSACF took the update with success. `usedMaxUes` and `usedMaxPdus`: the maximum numbers it then uses for the slice, `none` if it has none.
From: 29.536 6.1.6.2.13, 29.536 5.2.2.5.2
Also: ACUpdateData -/
structure AcUpdate where
  data : Json
  slices : Option PlmnSlices := none
  accepted : Bool := false
  usedMaxUes : Option Int := none
  usedMaxPdus : Option Int := none

def AcUpdate.snssai (u : AcUpdate) : Option Snssai :=
  match u.data.values "snssai" with | [v] => Snssai.ofJson v | _ => none

/-- The integer that an attribute carries, if it is there once and is an integer. -/
def AcUpdate.number (u : AcUpdate) (name : String) : Option Int :=
  match u.data.values name with | [v] => v.integer? | _ => none

/-- Requests of an exchange that carry an ACUpdateData: POST on .../slices/local-configs/update. -/
def updates (es : List Event) : List Http.Exchange :=
  (Http.exchanges es).filter fun x => x.request.method == "POST" && ["slices", "local-configs", "update"].isSuffixOf x.request.path

def slicesIn (data : List UInt8) : List Snssai := (((Json.read data).getD .null).items).filterMap Snssai.ofJson

/-- The slices of the two PLMNs, when the consumer or the NSACF noted both as JSON arrays of Snssai. -/
def slicesKnown (es : List Event) (x : Http.Exchange) : Option PlmnSlices :=
  let ns := (Http.notes es).filter fun n => n.node == x.client || n.node == x.server
  let own := Http.lastData ns "S-NSSAIs of the serving PLMN"
  let home := Http.lastData ns "mapped S-NSSAIs in the home PLMN"
  match own, home with | some a, some b => some ⟨slicesIn a, slicesIn b⟩ | _, _ => none

def readUpdates (es : List Event) : List (Nat × AcUpdate) :=
  (updates es).map fun x => (x.number, {data := x.request.json, slices := slicesKnown es x})

/-- The maximum number that the NSACF noted for this slice after an update and before the next one, as `{"snssai": ..., "max": ...}`. -/
def maximumNoted (es : List Event) (x : Http.Exchange) (slice : Option Snssai) (what : String) : Option Int :=
  let next := ((updates es).find? fun y => y.server == x.server && x.number < y.number).map (·.number)
  let mine := (Http.notes es).filterMap fun n =>
    if n.node == x.server && n.what == what && x.number < n.number && next.all (n.number < ·) then
      match Json.read n.data with
      | some j => match j.values "snssai", j.values "max" with
        | [s], [.integer m] => if slice.isSome && Snssai.ofJson s = slice then some m else none
        | _, _ => none
      | none => none
    else none
  mine.getLast?

/-- Updates answered by an NSACF whose capture tells the maximum numbers it uses. The response is judged. -/
def readResults (es : List Event) : List (Nat × AcUpdate) :=
  (updates es).filterMap fun x =>
    match x.answer with
    | some (m, r) =>
      if (Http.notes es).any fun n => n.node == x.server && (n.what == "maximum number of registered UEs" || n.what == "maximum number of PDU sessions") then
        let u : AcUpdate := {data := x.request.json, slices := slicesKnown es x, accepted := r.status == 204}
        some (m, {u with usedMaxUes := maximumNoted es x u.snssai "maximum number of registered UEs", usedMaxPdus := maximumNoted es x u.snssai "maximum number of PDU sessions"})
      else none
    | none => none

def slice1 : Json := .object [("sst", .integer 1), ("sd", .string "0000a1")]
/-- An update that respects every rule. -/
def fullUpdate : AcUpdate where
  data := .object [("snssai", slice1), ("maxUesNumber", .integer 100), ("maxPdusNumber", .integer 200)]
  slices := some ⟨[⟨1, some 0xa1⟩], []⟩
  accepted := true
  usedMaxUes := some 100
  usedMaxPdus := some 200

/-- snssai, M, 1, of type Snssai. -/
abbrev snssaiPresent : Rule AcUpdate where
  sources := [⟨"29.536", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands u := u.data.one "snssai" (fun v => (Snssai.ofJson v).isSome)
  respected := fullUpdate
  broken := {data := .object [("maxUesNumber", .integer 100)]}
  respected_ok := by decide
  broken_ok := by decide
def snssaiPresent.watch : Watch snssaiPresent where read := readUpdates

/-- The slice is one of the serving PLMN, or the mapped one in the home PLMN. -/
abbrev snssaiOfServingOrMapped : Rule AcUpdate where
  sources := [⟨"29.536", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["any"]
  applies u := u.slices.isSome ∧ u.snssai.isSome
  demands u := u.slices.any fun known => u.snssai.any fun s => known.ofServingPlmn.contains s || known.mappedInHomePlmn.contains s
  respected := fullUpdate
  broken := {fullUpdate with slices := some ⟨[⟨2, none⟩], [⟨3, none⟩]⟩}
  respected_ok := by decide
  broken_ok := by decide
def snssaiOfServingOrMapped.watch : Watch snssaiOfServingOrMapped where read := readUpdates

/-- maxUesNumber, 0..1, integer. -/
abbrev maxUesNumberType : Rule AcUpdate where
  sources := [⟨"29.536", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["any"]
  applies u := u.data.has "maxUesNumber"
  demands u := u.data.one "maxUesNumber" Json.isInteger
  respected := fullUpdate
  broken := {data := .object [("snssai", slice1), ("maxUesNumber", .string "100")]}
  respected_ok := by decide
  broken_ok := by decide
def maxUesNumberType.watch : Watch maxUesNumberType where read := readUpdates

/-- maxPdusNumber, 0..1, integer. -/
abbrev maxPdusNumberType : Rule AcUpdate where
  sources := [⟨"29.536", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["any"]
  applies u := u.data.has "maxPdusNumber"
  demands u := u.data.one "maxPdusNumber" Json.isInteger
  respected := fullUpdate
  broken := {data := .object [("snssai", slice1), ("maxPdusNumber", .integer 1), ("maxPdusNumber", .integer 2)]}
  respected_ok := by decide
  broken_ok := by decide
def maxPdusNumberType.watch : Watch maxPdusNumberType where read := readUpdates

/-- maxUesNumber is optional: it may be given. -/
abbrev mayGiveMaxUes : Rule AcUpdate where
  sources := [⟨"29.536", "6.1.6.2.13"⟩]
  strength := .may
  actors := ["any"]
  applies _ := True
  demands u := u.data.has "maxUesNumber"
  respected := fullUpdate
  broken := {data := .object [("snssai", slice1)]}
  respected_ok := by decide
  broken_ok := by decide
def mayGiveMaxUes.watch : Watch mayGiveMaxUes where read := readUpdates

/-- maxPdusNumber is optional: it may be given. -/
abbrev mayGiveMaxPdus : Rule AcUpdate where
  sources := [⟨"29.536", "6.1.6.2.13"⟩]
  strength := .may
  actors := ["any"]
  applies _ := True
  demands u := u.data.has "maxPdusNumber"
  respected := fullUpdate
  broken := {data := .object [("snssai", slice1)]}
  respected_ok := by decide
  broken_ok := by decide
def mayGiveMaxPdus.watch : Watch mayGiveMaxPdus where read := readUpdates

/-- The NSACF updates the maximum number of registered UEs of the slice to the number given.
That a refused update changes nothing asked for here comes from 5.2.2.5.2, step 2b. -/
abbrev updatesMaxUes : Rule AcUpdate where
  sources := [⟨"29.536", "6.1.6.2.13"⟩, ⟨"29.536", "5.2.2.5.2"⟩]
  strength := .must
  actors := ["NSACF"]
  applies u := u.accepted ∧ u.snssai.isSome ∧ (u.number "maxUesNumber").isSome
  demands u := u.usedMaxUes = u.number "maxUesNumber"
  respected := fullUpdate
  broken := {fullUpdate with usedMaxUes := some 50}
  respected_ok := by decide
  broken_ok := by decide
def updatesMaxUes.watch : Watch updatesMaxUes where read := readResults

/-- The same for the maximum number of PDU sessions. -/
abbrev updatesMaxPdus : Rule AcUpdate where
  sources := [⟨"29.536", "6.1.6.2.13"⟩, ⟨"29.536", "5.2.2.5.2"⟩]
  strength := .must
  actors := ["NSACF"]
  applies u := u.accepted ∧ u.snssai.isSome ∧ (u.number "maxPdusNumber").isSome
  demands u := u.usedMaxPdus = u.number "maxPdusNumber"
  respected := fullUpdate
  broken := {fullUpdate with usedMaxPdus := none}
  respected_ok := by decide
  broken_ok := by decide
def updatesMaxPdus.watch : Watch updatesMaxPdus where read := readResults

def updateScenario : List Event := [
  .inside 1 1 "nsacf" "S-NSSAIs of the serving PLMN" (ascii "[{\"sst\":1,\"sd\":\"0000A1\"}]"),
  .inside 2 2 "nsacf" "mapped S-NSSAIs in the home PLMN" (ascii "[]"),
  Http.write 3 "primary" "nsacf" "POST /nnsacf-nsac/v1/slices/local-configs/update HTTP/1.1\r\nHost: nsacf\r\nContent-Type: application/json"
    "{\"snssai\": {\"sst\": 1, \"sd\": \"0000a1\"}, \"maxUesNumber\": 100, \"maxPdusNumber\": 200}",
  .inside 4 4 "nsacf" "maximum number of registered UEs" (ascii "{\"snssai\":{\"sst\":1,\"sd\":\"0000a1\"},\"max\":100}"),
  .inside 5 5 "nsacf" "maximum number of PDU sessions" (ascii "{\"snssai\":{\"sst\":1,\"sd\":\"0000a1\"},\"max\":200}"),
  Http.write 6 "nsacf" "primary" "HTTP/1.1 204 No Content" ""]

def localNumberUpdate : Subject where
  title := "NSACF: update of the local maximum numbers of a slice"
  members := [⟨snssaiPresent.watch⟩, ⟨snssaiOfServingOrMapped.watch⟩, ⟨maxUesNumberType.watch⟩, ⟨maxPdusNumberType.watch⟩, ⟨mayGiveMaxUes.watch⟩, ⟨mayGiveMaxPdus.watch⟩,
    ⟨updatesMaxUes.watch⟩, ⟨updatesMaxPdus.watch⟩]
  scenario := updateScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nsac
