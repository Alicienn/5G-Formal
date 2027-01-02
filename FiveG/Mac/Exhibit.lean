import FiveG.Mac.Sidelink

/-! Helpers for the later procedures of 38.321 clause 5 and for the sidelink: what several of them say in the same way, and a course of events made of the good examples of rules.

## A course made of examples

`exhibit n x` tells the situation `x` as a course of one UE, `"UE n"`: what is known first, then its cause (or the deed or fact that starts it), then what was done and omitted. The scenario of a subject puts side by side one UE for each of its rules. Every rule of the subject judges every UE, so an example that suits one rule and breaks another is refused. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- The course of one UE that goes through the situation. -/
def exhibit {k : String} (n : Nat) (x : Answer k) (how : Saying := .cause) : List Event :=
  story (1000 * n) ("UE " ++ toString n) ([(.fact, macEntity)] ++ x.m.facts.map (Prod.mk .fact) ++ [(.cause, { verb := "begins" })]
    ++ x.m.values.map (Prod.mk .deed) ++ x.m.timers.map (fun t => (.deed, starts t.1 t.2)) ++ (if x.m.ongoing then [(.deed, initiates x.m.raCell)] else [])
    ++ (if how == .cause then [] else [(.cause, x.cause)]) ++ [(how, x.act)] ++ x.did.map (Prod.mk .deed) ++ x.omitted.map (Prod.mk .omission))

/-! ## Words -/

/-- A MAC PDU that includes this MAC CE is transmitted. `about`: what the MAC CE speaks of. -/
def sendsCe (ce : String) (about : String := "") : Act := { verb := "transmits a MAC PDU with the MAC CE", name := ce, about }
/-- The cause is the sending of this MAC CE. -/
def ceSent (ce : String) (s : Step) : Bool := causeIs "transmits a MAC PDU with the MAC CE" s && s.act.name == ce
/-- An SR triggered for a MAC CE or a procedure that has no code of its own among those of 5.4.4. -/
def triggersSrFor (kind : String) (about : String := "") : Act := { verb := "triggers", name := srWord, about := srFor kind about }
/-- UL-SCH resources for a new transmission are there, or none is. -/
def isUlOpportunity (s : Step) : Bool := causeIs "receives uplink transmission information for a new transmission" s || causeIs noResources.verb s
/-- The resources of this opportunity can take the MAC CE with its subheader, as a result of logical channel prioritization. -/
def roomFor {k : String} (x : Answer k) (ce : String) : Bool := x.act.verb != noResources.verb && x.m.is (fits ce)
/-- A new transmission on a grant for the C-RNTI, on this cell. -/
def newTxOn (c : String) : Act := txInfo cRnti c (c ++ " HARQ 0") 1 14 0 false (-1) (-1) (-1) 100
/-- What a reconfiguration by upper layers changes: `reconfigured parameter about`. -/
def reconfigured (parameter : String) (about : String := "") : Act := fromUpper (parameter ++ " reconfigured") about
/-- The things about which this fact holds. -/
def aboutsWith (m : Memory) (name value : String) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == name && f.value == value).map (·.about)
/-- The step is a deed or an omission with this verb. -/
def saidDeed (verb : String) (s : Step) : Bool := (s.saying == .deed || s.saying == .omission) && s.act.verb == verb

end FiveG.Mac
