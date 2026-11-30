import TaxLaw.ExciseFilingAuthority
import TaxLaw.ExciseAbatement

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open ElectronicExcise (Untimely)

inductive Duty where
  | report | taxReturn | payment | installment | prepayment
  deriving Repr, DecidableEq, ToJson, FromJson

-- A payment under one of the enumerated provisions may itself be an
-- installment or a prepayment (§7657 expressly names §§7659.5–7659.6).
def reliefDuty (duties : List Duty) (item : Duty) :=
  duties.contains item || (duties.contains .payment && (item == .installment || item == .prepayment))

-- The person and the assessed charge fall in the period the proclamation
-- covers. The decision must also fall in the shorter grant window.
structure AssessedCharge where
  imposedUnder : String
  failedDuty : Duty
  completed : Option Date
  controllingDue : Date
  facts : Procedure.Cause
  foundDisasterCausedFailure : Bool
  emergency : Option Procedure.Emergency
  alternativeEfficientProcedureAccepted : Bool
  imposedCents : Nat
  agencyGrantedCents : Nat
  deriving Repr, ToJson, FromJson

def chargeLate (q : AssessedCharge) :=
  q.controllingDue.valid && q.completed.all (fun d => d.valid && q.controllingDue.stamp < d.stamp)
def disasterEmergency (q : AssessedCharge) : Procedure.Emergency :=
  let d := q.controllingDue
  let e := q.emergency.getD ⟨false,false,d,none,d,d,none⟩
  let valid := emergencyDates e && e.originalDue == d && e.issued.stamp ≤ d.stamp &&
    e.endedExclusive.all (fun (stop : Date) => d.stamp < stop.stamp)
  {e with coveredReportReturnOrPayment := e.coveredReportReturnOrPayment && valid}
def reliefRecord (duties : List Duty) (q : AssessedCharge) : Untimely :=
  ⟨q.imposedUnder,reliefDuty duties q.failedDuty && chargeLate q,q.facts,
    q.foundDisasterCausedFailure,disasterEmergency q,q.alternativeEfficientProcedureAccepted,
    q.imposedCents,q.agencyGrantedCents⟩
def exciseRelief (interest : Bool) (refs : List String) (duties : List Duty) (q : AssessedCharge) :=
  ElectronicExcise.abatement interest refs (reliefRecord duties q)
def exciseReliefRows (src : String) (interest : Bool) (refs : List String)
    (duties : List Duty) (q : AssessedCharge) : Plan Effect :=
  let effect := exciseRelief interest refs duties q
  let ordinary := effect.normalFinding
  let exceptional := effect.emergencyRoute
  let allowed := ordinary || exceptional
  let alt := !interest && q.alternativeEfficientProcedureAccepted
  let recipient := if src == "60209" || src == "32255" || src == "32256" then "board" else "department"
  let e := disasterEmergency q
  let limit := Procedure.months e.issued 12
  let stop := e.endedExclusive.getD limit
  let firstOutside := if stop.stamp < limit.stamp then stop else limit
  let common := [
    [clause ordinary False (Effect.instruction (if interest
         then "May relieve interest for the disaster-caused failure despite ordinary care and without willful neglect."
         else "May relieve the specified penalty for reasonable cause beyond control despite ordinary care and without willful neglect.")),
     clause allowed False (.cents effect.waivedCents),
     clause effect.covered False (.cents effect.stillDue),
     clause (effect.waivedCents != q.agencyGrantedCents) False (.review "Reconcile the amount granted with the assessed charge and either statutory basis.")],
    [clause (effect.covered && Procedure.filingOutstanding q.facts) (exceptional || alt)
       (.instruction ("File supporting facts under penalty of perjury with the " ++ recipient ++ "."))],
    directRow exceptional "May grant emergency relief in the proclaimed area even without a sworn statement.",
    [clause (q.emergency.isSome && emergencyDates e) False
       (.instruction ("The emergency grant window closes before " ++ toString firstOutside.stamp ++ ".")),
     clause (q.emergency.isSome && (!emergencyDates e || e.originalDue != q.controllingDue)) False
       (.review "Verify the original due date and dates of the proclamation, termination and decision.")]]
  let criteria := directRow true "Establish criteria for efficient resolution of relief requests."
  ⟨src,common ++ (if interest then [] else [criteria])⟩

def reliefExample (ref : String) : AssessedCharge :=
  let e := {Procedure.spring false with decision := ⟨2026,1,6⟩}
  ⟨ref,.payment,some ⟨2025,2,1⟩,e.originalDue,⟨false,false,false,true,false⟩,false,some e,false,1000,800⟩
theorem proclamation_clock_and_discretion :
    let e := reliefExample "7659.9"
    let later := e.emergency.map (fun p => {p with decision := ⟨2026,1,7⟩})
    let decideClaim := exciseRelief false ["7659.9","7660"] [.payment]
    (decideClaim e).waivedCents = 800 ∧ (decideClaim e).stillDue = 200 ∧
    (decideClaim {e with emergency := later}).waivedCents = 0 ∧
    (decideClaim {e with agencyGrantedCents := 0}).waivedCents = 0 ∧
    (decideClaim {e with imposedUnder := "7660"}).waivedCents = 800 ∧
    (exciseRelief false ["7659.5"] [.payment] {e with
      imposedUnder := "7659.5", failedDuty := .prepayment}).waivedCents = 800 := by decide +kernel
theorem disaster_and_reasonable_cause_differ :
    let e := {reliefExample "55050" with emergency := none, facts := ⟨true,true,false,true,true⟩}
    (exciseRelief false ["55050"] [.payment] e).normalFinding ∧
    (exciseRelief true ["55050"] [.payment] e).normalFinding = false ∧
    (exciseRelief false ["55050"] [.taxReturn] e).normalFinding = false := by decide +kernel
theorem relief_conserves_charge (interest : Bool) (refs : List String)
    (duties : List Duty) (q : AssessedCharge) :
    let a := exciseRelief interest refs duties q
    a.waivedCents + a.stillDue = q.imposedCents := by
  let w := exciseRelief interest refs duties q
  let amount := if w.normalFinding || w.emergencyRoute then min q.imposedCents q.agencyGrantedCents else 0
  change amount + (q.imposedCents-amount) = q.imposedCents
  dsimp only [amount]
  split <;> omega

-- The ordinary sales-tax route is mandatory. An inaccurate information
-- return has its own reference and can have been filed on time.
structure SalesCause where
  charge : AssessedCharge
  informationReturn645205 : Bool
  incorrectlyDisclosed : Bool
  deriving Repr, ToJson, FromJson
def inaccurate (q : SalesCause) :=
  q.charge.failedDuty == .taxReturn && q.informationReturn645205 && q.incorrectlyDisclosed &&
    q.charge.imposedUnder == "6591.3"
def salesReliefResult (refs : List String) (q : SalesCause) :=
  let basis := reliefRecord [.taxReturn,.payment] q.charge
  if inaccurate q then
    ElectronicExcise.abatement false ["6591.3"] {basis with failureCovered := true}
  else ElectronicExcise.abatement false refs basis
def salesCauseRows (src : String) (refs : List String) (q : SalesCause) : Plan Effect :=
  let w := salesReliefResult refs q
  let ordinary := w.normalFinding
  let amount := if ordinary then q.charge.imposedCents else w.waivedCents
  let e := disasterEmergency q.charge
  ⟨src,[
    [clause (ordinary && !inaccurate q) False (.instruction "Relieve the specified late return or payment penalty."),
     clause w.covered False (.cents amount),
     clause w.covered False (.cents (q.charge.imposedCents-amount))],
    directRow (ordinary && inaccurate q) "Relieve the §6591.3 inaccurate information penalty.",
    [clause (w.covered && Procedure.filingOutstanding q.charge.facts)
      (w.emergencyRoute || q.charge.alternativeEfficientProcedureAccepted)
      (.instruction "File the grounds with the department under penalty of perjury.")],
    directRow w.emergencyRoute "The department may relieve the penalty in the proclaimed area without a sworn statement.",
    directRow (q.charge.emergency.isSome && emergencyDates e && Procedure.window e)
      "Decision within the shorter of twelve months after issue and the emergency's duration.",
    directRow true "Establish criteria for efficient relief decisions."]⟩
def inaccurateExample : SalesCause :=
  let c := {reliefExample "6591.3" with
    failedDuty := .taxReturn
    completed := some ⟨2025,1,31⟩
    facts := ⟨true,true,false,true,true⟩
    emergency := none
    agencyGrantedCents := 0}
  ⟨c,true,true⟩
theorem timely_inaccurate_return :
    chargeLate inaccurateExample.charge = false ∧
    claimAt (decidePlan (salesCauseRows "6592" ["6452.05"] inaccurateExample)) 0 1 = some (.enacted (.cents 1000)) ∧
    (salesReliefResult ["6452.05"] {inaccurateExample with incorrectlyDisclosed := false}).covered = false :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
