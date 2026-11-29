import TaxLaw.TobaccoAssessment
namespace TaxLaw.HistoricalLevies
open SourceReading Procedure Merchants Lean
/-- P.L.119-21 §70436(d). Only 2025 retrospective tax liabilities
    for completed, externally classified events. No conduct authorized. -/
def amendingDay90 := California.Statute.plusDays 90 ⟨2025,7,4⟩
def quarterBegin (d : Date) : Date := ⟨d.year,(d.quarter-1)*3+1,1⟩
def amended (d : Date) := decide (amendingDay90.stamp < (quarterBegin d).stamp)
theorem day_ninety : amendingDay90 = ⟨2025,10,2⟩ := by decide +kernel
theorem year_unchanged (d : Date) (h : d.valid2025) : amended d = false := by
 have m := California.valid_quarter d h
 simp only [California.Date.valid2025,Bool.and_eq_true,beq_iff_eq] at h
 simp only [amended,day_ninety,quarterBegin,California.Date.stamp,decide_eq_false_iff_not]
 omega
theorem next_quarter : amended ⟨2026,1,1⟩ = true := by
 unfold amended; rw [day_ninety]; decide

structure Assessment where
  day : Date
  event5821 : Bool
  priorReducedClassification5845e : Bool
  established5852 : Bool
  established5853 : Bool
  established5854 : Bool
  count : Nat
  deriving Repr,ToJson,FromJson
def exempt (x : Assessment) :=
 x.established5852 || x.established5853 || (x.established5854 && !x.event5821)
def priorDollars (x : Assessment) :=
 if exempt x then 0 else
 x.count*(if x.priorReducedClassification5845e && !x.event5821 then 5 else 200)
theorem different_charges (x : Assessment) (t : x.event5821) (h : !exempt x) :
 priorDollars x = x.count*200 := by simp [priorDollars,t]; grind
structure HistoricalTax where
  enactmentPlus90 : Date
  amendmentApplies : Bool
  dollars : Nat
  deriving Repr,DecidableEq,ToJson

def liability (x : Assessment) : Except String HistoricalTax :=
 if x.day.valid2025 && !(amended x.day) then .ok ⟨amendingDay90,amended x.day,priorDollars x⟩
 else .error "Only the 2025 historical tax schedule is implemented."
def historical (r : Bool) : Assessment := ⟨⟨2025,12,31⟩,false,r,false,false,false,2⟩
def businessRelief (exclusiveUS approvedForPeriod : Bool) := exclusiveUS && approvedForPeriod
def industry (p : Nat × Bool × Nat × Bool × Bool) :=
 let (places,dealer,adjustedPriorGroupCents,exclusiveUS,approved) := p
 if businessRelief exclusiveUS approved then 0 else
 places*(if dealer || adjustedPriorGroupCents<50000000 then 500 else 1000)
/-- Payer clauses are unchanged. The tax amounts above use both the
    effective-date note and the prior edition, not the new printed rates. -/
def specialTax : Article "US:5801" :=
  ⟨onFacts industry⟩
def registry : Article "US:5802" :=
  ⟨onFacts (fun x : Bool × Bool =>
    let (withinCoveredBusiness,firstOrAnnualRegistrationDue) := x
    withinCoveredBusiness && firstOrAnnualRegistrationDue)⟩
def liableTransfer : Article "US:5811" :=
  ⟨direct (fun x : Assessment => !x.event5821 && !exempt x)
    (fun _ => "Transferor is the statutory payer under (b).")⟩
def liableEvent : Article "US:5821" :=
  ⟨direct (fun x : Assessment => x.event5821 && !exempt x)
    (fun _ => "Maker is the statutory payer under (b).")⟩
def federalWork : Article "US:5851" :=
  ⟨onFacts (fun x : Bool × Bool => businessRelief x.1 x.2)⟩
def generalExemption : Article "US:5852" :=
  ⟨onFacts (fun x : Bool × Bool =>
    let (settledCoveredCategory,requiredStatutoryApprovalConditionSatisfied) := x
    settledCoveredCategory && requiredStatutoryApprovalConditionSatisfied)⟩
def localExemption : Article "US:5853" :=
  ⟨onFacts (fun x : Bool × Bool =>
    let (settledCoveredCategory,requiredStatutoryApprovalConditionSatisfied) := x
    settledCoveredCategory && requiredStatutoryApprovalConditionSatisfied)⟩
def documentedExemption : Article "US:5854" :=
  ⟨direct (fun x : Assessment => x.established5854 && !x.event5821)
    (fun _ => (0 : Nat))⟩
end TaxLaw.HistoricalLevies
