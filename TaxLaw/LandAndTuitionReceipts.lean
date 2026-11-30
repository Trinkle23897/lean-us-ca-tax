import TaxLaw.ExemptionComponents
import TaxLaw.BondAndGrants
import TaxLaw.PreservedLand

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw

def conservationRows126 (x : Recovery.Land) : List EstimateLine :=
  let z := landRule x
  let pay := knownDollars (z.map (·.excluded))
  let ok := z.isSome && x.program != .other
  let share := baseLine ok x.portionMeetingBothDepartmentDeterminations
  let accepts := fun k => metTest (x.program==k)
  [pay ++ missingEstimate z.isNone "Check allocation to deductions and elected amounts.",
   accepts .ruralCleanWater,accepts .ruralAbandonedMine,accepts .waterBank,accepts .emergency,
   accepts .agricultural,accepts .resourceDevelopment,accepts .watershedDeemedSimilar,accepts .statePaymentsToIndividuals,
   pay,share,share,share,baseLine ok x.assignedToAllowedCurrentDeduction,
   baseLine (ok && x.electionTimelyIncludingExtensions) x.electedOut,metTest x.electionTimelyIncludingExtensions,
   knownDollars (z.map (·.preventsDeduction)),knownDollars (z.map (·.omitBasisIncrease))]

def saver136 (p : Recovery.Customer) : List EstimateLine :=
  let a := power136 p
  let home := metTest p.dwellingInstallReducesUseOrImprovesDemand
  [baseLine true a.excluded,baseLine true a.reduceBasis ++ taxLine (a.excluded>0) "No deduction or credit for excluded subsidy.",
   home,home,home,metTest p.sellerOfPowerOrGasToPurchaserOrIndirect,taxLine p.qualifyingFacility210PURPA "Outside exclusion."]

inductive StudentOfHolder where
  | holder | spouse | dependent151 | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure QualifiedBonds135 where
  year : Nat
  joint : Bool
  married7703 : Bool
  aggregateForEligibleIssues : Education.Bond
  who : StudentOfHolder
  costs : TuitionNet
  separate25A : Nat
  separate529or530 : Nat
  adjustedIncomeWithoutSpecifiedProvisions : Int
  deriving Repr, ToJson, FromJson

def educationalCosts (x : QualifiedBonds135) : TuitionNet :=
  {x.costs with
     payerSpouseOr151Dependent:=x.who != .other
     separateAmountUsedByAnyone25A529530:=x.separate25A+x.separate529or530}

def threshold135 (x : QualifiedBonds135) : Option Nat :=
  match x.year with
  | 2025 => some (Education.bounds (if x.joint then .mfj else .single)).1
  | 2026 => some (if x.joint then 152650 else 101800)
  | _ => none

def educationInterest135 (x : QualifiedBonds135) : Option (Nat × Nat) := do
  let low ← threshold135 x
  let expense ← bondExpenses (educationalCosts x)
  let b := x.aggregateForEligibleIssues
  if !b.birth.valid || !b.issue.valid || x.year<b.issue.year || b.unreportedInterest>b.proceeds then none
  else if !Education.eligible b || (x.married7703 && !x.joint) || b.proceeds==0 then return (0,1)
  else
    let width := if x.joint then 30000 else 15000
    let phase := width - (x.adjustedIncomeWithoutSpecifiedProvisions.toNat-low)
    return (b.unreportedInterest*min expense b.proceeds*phase, b.proceeds*width)

def savingsBondsRows (x : QualifiedBonds135) : List EstimateLine :=
  let b := x.aggregateForEligibleIssues
  let r := educationInterest135 x
  let ok := r.isSome
  let (top,denom) := r.getD (0,1)
  let c := educationalCosts x
  let exp := (bondExpenses c).getD 0
  let limit := (threshold135 x).getD 0
  let original := if x.joint then 60000 else 40000
  let (tuition,bar,deposit) := match c.purpose with
    | .tuition q hobby degree => (q,hobby && !degree,false)
    | .contribution k => (false,false,k) | .other => (false,false,false)
  let income := signedLine ok x.adjustedIncomeWithoutSpecifiedProvisions
  let amount := fractionLine ok top denom
  let qualifying := metTest (ok && Education.eligible b)
  let check := fun k => metTest (x.who==k)
  let cost := baseLine ok exp
  let remove := baseLine ok
  [amount ++ missingEstimate (!ok) "Check dates, assistance, proceeds and year.",
   metTest (ok && b.proceeds>exp),baseLine ok b.proceeds,cost,amount,rateAtRow (ok && exp<b.proceeds) exp b.proceeds,
   amount,baseLine ok limit,baseLine ok original,baseLine ok (limit-original),baseLine ok limit,
   qualifying,qualifying,metTest (b.issue.year≥1990),metTest (ok && (ISO.afterMonths b.birth 288).stamp<b.issue.stamp),
   metTest b.seriesEEorIAndPermittedOwner,cost,check .holder,check .spouse,check .dependent151,
   metTest tuition,taxLine bar "Hobby outside degree program.",
   fractionLine (ok && deposit) (denom*c.paidThisYear-top) denom,
   taxLine tuition "Use §529(e)(5).",income,taxLine ok "Omit §§135,85(c),137,221,911,931,933.",
   taxLine ok "Apply §§86,469,219 first.",cost,remove c.exempt117,remove c.designatedVeteransBenefits,
   remove (c.otherExemptAssistanceIncluding102-c.gifts102WithinOther),remove c.qualifiedPlanPaymentWaiverOrReimbursement,
   remove c.separateAmountUsedByAnyone25A529530,remove x.separate25A,remove x.separate529or530,
   taxLine (x.married7703 && !x.joint) "Joint return required.",taxLine ok "Records and regulations under (e)."]

def bondAtYear (y : Nat) : QualifiedBonds135 :=
  ⟨y,true,true,(Education.couple 160000).paid,.dependent151,sports true,2500,500,164250⟩

theorem study_year_and_credits :
    (educationInterest135 (bondAtYear 2025)).map (fun t => t.1/t.2)=some 300 ∧
    (educationInterest135 (bondAtYear 2026)).map (fun t => t.1/t.2)=some 368 := by decide

end TaxLaw.IncomeDeductionsLaw
