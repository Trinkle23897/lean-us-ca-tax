import TaxLaw.DeterminingExciseDeficiencies
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

inductive EstimatedMeasure where
  | distributedCigarettes | distributedWholesaleCents | alcoholSoldInState
  | harvestedTimber (immediateHarvestCentsPerUnit : Nat)
  | kWhSoldForConsumption | kWhPurchasedForInStateConsumption
  | accessLines | prepaidMobilePurchases | feeCents | fuelUsed
  | grossReceiptsCents | taxableUseSalesPriceCents
  | dieselRemoved | dieselEntered | dieselSold | dieselDelivered | dieselUsed
  | motorFuelRemoved | motorFuelEntered | motorFuelSold
  deriving Repr, DecidableEq, ToJson, FromJson
def estimateAuthority : EstimatedMeasure → String
  | .distributedCigarettes | .distributedWholesaleCents => "30221"
  | .alcoholSoldInState => "32291"
  | .harvestedTimber _ => "38421"
  | .kWhSoldForConsumption | .kWhPurchasedForInStateConsumption => "40081"
  | .accessLines | .prepaidMobilePurchases => "41080"
  | .feeCents => "46251" | .fuelUsed => "8801"
  | .grossReceiptsCents | .taxableUseSalesPriceCents => "6511"
  | .dieselRemoved | .dieselEntered | .dieselSold | .dieselDelivered | .dieselUsed => "60301"
  | .motorFuelRemoved | .motorFuelEntered | .motorFuelSold => "7660"
structure UnreportedMeasure where
  measure : EstimatedMeasure
  taxableQuantity : Nat
  rateNumerator : Nat
  rateDenominator : Nat
  deriving Repr, ToJson, FromJson
-- Use disjoint taxable measures for the missing period(s), and rates
-- in cents per unit. Sum exact fractions before rounding the assessment.
def addEstimatedCharge (src : String) (acc : Nat × Nat) (x : UnreportedMeasure) : Option (Nat × Nat) := do
  guard (estimateAuthority x.measure == src && x.rateDenominator > 0 &&
     (x.measure != .feeCents || x.rateNumerator == x.rateDenominator))
  let quantity := match x.measure with
    | .harvestedTimber value => x.taxableQuantity * value | _ => x.taxableQuantity
  let d := Nat.lcm acc.2 x.rateDenominator
  return (acc.1 * (d / acc.2) + quantity * x.rateNumerator * (d / x.rateDenominator), d)
def estimatedTax (src : String) (items : List UnreportedMeasure) (otherCents : Nat) : Option Nat := do
  guard (!items.isEmpty && (otherCents == 0 || src == "46251" || src == "6511"))
  let (n,d) ← items.foldlM (addEstimatedCharge src) (0,1)
  return (n + d/2) / d + otherCents

structure MissingReturnFacts where
  assessment : AgencyAssessment
  measures : List UnreportedMeasure
  otherRequiredCents : Nat
  conduct : FilingFailure
  noticeIncludesEstimateAndDetermination : Bool
  deriving Repr, ToJson, FromJson
def missingWhenRequired (src : String) (a : AgencyAssessment) :=
  let t := a.noticePeriod.period
  let cutoff := if src == "60301" || src == "7660" then t.statutoryDue else a.actionDay
  governingFamily src a && a.requiredToFile && t.statutoryDue.stamp < a.actionDay.stamp &&
    t.filed.all (fun filed => filed.valid && cutoff.stamp < filed.stamp)
def missingAlcoholAdjustments (q : MissingReturnFacts) (made : Bool) (basis : Nat) :=
  let a := q.assessment
  let t := a.noticePeriod.period
  let current := {a.ledger.current with periodEnding := t.periodEnding, liabilityExcludingPenaltiesCents := basis}
  let fault : AssessedConduct := ⟨made,basis,if made then q.conduct else .none,t.cause,.taxpayer⟩
  let penalties := Procedure.penaltyTen basis + faultAmount "32291" .neglect fault + faultAmount "32291" .failedReturn fault
  let ledger := {a.ledger with current, assessedPenaltiesCents := max penalties a.ledger.assessedPenaltiesCents}
  let n := a.noticePeriod.notice
  let served := q.noticeIncludesEstimateAndDetermination && (assessmentServiceDay "32271" n).isSome &&
    a.actionDay.stamp ≤ n.day.stamp
  deficiencyInterestClauses "32291" made current ++ offsetClauses "32291" made ledger ++
    faultTerms "32291" .neglect fault ++ faultTerms "32291" .failedReturn fault ++
    [clause made False (.instruction "Board must give written notice of both estimate and determination under §32271."),
     clause (made && served) False (.deadline n.day),
     clause (made && !served) False (.review "Confirm contents, taxpayer, and service under §32271.")]
def noReturnDetermination (src : String) (q : MissingReturnFacts) : Plan Effect :=
  let a := q.assessment
  let missing := missingWhenRequired src a
  let eligible := missing || (governingFamily src a && cessationPermits src a == some true)
  let principal := estimatedTax src q.measures q.otherRequiredCents
  let basis := principal.getD 0
  let ready := eligible && principal.isSome
  let periods := if src == "30221" || src == "8801" then "month" else "period"
  let additional := if src == "32291" then missingAlcoholAdjustments q (ready && a.made) basis else []
  ⟨src,[[clause missing False (.instruction (agencyName (deficiencyOffice src) ++
         " must estimate from available information and determine liability. One or more determinations for one or more missing " ++ periods ++ "s.")),
     clause ready False (.cents basis),
     clause missing False (.rate 1000 1),
     clause (ready && missing) False (.cents (Procedure.penaltyTen basis)),
     clause (eligible && principal.isNone) False (.review "Check the statutory taxable measures and rate denominators."),
     clause (governingFamily src a && !a.noticePeriod.period.filed.all California.Date.valid) False
       (.review "Check the filing date.")] ++ cessationClauses src a ++ additional]⟩
def missingExample (measure : EstimatedMeasure) : MissingReturnFacts :=
  let a := sampleAssessment (deficiencyOffice (estimateAuthority measure)) .taxpayer
  let t := {a.noticePeriod.period with filed := none}
  ⟨{a with noticePeriod := {a.noticePeriod with period := t}},[⟨measure,3750,1,1⟩],0,.neglected,true⟩
theorem compatible_estimate_measures :
    estimatedTax "38421" [⟨.harvestedTimber 510,10,5,100⟩] 0 = some 255 ∧
    estimatedTax "7660" [⟨.dieselEntered,150,1,1⟩] 0 = none ∧
    estimatedTax "6511" [⟨.grossReceiptsCents,8,1,16⟩,⟨.taxableUseSalesPriceCents,8,1,16⟩] 5 = some 6 ∧
    estimatedTax "46251" [⟨.feeCents,10,3,2⟩] 0 = none := by decide +kernel
theorem late_return_is_distinct :
    let a := sampleAssessment .board .motorFuelSupplier
    let late := {a with noticePeriod := {a.noticePeriod with
      period := {a.noticePeriod.period with filed := some ⟨2025,5,1⟩}}}
    missingWhenRequired "7660" late ∧ !missingWhenRequired "6511" late ∧
    !missingWhenRequired "7660" {late with supplier := false} := by decide +kernel
end TaxLaw.StateProcedureLaw
