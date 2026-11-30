import TaxLaw.IssuerInstallmentLedger

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- 2025 calendar return. Amounts in dollars. Release covers one
-- effective date for the whole approved adjustment, including any
-- offset against another federal liability.
structure ReleasedEstimate where
  day : Date
  approvedAdjustment : Nat
  creditedAgainstOtherTax : Nat
  deriving Repr, FromJson, ToJson
structure QuickApplication where
  filed4466 : Date
  returnFiled : Date
  projected : Advance.TaxBase
  formVerifiedAndInformationComplete : Bool
  consolidatedPaymentsOrReturn : Bool
  groupConditionsVerified : Bool
  materialErrorUncorrectableIn45Days : Bool
  released : Option ReleasedEstimate
  deriving Repr, FromJson, ToJson
structure AdjustmentYear where
  paidIn2025 : Nat
  form : QuickApplication
  finalShown : Advance.TaxBase
  deriving Repr, FromJson, ToJson
def last4466 := Date.mk 2026 4 15
def adjustmentRequest (y : AdjustmentYear) : Advance.Quick :=
  let x := y.form
  let prediction := Advance.amount x.projected true
  let validTime := x.filed4466.valid && x.returnFiled.valid && 20251231 < x.filed4466.stamp &&
    x.filed4466.stamp ≤ last4466.stamp && x.filed4466.stamp < x.returnFiled.stamp
  let validForm := x.formVerifiedAndInformationComplete && (!x.consolidatedPaymentsOrReturn || x.groupConditionsVerified)
  let approved := x.released.map (·.approvedAdjustment)
  let credit := x.released.map (·.creditedAgainstOtherTax)
  ⟨validTime,validForm,y.paidIn2025,prediction,approved.getD (y.paidIn2025-prediction),
    x.materialErrorUncorrectableIn45Days,credit.getD 0,Advance.amount y.finalShown true,
    x.released.any (fun r => r.day.stamp < last4466.stamp)⟩
structure AdjustmentResult where
  requested : Nat
  qualifyingOverpayment : Bool
  mayDisallow : Bool
  limitedReviewBy : Option Date
  credited : Nat
  refunded : Nat
  excessive : Nat
  surchargeNumeratorOver36500 : Nat
  surchargeCents : Nat
  deriving DecidableEq, Repr, ToJson
def adjustedEstimates (y : AdjustmentYear) : Option AdjustmentResult := do
  let q := adjustmentRequest y
  let t := Advance.examine q
  let action := y.form.released
  guard (y.form.filed4466.valid && y.form.returnFiled.valid)
  guard (action.all (fun r => t.qualifiesByAmount && r.approvedAdjustment ≤ q.paid &&
    r.creditedAgainstOtherTax ≤ r.approvedAdjustment && r.day.valid && y.form.filed4466.stamp ≤ r.day.stamp))
  let limit := if Advance.canFile q then some (California.Statute.plusDays 45 y.form.filed4466) else none
  let credited := if action.isSome then t.creditIfAllowed else 0
  let refunded := if action.isSome then t.refundIfAllowed else 0
  let extra := t.excessiveIfAllowed
  let start := (action.map (·.day)).getD last4466
  let charge := costOfBalance false start last4466 (100*extra)
  return ⟨Advance.request q,t.qualifiesByAmount,Advance.canFile q && t.mayDisallowForErrors,limit,credited,refunded,
    extra,charge.numeratorOver36500,(charge.numeratorOver36500+18250)/36500⟩
def refund6425Details (y : AdjustmentYear) : List Finding :=
  let x := y.form
  let b := x.projected
  let q := adjustmentRequest y
  let r := adjustedEstimates y
  let eligible := Advance.canFile q
  let released := r.isSome && x.released.isSome
  let computed := fun n => amountIf eligible n
  [instructionIf eligible "Corporation may apply for adjustment. This application does not constitute a refund claim." ++
     reviewIf r.isNone "Check payment, filing and release records. Separate credit and refund dates require separate treatment.",
   instructionIf eligible "File a verified Form 4466 in the prescribed manner.",
   computed q.paid,computed q.predictedUnder6425c,computed (Advance.request q),
   instructionIf eligible "Supply all other required information.",
   optionalDate (r.bind (·.limitedReviewBy)) ++ instructionIf (r.any (·.mayDisallow)) "Material error permits disallowance.",
   optionalDate (r.bind (·.limitedReviewBy)) ++ amountIf released ((r.map (·.credited)).getD 0) ++
     amountIf released ((r.map (·.refunded)).getD 0),
   instructionIf (r.any (·.qualifyingOverpayment)) "At least $500 and 10% of the projected income tax.",
   optionalDate ((x.released.filter (fun _ => released)).map (·.day)) ++
     instructionIf released "Reduce estimated payments on release except in the ordinary §6655 calculation.",
   amountIf true q.finalUnder6425c,amountIf true q.predictedUnder6425c,
   amountIf true (b.regular11OrL+b.amt55+b.beat59A),
   amountIf true b.regular11OrL,amountIf true b.amt55,amountIf true b.beat59A,amountIf true b.creditsPartIV,
   computed (Advance.request q),computed q.paid,computed q.predictedUnder6425c,
   instructionIf (eligible && x.consolidatedPaymentsOrReturn) "Subject to the consolidated application regulations." ++
     reviewIf (x.consolidatedPaymentsOrReturn && !x.groupConditionsVerified) "Verify group, representative and separate-period payments."]
def excessive6655Details (y : Option AdjustmentYear) : List Finding :=
  let r := y.bind adjustedEstimates
  let released := r.filter (fun t => t.credited+t.refunded > 0)
  [centsIf released.isSome ((released.map (·.surchargeCents)).getD 0) ++
     reviewIf (y.isSome && r.isNone) "Check amount and effective date of the early adjustment.",
   optionalAmount (released.map (·.excessive)),
   optionalAmount (y.map (fun u => Advance.amount u.finalShown true)),
   optionalAmount (released.map (fun a => ((y.map (·.paidIn2025)).getD 0)-a.credited-a.refunded))]

inductive AdjustmentCase where
  | early6425 (x : AdjustmentYear)
  deriving Repr, FromJson, ToJson
def adjustmentDayPlan : AdjustmentCase → Plan Effect
  | .early6425 x => ⟨"US:6425",refund6425Details x⟩
abbrev companyEstimateRefundRule := readPlan adjustmentDayPlan
theorem companyEstimateRefund_cases (k : String) (q : AdjustmentCase) (v : Judgments Effect) :
    resolve (companyEstimateRefundRule k) q = some v ↔ permits (companyEstimateRefundRule k) q v :=
  prescribed_effect _ _ _

def regularAnnualBase (n : Nat) : Advance.TaxBase := ⟨n,0,0,0,0,0,0⟩
def release4466 (onCutoff : Bool) : AdjustmentYear :=
  let release := if onCutoff then last4466 else Date.mk 2026 3 16
  ⟨5500,⟨⟨2026,3,2⟩,⟨2026,4,15⟩,regularAnnualBase 5000,true,false,false,false,
     some ⟨release,500,120⟩⟩,regularAnnualBase 5300⟩
theorem early_surcharge_stops_on_fifteenth :
    (adjustedEstimates (release4466 false)).map (fun t => (t.credited,t.refunded,t.excessive,t.surchargeCents))
      = some (120,380,300,160) ∧
    (adjustedEstimates (release4466 true)).map (·.surchargeCents) = some 0 := by decide +kernel
theorem return_day_and_amount :
    let y := release4466 false
    let noAction := {y.form with released := none}
    (adjustedEstimates {y with form := {noAction with returnFiled := noAction.filed4466}}).map
      (·.qualifyingOverpayment) = some false ∧
    (adjustedEstimates {y with paidIn2025 := 5499,form := noAction}).map (·.qualifyingOverpayment) = some false ∧
    adjustedEstimates {y with paidIn2025 := 5499} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
