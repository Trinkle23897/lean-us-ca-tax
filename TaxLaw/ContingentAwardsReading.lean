import TaxLaw.ParachuteExceptionsReading

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
def oneParachuteRows (s : ParachutePackage) (i : Nat) : List Finding :=
  let acc := parachuteAccount s
  let row := acc.bind (fun a => a.rows[i]?)
  let q := (s.awards[i]?).getD (contingentBonus 0)
  let c := s.change
  let ok := row.isSome
  let ordinary := row.any (fun p => p.payment.contingent && !p.asSecuritiesViolation)
  let violation := row.any (·.asSecuritiesViolation)
  let disputed := ok && q.violation.isSome
  let presumed := row.map (·.payment.presumed)
  let presumption := presumed.getD 0 != 0
  let sum := fun (f : ParachuteAccount → Rat) => fractionalAmount ((acc.filter (fun _ => ok)).map f)
  let one := fun (f : AllocatedParachute → Rat) => fractionalAmount (row.map f)
  let contract := q.contract
  [one (·.excess) ++ reviewIf (!ok)
     "Verify scope, DI, five-year and partial periods, payment amounts, overlapping violations, discount points and dates.",
   instructionIf ok "Compute excess separately for each payment to this payee.",
   one (·.qualified.nominal) ++ one (·.assignedBase) ++ one (·.excess),
   amountIf (ok && disqualified280G s.payee && q.form != .noncompensatory) (grossAward q),
   instructionIf ordinary "Contingent compensation under Q/A-22 to 26." ++
     instructionIf (ordinary && determinesVesting q && !presumption) "Count the acceleration and applicable lapse of service obligation.",
   instructionIf (ok && ownershipEvent280G c) "New majority by value or voting power." ++
     instructionIf (ok && controlEvent280G c) "Effective control changes.",
   instructionIf (ok && assetsEvent280G c) "Acquisition of at least a third of gross asset value.",
   sum (·.contingentPresent) ++ sum (fun t => 3*t.base) ++
     instructionIf (ok && acc.any (·.cliffReached)) "Aggregate present value reaches three times the base amount.",
   instructionIf ok "Remove exempt payments before comparing present values.",
   instructionIf disputed "Secretary bears the burden. For overlapping cases use the greater total excess in Q/A-37." ++
     instructionIf violation "Securities violation parachute. Include in base allocation independently of the threshold.",
   optionalAmount presumed,
   dateIf (presumption && recentAgreement contract.made c.day) contract.made,
   instructionIf (presumption && !recentAgreement contract.made c.day) "Presumption covers the significant amendment's increment.",
   instructionIf (ok && contract.presumptionRebuttedByClearEvidence) "Clear and convincing evidence rebuts the presumption.",
   sum (·.base),one (·.assignedBase),one (·.qualified.present),sum (·.aggregatePresent),
   instructionIf ordinary "Use only substantiated personal-service amounts. Apply Q/A-24,39 and 44 exceptions.",
   optionalAmount (row.map (·.qualified.futureExcluded)),
   optionalAmount (row.map (·.qualified.eligiblePast)),
   one (fun a => max 0 ((a.qualified.eligiblePast:Rat)-a.assignedBase))] ++
    approvalRows s q ok ++ payeeRows s q ok ++ emergencySeveranceRows c.day ok

def additionalTaxRows (s : ParachutePackage) (i : Nat) : List Finding :=
  let row := (parachuteAccount s).bind (fun a => a.rows[i]?)
  let now := row.any (fun a => exciseYear a == 2025)
  let wages := now && row.any (·.payment.award.asWages3401)
  [centsIf now ((row.map assessed4999Cents).getD 0) ++ reviewIf row.isNone "Verify the excess amount and tax year." ++
     instructionIf (row.any (·.payment.award.prepayExciseOnChange)) "Prepayment uses discounted excise under Q/A-11(c).",
   fractionalAmount (row.map (·.excess)) ++ countIf row.isSome ((row.map exciseYear).getD 0),
   centsIf wages ((row.map additionalWithholding).getD 0) ++
     instructionIf (wages && row.any (fun s => additionalWithholding s > 0))
       "Include extra withholding in Form W-2 box 2 and report code K in box 12.",
   instructionIf now "Apply subtitle F as for a subtitle A tax. An individual uses Schedule 2, line 17k."]
inductive ChangeOfControlQuestion where
  | excess280G (s : ParachutePackage) (index : Nat)
  | excise4999 (s : ParachutePackage) (index : Nat)
  | restriction243492 (s : ParachutePackage) (stateFactsReconciled : Bool)
  deriving Repr, FromJson, ToJson
def contingencyPlan : ChangeOfControlQuestion → Plan Effect
  | .excess280G s i => ⟨"US:280G",oneParachuteRows s i⟩
  | .excise4999 s i => ⟨"US:4999",additionalTaxRows s i⟩
  | .restriction243492 s done =>
    let result := if done then parachuteAccount s else none
    ⟨"24349.2",[fractionalAmount (result.map totalExcess280G) ++
      instructionIf result.isSome "Apply §280G to the employer's deduction in the applicable years." ++
      reviewIf result.isNone "Verify state exceptions, employer recognition and independent state facts."]⟩
abbrev controlAwardsRule := readPlan contingencyPlan
theorem controlAwards_cases (k : String) (q : ChangeOfControlQuestion) (v : Judgments Effect) :
    resolve (controlAwardsRule k) q = some v ↔ permits (controlAwardsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
