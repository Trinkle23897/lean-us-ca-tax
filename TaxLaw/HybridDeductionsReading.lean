import TaxLaw.RelatedHybridDeductions

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
def hybridMeasure (test : Bool) (v : Rat) := shareIf test v.num.toNat v.den
def allHybridCharges (h : HybridYear) := annualHybridDenial h true+annualHybridDenial h false
def deniedPaymentRows (h : HybridYear) (position : Nat) : List Finding :=
  let p := (h.payments[position]?).getD foreignRebate
  let ok := validHybridYear h && position < h.payments.length
  let covered := ok && payer267A h.payer && p.kind != .outside
  let year := h.period.ends
  let r := tentative267A year p
  let f := p.inclusion
  let amount := annualHybridDenial h true + annualHybridDenial h false
  let anyHybrid := match p.relation with
    | .instrument different property => (different || delayed267A year f) && !(property && p.kind == .royalty)
    | .repo _ | .imputedUSOnly => true
    | _ => false
  let foreign := foreignInclusion267A year p.amount f
  let small := relevant267A h < 50000
  let limitsSubpartF := match h.payer with | .cfc _ => p.purposeToLimitSubpartF | _ => false
  [hybridMeasure covered (denial267A h p) ++ hybridMeasure covered (includingCurrency267A h p) ++
     reviewIf (!ok) "Verify payer, related group, foreign treatment, dual inclusions and priorities.",
   instructionIf covered "Reg. §1.267A-1(b) specifies the exclusive grounds for denial.",
   amountIf covered p.amount ++ hybridMeasure covered r.disqualifiedHybrid,
   hybridMeasure covered (max 0 (p.amount-foreign-p.qualifyingPrincipalOffset)),
   amountIf covered f.offset,
   amountIf covered p.reductions.section951 ++ hybridMeasure covered (netUSInclusion267A p.reductions),
   instructionIf (covered && related954 p.party.connection) "Modified §954(d)(3) control. Treat payer as the CFC.",
   instructionIf (covered && anyHybrid) "Hybrid transaction. Test causal no-inclusion and the 36-month period." ++
     dateIf covered (ISO.afterMonths year 36),
   instructionIf (covered && p.transparentUS != p.transparentForeign) "Hybrid entity.",
   instructionIf (covered && p.transparentUS && !p.transparentForeign) "Transparent in the United States.",
   instructionIf (covered && !p.transparentUS && p.transparentForeign) "Transparent abroad.",
   hybridMeasure covered r.antiAvoidance ++ instructionIf covered "Apply before §§163(j),461(l),465 and 469." ++
     instructionIf (covered && !limitsSubpartF) "Determine earnings and profits independently of the disallowance." ++
     hybridMeasure (covered && limitsSubpartF) (denial267A h p) ++
     instructionIf (covered && limitsSubpartF) "For §952(c)(1) keep this denied payment in CFC earnings and profits.",
   hybridMeasure (covered && p.imported.isSome) r.imported ++
     instructionIf (covered && p.imported.any (·.factualPlan)) "Apply factually related offsets before other direct and indirect funding.",
   amountIf covered (h.dualIncomeIncludingQualifyingDividends-h.dualDeductionsExceptDisregarded) ++
     instructionIf covered "Reg. §1.267A-2 also tests deemed branch and branch mismatch payments.",
   instructionIf (covered && structuredParty p.party) "Designed mismatch with expected awareness and participation in its benefit.",
   instructionIf (covered && 4*f.specificRateBP ≤ 3*f.normalRateBP)
     "Rate reduction of at least 25%. Use the no-inclusion rules in Reg. §1.267A-3." ++ hybridMeasure covered foreign,
   instructionIf (covered && f.participationRelief)
     "Reg. §1.267A-3(a)(5) treats a type-specific offset of 90% or more as complete and up to 10% as none.",
   instructionIf (covered && f.multipleOrNoResidence) "Apply Reg. §1.267A-5(a)(21),(23) and test each specified recipient.",
   instructionIf covered "Apply the applicable statutory and regulatory exceptions.",
   instructionIf covered "Another country's inclusion alone does not offset every no-inclusion. Test the specific branch or U.S. inclusion exception.",
   hybridMeasure covered (relevant267A h) ++
     instructionIf (covered && small) "Below the related-party $50,000 minimum.",
   hybridMeasure ok amount ++ instructionIf (ok && h.payer == .domestic && amount > 0)
     "A filing corporation reports disallowed interest and royalties on Form 1120, Schedule K, question 21. Check §6038A reporting."]
inductive HybridTopic where
  | disallowed267A (h : HybridYear) (position : Nat)
  | state24428 (h : HybridYear)
  deriving Repr, FromJson, ToJson
def hybridDeductionPlan : HybridTopic → Plan Effect
  | .disallowed267A h i => ⟨"US:267A",deniedPaymentRows h i⟩
  | .state24428 h =>
    let active := validHybridYear h && h.stateTreatmentReconciled
    ⟨"24428",[hybridMeasure active (allHybridCharges h) ++
       instructionIf active "For 2025, SB 711 adopts §267A. Apply before any other state limitations." ++
       reviewIf (!active) "Check effective year, incorporation, U.S. inclusions and independent state exceptions."]⟩
abbrev hybridDeductionsRule := readPlan hybridDeductionPlan
theorem hybridDeductions_cases (k : String) (q : HybridTopic) (v : Judgments Effect) :
    resolve (hybridDeductionsRule k) q = some v ↔ permits (hybridDeductionsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
