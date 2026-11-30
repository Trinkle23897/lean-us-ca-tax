import TaxLaw.FederalQuarterFindings

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def payableTaxRows (q : FederalQuarter) : List Finding :=
  let y := q.scenario.year
  let valid := estimateBaseValid y.current
  let t := taxForEstimate y.current
  let net := Advance.amount (withCAMTRelief y.current) false
  let amount := amountIf valid
  let history := y.account.past
  let hasTest := y.account.threeYearTestsAndPaymentCreditDatesVerified && completePriorTests false history
  let components := t.regular11OrL+t.speciallyTreatedAs11+t.foreign881IfRequired
  [amountIf (valid && net < 500) 0,
   amount (Advance.amount t false),amount (components+t.amt55+t.beat59A+t.international887),
   amount components,amount t.amt55 ++ optionalAmount (q.account.map (·.corporateAMTExcluded)) ++
    instructionIf (q.account.any (fun a => a.corporateAMTExcluded > 0)) "Notice 2025-27 CAMT relief. Attach Form 2220.",
   amount t.beat59A,amount t.international887,amount t.creditsPartIV,
   amountIf (valid && t.foreign881IfRequired > 0) t.foreign881IfRequired,
   instructionIf (hasTest && Advance.large false history) "Testing income reached the $1 million threshold or allocated share.",
   instructionIf hasTest "Use three preceding taxable years for the company and its predecessors.",
   instructionIf (hasTest && history.predecessorOrOwnTests.any (fun i => i.2 < 1000000))
     "Use the controlled-group division under rules similar to §1561.",
   instructionIf hasTest "Disregard amounts carried in under §§172 and 1212(a)."]

def exemptAndSRows (q : FederalQuarter) : List Finding :=
  let y := q.scenario.year
  let charity := Advance.charity q.kind
  let s : Option STaxItems := match y.current with | .sCorp r => some r | _ => none
  let past := s.filter (fun _ => y.account.past.fullYearReturnFiled)
  let fixed := fun (i : STaxItems) => i.builtIn1374+i.recapture1371d2
  [instructionIf charity "Special treatment of exempt organization or foundation.",
   instructionIf charity "Treat as a corporation subject to §11.",
   amountIf charity (taxForEstimate y.current).speciallyTreatedAs11,
   instructionIf charity "Include unrelated business or net investment income as applicable.",
   optionalDate (q.ends.filter (fun _ => charity)) ++
    instructionIf charity "Annualize two months initially. The first option may be elected by installment. The second option is unavailable." ++
    dateIf (q.account.isSome && q.kind == .privateFoundation) (statutoryDay false q.kind 0),
   instructionIf s.isSome "Apply S corporation rules.",
   optionalAmount (s.map (fun i => fixed i+i.passive1375)),
   optionalAmount (s.map (·.builtIn1374)),optionalAmount (s.map (·.passive1375)),optionalAmount (s.map (·.recapture1371d2)),
   instructionIf s.isSome "Disregard the large-corporation limitation.",
   instructionIf past.isSome "Use the special preceding-return comparison.",
   optionalAmount (past.map (fun i => fixed i+i.prior1375)),
   optionalAmount (past.map fixed),optionalAmount (past.map (·.prior1375)),
   instructionIf past.isSome "The preceding full-year return may show zero liability.",
   optionalDate (q.ends.filter (fun _ => s.isSome)),
   instructionIf s.isSome "Include net recognized built-in gain or excess passive income when annualizing."]
def specialTimingRows (q : FederalQuarter) : List Finding :=
  let short := q.dated.any (fun d => d.completedMonths < 12)
  [optionalDate (q.dated.bind (fun y => y.nominal[q.index.val]?)) ++
     optionalDate (q.dated.map (·.endOfPenalty)),
   instructionIf short "Apply Treasury Regulation §1.6655-5." ++
     amountIf (short && q.dated.any (fun y => y.nominal.isEmpty)) 0 ++
     reviewIf (short && q.dated.any (fun y => !y.nominal.isEmpty))
       "Check short-year proration, expected early termination, any alternate method and the payment periods.",
   instructionIf true "The Secretary shall prescribe implementing regulations."]

inductive FederalAdvanceCase where
  | underpaid6655 (q : FederalPeriod)
  deriving Repr, FromJson, ToJson
def federalEstimateRiskPlan : FederalAdvanceCase → Plan Effect
  | .underpaid6655 x =>
    let q := summarizeQuarter x
    let adjustment := if q.account.isSome then application6655 x.year else none
    ⟨"US:6655",quarterlyPaymentFindings q ++ annualPaymentFindings q ++
      seasonalPaymentFindings q ++ annualOwnerFindings q ++ payableTaxRows q ++
      exemptAndSRows q ++ excessive6655Details adjustment ++ specialTimingRows q⟩
abbrev corporateFederalRiskRule := readPlan federalEstimateRiskPlan
theorem corporateFederalRisk_cases (k : String) (q : FederalAdvanceCase) (v : Judgments Effect) :
    resolve (corporateFederalRiskRule k) q = some v ↔ permits (corporateFederalRiskRule k) q v :=
  prescribed_effect _ _ _
def federalSecond (big : Bool) : FederalPeriod :=
  ⟨savedReturn 4000 (if big then 1000000 else 999999),.second,true,none⟩
def federalShortExample : FederalPeriod :=
  ⟨newFederalEstimate 6000,.third,true,some (earlyEnding 8 16)⟩
def charityYear (foundation : Bool) : FederalPeriod :=
  let status := EstimatedCompanyTax.exempt foundation 8000 (regularAnnualBase 0)
  ⟨{newFederalEstimate 0 with current := status},.first,true,none⟩
def passivePriorExample : FederalPeriod :=
  ⟨{savedReturn 0 1200000 with current := priorSZero},.second,true,none⟩
set_option maxRecDepth 100000 in
theorem federal_special_deadlines :
    ((summarizeQuarter (charityYear true)).report.map (·.statutory)) = some ⟨2025,5,15⟩ ∧
    ((summarizeQuarter (charityYear false)).report.map (·.statutory)) = some ⟨2025,4,15⟩ ∧
    (summarizeQuarter passivePriorExample).ends = some ⟨2026,3,15⟩ ∧
    spanRegular (summarizeQuarter federalShortExample) = some (72000,36) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
