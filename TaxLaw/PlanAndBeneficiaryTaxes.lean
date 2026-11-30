import TaxLaw.AblePriorities
import TaxLaw.ScholarShare
import TaxLaw.AllocatedTuition
import TaxLaw.QualifiedTuition
import TaxLaw.CompanyBusinessTests
import TaxLaw.RetirementIncome

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
inductive SchoolTransaction where
  | draw (receipt : ExclusionLaw.Draw)
  | restoration (refund : ExclusionLaw.Refund529)
  | beneficiaryTransfer (rollover : ExclusionLaw.Rollover)
  | toRoth (school : Pension.School) (annualRoom : Nat)
  deriving Repr, ToJson, FromJson
structure CaliforniaTuitionPlan where
  issuer : ExclusionLaw.Plan529
  reporting : ExclusionLaw.PlanReporting
  transaction : SchoolTransaction
  deriving Repr, ToJson, FromJson
def accountDraw529 (ca : Bool) (x : CaliforniaTuitionPlan) : Option Savings.Charge := do
  guard (ExclusionLaw.recognizedPlan x.issuer)
  match x.transaction with
  | .toRoth s a =>
    let event := Savings.Transfer.roth s a
    guard (Savings.valid event && a ≤ 8000)
    return Savings.college ca event
  | .draw p => ExclusionLaw.chargeSchool ca p
  | _ => none
def ca529Changes (co applicable : Bool) (x : CaliforniaTuitionPlan) : List Finding :=
  let ok := applicable && ExclusionLaw.recognizedPlan x.issuer
  let r := accountDraw529 true x
  let school := ok && r.isSome && (x.transaction matches .draw _)
  let roth := ok && r.isSome && (x.transaction matches .toRoth _ _)
  let e : Savings.Expenses := match x.transaction with
    | .draw d => d.expensesNetOfOtherUses | _ => {}
  let k12 := school && e.k12Tuition+e.k12OtherNew > 0
  let restored := match x.transaction with | .restoration f => ExclusionLaw.restoredAmount f | _ => 0
  let transfer := match x.transaction with | .beneficiaryTransfer z => ExclusionLaw.transferred z | _ => 0
  let taxable := fun b => amountIf b ((r.map (·.taxableEarnings)).getD 0)
  let survives := fun b => instructionIf b "Taxable payment preserves the plan's exempt status."
  [amountIf school e.higherEducation ++ instructionIf school "Include qualifying technology uses under §529(e).",
   taxable school ++ instructionIf school "Apply amended distribution and account rules.",
   amountIf (ok && (x.transaction matches .restoration _)) restored,
   amountIf (ok && (x.transaction matches .beneficiaryTransfer _)) transfer,
   instructionIf k12 "Disregard TCJA special treatment of elementary and secondary tuition.",
   amountIf k12 0,taxable k12,survives k12] ++
  (if co then [] else [amountIf school e.registeredApprenticeship,
      amountIf school (min e.eligibleLoanThisPerson (10000-e.lifetimeLoanUsedForThisPerson))]) ++
  [instructionIf roth "No state exemption for federal §529(c)(3)(E) rollover.",
   taxable roth ++ amountIf (roth && !co) ((r.map (·.additionalTax)).getD 0),survives roth]
def generalTuitionPlan (co : Bool) (x : CaliforniaTuitionPlan) :=
  let ok := (ExclusionLaw.planTax true x.issuer).isSome
  let r := accountDraw529 true x
  let due := ExclusionLaw.planReport true x.reporting
  [optionalAmount (r.map (·.taxableEarnings)) ++ reviewIf (!ok) "Determine qualified tuition program status.",
   instructionIf ok "Program status determined under §529(a) with state substitutions.",
   instructionIf ok "Exempt under Parts 10 and 11.",instructionIf ok "Article 2 unrelated income remains subject to §23731.",
   instructionIf (ok && due) "Required report copied simultaneously to FTB." ++
      reviewIf (ok && !due) "Verify §529(d) reports and contemporaneous state copy."] ++ ca529Changes co true x
structure GoldenStateSchool where
  scholar : ExclusionLaw.ScholarAccount
  currentPlan : CaliforniaTuitionPlan
  deriving Repr, ToJson, FromJson
def scholarBenefitsRows (co : Bool) (s : GoldenStateSchool) : List Finding :=
  let x := s.scholar
  let checked := ExclusionLaw.earlierScholar x
  let old := checked.any (fun v => v matches .historical _ _ _ _ _)
  let modern := checked.isSome && x.year == 2025
  let current := accountDraw529 true s.currentPlan
  let d := x.distributionsIncludingFurnishedBenefits.sum
  let receipts := d-x.eligibleTransfersWithin60DaysToOtherFamilyBeneficiary1997
  let rule := instructionIf checked.isSome
  let p := fun v => amountIf old v
  [rule "Use Education Code §69980 terms." ++ reviewIf checked.isNone "Confirm agreement, year and aggregation.",
   rule "Beneficiary under subdivision (c).",rule "In-kind benefits included under subdivision (d).",
   rule "Participant under subdivision (h).",rule "Participation agreement under subdivision (i).",
   rule "ScholarShare trust under subdivision (f).",
   countIf old x.year,p x.participantUndistributedIncome,p x.contributionForBeneficiary,countIf old x.year,
   p receipts ++ instructionIf old "Amount subject to §72 return-of-capital calculation.",
   instructionIf old "Aggregate all accounts for the beneficiary.",p d,
   instructionIf old "Determine account values and investment at calendar year close.",
   amountIf (old && x.ownerOrEmployeeContributionYear == x.year) x.entityOrStateAgencyOwnerEmployeeOrDesignatedBenefit,
   p d,p x.eligibleTransfersWithin60DaysToOtherFamilyBeneficiary1997,
   amountIf (old && x.onlyDesignationChangedToFamily1997) 0,
   instructionIf (x.year ≥ 2002) "Apply §529(c) and (e) with state overrides." ++
     amountIf (modern && current.isSome) ((current.map (·.taxableEarnings)).getD 0)] ++
       (if co then [] else ca529Changes false modern s.currentPlan)
def rolledIntoIRA : CaliforniaTuitionPlan :=
  ⟨ExclusionLaw.stateEducation,⟨true,true,true,true⟩,.toRoth (Pension.transfer 3200) 7000⟩
def goldenPlan (y : Nat) : GoldenStateSchool := ⟨ExclusionLaw.earlierCollege y,rolledIntoIRA⟩
theorem state_tax_only_on_529_earnings :
    (accountDraw529 false rolledIntoIRA).map (·.taxableEarnings) = some 0 ∧
    (accountDraw529 true rolledIntoIRA).map (fun s => (s.taxableEarnings,s.additionalTax)) = some (3200,80) ∧
    ExclusionLaw.earlierScholar (goldenPlan 2001).scholar = some (.historical 1600 16000 3300 1000 false) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
