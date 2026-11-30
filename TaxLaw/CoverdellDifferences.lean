import TaxLaw.EducationAccountConditions
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw

inductive CoverdellFlow where
  | draw (distribution : SchoolDraw)
  | ageBefore2002 (balance : Nat)
  | academyBefore2005 (coveredPayment certifiedAttendanceCost : Nat)
  | legacyDeathBenefit (injury contributedOn amountUnder530d5 : Nat)
  | other
  deriving Repr, ToJson, FromJson

structure EducationReport where
  year : Nat
  account : AccountMaintenance
  flow : CoverdellFlow
  deriving Repr, ToJson, FromJson

def planForEducation (x : EducationReport) : List Finding :=
  let a := management true x.account
  let q := a.exemptExceptForUnrelatedTaxSubjectToApplicableDisqualifications
  let d := match x.flow with | .draw z => if x.year == 2025 && q then educationDraw true z else none | _ => none
  let old := x.year ≥ 2003 && x.year < 2005
  let academy := match x.flow with | .academyBefore2005 p c => if old then some (min p c) else none | _ => none
  let qualifiedLegacy := match x.flow with
    | .legacyDeathBenefit injury deposit n =>
      if 20011007 ≤ injury && injury < 20080617 && injury ≤ deposit && deposit ≤ 20090617 &&
          deposit / 10000 == x.year then some n else none
    | _ => none
  [instructionIf q "Apply §530 to the qualifying account." ++
     amountIf (q && x.account.deathOr30BalanceMustBeDistributedAfterAnyExceptions) a.deemedDistributed,
   instructionIf q "Account-level exemption.",
   instructionIf q "Applies in Parts 10 and 11.",
   instructionIf q "Retain liability under §23731.",
   optionalAmount (match x.flow with | .ageBefore2002 b => if x.year < 2002 then some b else none | _ => none) ++
     instructionIf (x.year < 2002) "Pay remaining balance to beneficiary within 30 days of the thirtieth birthday.",
   optionalAmount (d.map (·.exemptEarnings)),
   optionalAmount (d.map (·.taxableEarnings)) ++ optionalAmount (d.map (·.capitalReturned)),
   optionalAmount (d.map (·.subjectToIncrease)),
   optionalAmount (d.map (·.additionalTax)) ++ ratioIf d.isSome 1 40,
   amountIf a.contributionReturnExemptFromIncrease a.attributableEarningsTaxedToContributorInContributionYear,
   instructionIf (x.year < 2005) "Apply pre-2005 amendments by taxable year.",
   optionalAmount academy,
   instructionIf old "2004 academy exception reaches 2003 and 2004.",
   instructionIf a.custodianIsTrustee "Custodian is trustee.",
   instructionIf a.concurrentCopyRequiredByFTB "Copy report to FTB at same time and in same manner.",
   optionalAmount qualifiedLegacy]

def schoolAccountReport (relief : Bool) : EducationReport :=
  ⟨2025,⟨true,true,true,false,0,false,false,0⟩,.draw (afterOtherPlans relief)⟩

theorem education_increase_follows_state_rate :
    ((educationDraw false (afterOtherPlans false)).map (·.additionalTax)) = some 200 ∧
    ((educationDraw true (afterOtherPlans false)).map (·.additionalTax)) = some 50 ∧
    ((educationDraw true (afterOtherPlans true)).map (·.taxableEarnings)) = some 2000 ∧
    ((educationDraw true (afterOtherPlans true)).map (·.additionalTax)) = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
