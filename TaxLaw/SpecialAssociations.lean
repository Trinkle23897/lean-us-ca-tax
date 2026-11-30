import TaxLaw.ExemptFiling
import TaxLaw.DividendHolding

namespace TaxLaw.TaxExempt
open SourceReading Lean

inductive Residential where
  | condo | homes | timeshare | cooperativeOnly
  deriving Repr, ToJson, FromJson, DecidableEq

structure Association where
  kind : Residential
  associationPurposeAndNoForbiddenInurement : Bool
  residentialUseRequirementMet : Bool
  qualifyingDues : Nat
  otherGross : Nat
  qualifiedExpenditures : Nat
  otherExpenditures : Nat
  deductionsUS : Nat
  deductionsCA : Nat
  unspentDuesTrustRequirementMet : Bool
  federalAnnualElection : Bool
  stateDetermination : Bool
  assessedCommonFactsNoAdjustments : Bool
  deriving Repr, ToJson, FromJson

def income60 (a : Association) : Bool :=
  100*a.qualifyingDues ≥ 60*(a.qualifyingDues+a.otherGross)
def expense90 (a : Association) : Bool :=
  100*a.qualifiedExpenditures ≥ 90*(a.qualifiedExpenditures+a.otherExpenditures)
def meetsHOA (ca : Bool) (a : Association) :=
  a.associationPurposeAndNoForbiddenInurement && a.residentialUseRequirementMet &&
    income60 a && expense90 a &&
    (if ca then a.unspentDuesTrustRequirementMet && a.stateDetermination
     else a.federalAnnualElection && a.kind != .cooperativeOnly)

structure Assessment where
  includedGross : Nat
  taxable : Nat
  rateBP : Nat
  regular : Nat
  incomeReturn : Bool
  deriving Repr, ToJson, DecidableEq

def specific (gross connected : Nat) := gross-connected-100
def assessed (rate gross deductions : Nat) (file : Bool) : Assessment :=
  let taxable := specific gross deductions
  ⟨gross,taxable,rate,DRD.ratio rate 10000 taxable,file⟩

def hoa (ca : Bool) (a : Association) :=
  assessed (if ca then 884 else if a.kind == .timeshare then 3200 else 3000)
    a.otherGross (if ca then a.deductionsCA else a.deductionsUS) (!ca || a.otherGross > 100)

def section528 : Article "US:528" := ⟨direct (meetsHOA false) (hoa false)⟩
def associationTax : Article "CA:23701t" := ⟨direct (meetsHOA true) (hoa true)⟩

structure SpecialTax where
  federal : Option Assessment
  california : Option Assessment
  bothRegular : Option Nat
  deriving Repr, ToJson, DecidableEq
def bothSpecial (u c : Option Assessment) : SpecialTax :=
  ⟨u,c,do let f ← u; let s ← c; return f.regular+s.regular⟩

def assessmentHOA (a : Association) : Except String SpecialTax := do
  if !a.assessedCommonFactsNoAdjustments || a.qualifyingDues+a.otherGross == 0 ||
     a.qualifiedExpenditures+a.otherExpenditures == 0 then
    throw "Verify qualifying property, member receipts, expenditure split, permissible connected costs and no additional taxes. Nonempty years only."
  return bothSpecial (if meetsHOA false a then some (hoa false a) else none)
    (if meetsHOA true a then some (hoa true a) else none)

theorem outside_not_zero (f : Option Assessment) :
    (bothSpecial f none).bothRegular = none ∧ (bothSpecial none f).bothRegular = none := by
  cases f <;> simp [bothSpecial]
theorem independent_hoa_tests (a : Association) :
    (meetsHOA true a → a.unspentDuesTrustRequirementMet) ∧
    (meetsHOA false a → a.federalAnnualElection) := by simp [meetsHOA]; grind

def dues (gross := 40000) (funded := true) (time := false) : Association :=
  ⟨if time then .timeshare else .homes,true,true,60000,gross,54000,6000,5900,5900,funded,true,true,true⟩

theorem hoa_boundaries :
    meetsHOA true (dues 40000) ∧ meetsHOA false (dues 40000 false) ∧
    !meetsHOA true (dues 40000 false) ∧ !meetsHOA false (dues 40001) ∧
    !meetsHOA true {dues 40000 with otherExpenditures := 6001} ∧
    (hoa true (dues 40000)).regular = 3006 ∧
    (hoa false (dues 40000 true true)).regular = 10880 := by decide +kernel

structure Committee where
  exemptOrganizationOrNewsletterFund : Bool
  caStatus : Bool
  anticipates25000Gross : Bool
  stateOrLocalCandidateOrPartyCommitteeOrFECA : Bool
  fullYearNoticed : Bool
  segregatedContributionsAndQualifyingReceipts : Nat
  segregatedQualifyingBingoNotCAFundraising : Nat
  otherIncome : Nat
  connectedUS : Nat
  additionalConnectedIfFailure : Nat
  connectedCA : Nat
  noPartialNoticeOrOtherTaxes : Bool
  -- Older political-committee requests omit this JSON key.
  newsletter? : Option Bool := none
  deriving Repr, ToJson, FromJson

def noticeFailure (x : Committee) :=
  x.anticipates25000Gross && !x.stateOrLocalCandidateOrPartyCommitteeOrFECA && !x.fullYearNoticed
def fundAllowance (ca newsletter : Bool) := if !ca && newsletter then 0 else 100
def politicalAssessment (ca newsletter : Bool) (gross expense : Nat) : Assessment :=
  let taxable := gross-expense-fundAllowance ca newsletter
  let rate := if ca then 884 else 2100
  ⟨gross,taxable,rate,DRD.ratio rate 10000 taxable,taxable>0⟩
def committeeTax (ca : Bool) (x : Committee) :=
  let missed := !ca && noticeFailure x
  let gross := x.otherIncome + (if ca || missed then x.segregatedQualifyingBingoNotCAFundraising else 0) +
    (if missed then x.segregatedContributionsAndQualifyingReceipts else 0)
  let expense := if ca then x.connectedCA else
    x.connectedUS + (if missed then x.additionalConnectedIfFailure else 0)
  politicalAssessment ca (x.newsletter?.getD false) gross expense

def section527 : Article "US:527" :=
  ⟨direct Committee.exemptOrganizationOrNewsletterFund (committeeTax false)⟩
def political : Article "CA:23701r" :=
  ⟨direct (fun p => p.exemptOrganizationOrNewsletterFund && p.caStatus) (committeeTax true)⟩

def campaignTax (x : Committee) : Except String SpecialTax := do
  if !x.noPartialNoticeOrOtherTaxes || !x.exemptOrganizationOrNewsletterFund then
    throw "Restrict to a qualifying political or newsletter fund with a full-year filing status and no separate penalties, reports or additional taxes."
  return bothSpecial (some (committeeTax false x))
    (if x.caStatus then some (committeeTax true x) else none)

def campaign (sent : Bool) : Committee :=
  ⟨true,true,true,false,sent,35000,0,1500,400,5000,400,true,none⟩

theorem receipt_of_notice :
    (committeeTax false (campaign false)).taxable = 31000 ∧
    (committeeTax false (campaign true)).taxable = 1000 ∧
    committeeTax true (campaign true) = committeeTax true (campaign false) := by decide +kernel
end TaxLaw.TaxExempt
