import TaxLaw.BasisOfTheTaxYear

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

deriving instance Repr,ToJson,FromJson for Expense.Services

def reallocateServices (k : Expense.Services) : List EstimateLine :=
  let power := Expense.reassign k
  let employee := k.personIsEmployee && k.greatestOwnershipBPWithModified318 > 1000
  [taxLine power "Within section 269A",
   taxLine k.substantiallyAllForOneRelatedRecipientGroup "Single recipient group",
   taxLine k.purposeIsAvoidanceForEmployeeOwners "Principal tax avoidance purpose",
   taxLine power "Secretary may reallocate income, deductions, credits, exclusions and other allowances",
   taxLine true "Use section-specific definitions",
   taxLine k.servicesArePrincipalAndSubstantiallyByEmployeeOwners "Personal services corporation",
   [clause employee False (.rate k.greatestOwnershipBPWithModified318 10000)],
   taxLine true "Aggregate persons related under 144(a)(3)"]

open AccountingYear (ShortFacts ReliefClaim)

structure BriefPeriod where
  mandate : ShortFacts
  request : ReliefClaim
  debtorElection : Option (Elections.Petition × Bool)
  alternativeIncome : Nat
  annualTentativeTax : Nat
  deriving Repr,ToJson,FromJson

def debtorPeriod (q : BriefPeriod) :=
  q.debtorElection.any fun (s,p) => (AccountingYear.debtorScale s p q.mandate.months).isSome

def amountBrief (q : BriefPeriod) : Option AccountingYear.Reduction :=
  let t := q.request.taxes
  let facts := q.mandate
  if (AnnualTaxLaw.changeRule false facts || debtorPeriod q) &&
     !t.ca && t.days==facts.days && t.months==facts.months && t.company==facts.company &&
     t.switchWeeks==facts.switchWeeks then (AccountingYear.annualize q.request).toOption else none

def shortPeriod443 (q : BriefPeriod) : List EstimateLine :=
  let s := q.mandate
  let bankruptcy := debtorPeriod q
  let file := (AnnualTaxLaw.returnRules false s).1 || bankruptcy
  let change := AnnualTaxLaw.changeRule false s || bankruptcy
  let t := q.request.taxes
  let a := q.request.request
  let r := amountBrief q
  let valid := r.isSome
  let n := fun (read : AccountingYear.Reduction → Nat) => baseLine valid ((r.map read).getD 0)
  let relief := valid && AccountingYear.ready t a
  let before := r.any (·.comparisonLooksBack)
  let exceptTask := fun (task : AccountingYear.Calculation) => taxLine (file && t.task==task)
  let amti := AnnualTaxLaw.shortAMT (s.months,q.alternativeIncome,q.annualTentativeTax)
  let alt := file && amti.isSome
  let k := amti.getD (0,0)
  [taxLine file "Require short return",taxLine change "Period ends immediately before new year",
   taxLine (s.partYearExistence && !(s.company && s.terminatesByF)) "Existed for part of year",
   n (·.shortTaxByScaling) ++ n (·.annualIncome) ++
      missingEstimate (change && !valid && t.task==.regular) "Check short-period dates, application and comparison amounts",
   n (·.taxAfterApplication),
   baseLine (relief && t.modified12>0) (DRD.ratio ((r.map (·.incomeWithProration)).getD 0) t.modified12 t.taxOnModified12),
   baseLine relief t.directTaxOnShortFullExemption,
   taxLine (r.any (·.fileFirstWithoutRelief)) "File first without reduction",
   baseLine relief t.modified12,taxLine (relief && !before) "Comparison begins with short period",
   taxLine (relief && before) "Comparison ends with short period",
   n (·.creditOrRefundClaim),taxLine true "Secretary shall regulate relief applications",
   n (·.incomeWithProration),n (·.incomeWithFullExemption),
   taxLine file "Apply alternative minimum rules",baseLine alt k.1,baseLine alt k.2,
   taxLine (file && t.task != .regular) "Exclude this computation from annualization",
   exceptTask .accumulatedEarnings "US:536",exceptTask .holdingCompany "US:546",
   exceptTask .regulatedIncome "US:852(b)(2)(E)",exceptTask .realEstateTrustIncome "US:857(b)(2)(C)",
   taxLine bankruptcy "US:1398(d)(2)(E)"]

def periodRefund (late : Bool) : BriefPeriod :=
  let p := AnnualTaxLaw.jeopardyReturn
  let proposal := {p.proposal with changedPeriod := true, secretaryApproval := true}
  ⟨{p with months := 10, days := 305, boardTerminationApplicable := false, proposal := proposal},
    AccountingYear.example1956 late,none,12000,3000⟩

def cutoffShift (n : Nat) :=
  (CarryLaw.deferredBasis ⟨n,30000,22000,8000,true⟩).1

theorem timely_refund_and_statutory_shift :
    ((amountBrief (periodRefund false)).map (·.creditOrRefundClaim)) = some 9033 ∧
    ((amountBrief (periodRefund true)).map (·.creditOrRefundClaim)) = some 0 ∧
    cutoffShift 2024 = 22000 ∧ cutoffShift 2025 = 30000 :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
