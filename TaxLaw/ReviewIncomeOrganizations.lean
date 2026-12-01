import TaxLaw.ReviewEvidence
import TaxLaw.ExemptionByCategory
import TaxLaw.FoundationParties
import TaxLaw.UnrelatedIncome
import TaxLaw.ConstructionSchedule

namespace TaxLaw.OrganizationEvidence
open Lean CodeConstructionLaw ReviewEvidence

/-- Pub. L. 114-113, div. Q, §333 moved the controlled-group
    definition in §831(b)(2) from (B) to (C). Use §1563 ownership
    after exclusions and attribution. Each other member occurs once. -/
inductive Connection where
  | directSubsidiary (parentVotes allVotes parentValue allValue : Nat)
  | otherGroupTest (modified1563Member : Bool)
  deriving Repr, ToJson, FromJson

def member : Connection → Bool
  | .directSubsidiary v n s m => 2*v > n || 2*s > m
  | .otherGroupTest applies => applies

structure Receipts where
  grossDollars : Nat
  premiumsDollars : Nat
  deriving Repr, ToJson, FromJson

structure Insurer where
  nonlife816 : Bool
  mutualForm : Bool
  employeeOrFamilyOverlap : Bool
  own : Receipts
  otherCompanies : List (Connection × Receipts)
  groupVerifiedIgnoring1563a4AndB2BCD : Bool
  deriving Repr, ToJson, FromJson

def insurer (x : Insurer) : List (Norm Effect) :=
  let all := x.own :: (x.otherCompanies.filter (member ·.1)).map (·.2)
  let ok := x.groupVerifiedIgnoring1563a4AndB2BCD && all.all (fun z => z.premiumsDollars ≤ z.grossDollars) &&
    x.otherCompanies.all (fun c => match c.1 with
      | .directSubsidiary v n s m => v ≤ n && s ≤ m && m > 0
      | _ => true)
  let gross := (all.map Receipts.grossDollars).sum
  let premiums := (all.map Receipts.premiumsDollars).sum
  let result := BusinessCreditsLaw.special501 (.insurer x.nonlife816 x.mutualForm x.employeeOrFamilyOverlap gross premiums)
  [clause (!ok) False (.missing "Verified company roster, adjusted interests and annual receipts."),
   clause ok False (.units "group gross receipts in dollars" gross),
   clause ok False (.units "group premiums in dollars" premiums),
   clause ok False (.finding "Meets §501(c)(15)" result.2)]

def mutualCompany : Insurer :=
  ⟨true,true,false,⟨100000,35000⟩,[(.directSubsidiary 51 100 50 100,⟨50000,17501⟩)],true⟩

theorem related_premiums :
    !member (.directSubsidiary 50 100 50 100) ∧
    ((insurer mutualCompany).map judge)[3]? = some (.enacted (.finding "Meets §501(c)(15)" true)) ∧
    ((insurer {mutualCompany with employeeOrFamilyOverlap := true}).map judge)[3]? =
      some (.enacted (.finding "Meets §501(c)(15)" false)) := by decide +kernel

/-- Calendar 2025 current employee. The §414(q) lookback uses the
    2024 threshold and §415(c)(3) pay. The §414(s) pay election
    affects the benefit test separately. -/
structure Employee where
  owner416iThisOrPreviousYear : Bool
  aggregatedEmployersComplete : Bool
  past415PayByEmployer : List Nat
  current415PayByEmployer : List Nat
  electTopPaid : Bool
  inTopPaidGroupUnder414q3 : Bool
  excludeSalaryReductions : Bool
  qualifiedCurrentSalaryReductions : Nat
  alternativePay : Option Nat
  alternativeRegulatoryAndNondiscriminatory : Bool
  testing79d : Bool
  deriving Repr, ToJson, FromJson

def highlyPaid (x : Employee) :=
  x.owner416iThisOrPreviousYear ||
    (x.past415PayByEmployer.sum > 155000 && (!x.electTopPaid || x.inTopPaidGroupUnder414q3))

def planPay (x : Employee) :=
  let base := x.current415PayByEmployer.sum
  let normal := base - (if x.excludeSalaryReductions then x.qualifiedCurrentSalaryReductions else 0)
  let comp := x.alternativePay.getD normal
  if x.testing79d then comp else min 350000 comp

def employee (x : Employee) : List (Norm Effect) :=
  let known := x.aggregatedEmployersComplete
  let bad := (x.alternativePay.isSome && !x.alternativeRegulatoryAndNondiscriminatory) ||
    (x.alternativePay.isNone && x.excludeSalaryReductions &&
      x.qualifiedCurrentSalaryReductions > x.current415PayByEmployer.sum)
  [clause (!known) False (.missing "Compensation for all aggregated employers under §414."),
   clause known False (.finding "2025 highly compensated employee" (highlyPaid x)),
   clause known bad (.units "maximum pay in dollars taken into account under §505(b)" (planPay x)),
   clause (known && bad) False (.conflict "Impermissible pay definition or reduction.")]

def aggregated : Employee :=
  ⟨false,true,[100000,55001],[200000,180000],false,false,true,10000,none,false,false⟩

theorem compensation_years :
    highlyPaid aggregated ∧ !highlyPaid {aggregated with past415PayByEmployer := [155000]} ∧
    !highlyPaid {aggregated with electTopPaid := true} ∧
    highlyPaid {aggregated with electTopPaid := true, owner416iThisOrPreviousYear := true} ∧
    planPay aggregated = 350000 ∧ planPay {aggregated with testing79d := true} = 370000 :=
  by decide +kernel

structure DonorYear where
  key : Nat
  status4946 : List CharityDuty.Party
  government170c1OrEligible170b1A : Bool
  giftsGrantsContributionsOrFees : Nat
  qualifyingActivityReceipts : Nat
  deriving Repr, ToJson, FromJson

/-- The §4946(a)(1)(H),(I) categories are limited to other tests. -/
def credited (d : DonorYear) :=
  d.government170c1OrEligible170b1A || !(d.status4946.any (CharityDuty.barred .undistributed))

structure Sources where
  totalSupport509d : Nat
  completeOneRowPerPayerOrGovernmentBureau : Bool
  donors : List DonorYear
  deriving Repr, ToJson, FromJson

def publicPart (x : Sources) : Nat :=
  let payers := x.donors.filter credited
  TaxExempt.creditedCents ⟨x.totalSupport509d,(payers.map (·.giftsGrantsContributionsOrFees)).sum,
    payers.map (·.qualifyingActivityReceipts),0,0,0⟩

def sources (x : Sources) : List (Norm Effect) :=
  let ids := x.donors.map (·.key)
  let gross := (x.donors.map fun d => d.giftsGrantsContributionsOrFees+d.qualifyingActivityReceipts).sum
  let ok := x.completeOneRowPerPayerOrGovernmentBureau && ids.eraseDups.length == ids.length &&
    gross ≤ x.totalSupport509d
  [clause (!ok) False (.missing "Nonduplicated complete §509(d) support and payer classifications."),
   clause ok False (.units "annual public support numerator in cents" (publicPart x)),
   clause ok False (.units "annual total support in cents" (100*x.totalSupport509d))]

def publicReceipts : Sources :=
  ⟨120000,true,[⟨1,[],false,35000,15000⟩,⟨2,[.manager4946b1],false,25000,0⟩]⟩

theorem manager_and_receipts_cap :
    publicPart publicReceipts = 4000000 ∧
    credited ⟨1,[.ownerOfSubstantial 2000],false,0,0⟩ ∧
    !credited ⟨1,[.ownerOfSubstantial 2001],false,0,0⟩ := by decide +kernel

/-- A separate reasonable allocation ratio for each amount.
    Debt on disposition is the highest allocable debt in the 12-month window. -/
structure Allocable where
  totalCents : Nat
  unrelated : Nat
  whole : Nat
  deriving Repr, ToJson, FromJson

def shareCents (a : Allocable) := DRD.ratio a.unrelated a.whole a.totalCents

structure DebtProperty where
  exemptPurposeUseBP : Nat
  other514Exception : Bool
  reasonableAllocationsVerified : Bool
  averageBasis : Allocable
  averageOrDisposalDebt : Allocable
  grossOrGain : Allocable
  directlyConnectedIncludingStraightLine : Allocable
  deriving Repr, ToJson, FromJson

def debtAmounts (x : DebtProperty) : TaxExempt.Financed :=
  ⟨x.exemptPurposeUseBP,shareCents x.averageOrDisposalDebt,none,shareCents x.averageBasis,
    x.other514Exception,false,shareCents x.grossOrGain,shareCents x.directlyConnectedIncludingStraightLine⟩

def property (x : DebtProperty) : List (Norm Effect) :=
  let excluded := x.other514Exception || x.exemptPurposeUseBP ≥ 8500
  let basis := debtAmounts x
  let ok := x.exemptPurposeUseBP ≤ 10000 && (excluded || (x.reasonableAllocationsVerified &&
    TaxExempt.validDebt basis && [x.averageBasis,x.averageOrDisposalDebt,x.grossOrGain,
      x.directlyConnectedIncludingStraightLine].all (fun a => a.whole > 0 && a.unrelated ≤ a.whole)))
  let result := TaxExempt.financedBucket false basis
  [clause (!ok) False (.missing "Proper allocation, positive allocable basis and related-use percentage."),
   clause ok excluded (.ratio (TaxExempt.debtNumerator false basis) basis.averageBasis),
   clause ok False (.units "gross inclusion in cents" result.gross),
   clause ok False (.units "deductions in cents" result.costs)]

def building : DebtProperty :=
  ⟨500,false,true,⟨25000000,1,2⟩,⟨18000000,1,2⟩,⟨4000000,1,2⟩,⟨440000,1,2⟩⟩

theorem exempt_use_threshold :
    TaxExempt.financedBucket false (debtAmounts building) = ⟨1440000,158400⟩ ∧
    TaxExempt.financedBucket false (debtAmounts {building with exemptPurposeUseBP := 8500}) = ⟨0,0⟩ :=
  by decide +kernel

structure Proceeds where
  available : Nat
  governmentalSpendingAndIssuePrincipal : Nat
  issuePrincipal : Nat
  deriving Repr, ToJson, FromJson

def spending (x : Proceeds) : BondLaw.SpendingDate :=
  ⟨x.available,x.governmentalSpendingAndIssuePrincipal - x.issuePrincipal⟩

theorem additional_principal (x : Proceeds) (more : Nat) :
    spending ⟨x.available,x.governmentalSpendingAndIssuePrincipal+more,x.issuePrincipal+more⟩ =
      spending x := by simp [spending, Nat.add_sub_add_right]

structure IssueTest where
  eligibleConstructionIssue : Bool
  month6 : Proceeds
  month12 : Proceeds
  month18 : Proceeds
  month24 : Proceeds
  onlyReasonableRetainage : Bool
  month36 : Option Proceeds
  deriving Repr, ToJson, FromJson

def construction (x : IssueTest) : List (Norm Effect) :=
  let dates := [x.month6,x.month12,x.month18,x.month24] ++ x.month36.toList
  let valid := dates.all fun t => t.issuePrincipal ≤ t.governmentalSpendingAndIssuePrincipal
  let result := BondLaw.constructionRelief ⟨x.eligibleConstructionIssue,spending x.month6,
    spending x.month12,spending x.month18,spending x.month24,x.onlyReasonableRetainage,
    x.month36.map spending⟩
  [clause (!valid) False (.conflict "Principal exceeds the total reported."),
   clause valid False (match result with
     | none => .missing "Retainage expenditure by month 36."
     | some r => .finding "Construction spending schedule met" r)]

def constructionYear : IssueTest :=
  ⟨true,⟨100,15,5⟩,⟨100,50,5⟩,⟨100,80,5⟩,⟨100,100,5⟩,true,some ⟨100,105,5⟩⟩

end TaxLaw.OrganizationEvidence
