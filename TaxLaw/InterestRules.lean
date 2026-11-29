import TaxLaw.AutoInterest
import TaxLaw.InterestInstruments
import TaxLaw.SourceReading

namespace TaxLaw.Interest
open SourceReading

inductive Question where
  | ordinary (corporation : Bool) (kind : Use) (gross : Nat)
  | installments (x : Installment)
  | rent (redeemable periodic : Bool) (paid redemption : Nat)
  | home (separate : Bool) (loan : HomeLoan)
  | margin (p : Margin)
  | issuer (p : Discount)
  | high (p : Yield)
  | certificate (interest tentative25 : Nat)
  | registered (p : Registration) (claim : Nat)
  | auto (p : AutoLoan)
  | commercial (p : Business)
  | tax (estateExtension reportableUndisclosed : Bool) (amount : Nat)
  | convertible (p : EquityPayment) (interest basis : Nat)

inductive Answer where
  | amount (value : Nat) | withBasis (amount basis : Nat)
  | fraction (numerator denominator : Nat)
  | issuer (report : OriginalDiscount)
  | investment (regular minimum : Limitation)
  | business (amount : BusinessAmounts)
  | housing (interest : Money)
  | referForOtherRules

def relevant : Question → Bool
  | .installments p => (impute p).isSome
  | .issuer p => discountApplies p
  | .margin p => allowedMargin p
  | .commercial p => businessValid p
  | .home s l => (calculateLoan s l).toOption.isSome
  | .auto p => p.tracingAndOriginalFactsReviewed && p.origin.year == 2025
  | _ => true

def unbounded : Question → Bool
  | .commercial p => !applies p
  | _ => false

def standard : Question → Answer
  | .ordinary c u v => .amount (ordinaryInterest c u v)
  | .installments x => .fraction ((impute x).getD 0) 200
  | .rent a p paid out => .amount (groundRent a p paid out)
  | .home s l => .housing (loanAmounts s l).federal
  | .margin m => .investment (accounts m).us (accounts m).usAMT
  | .issuer x => .issuer (accrual x)
  | .high p => if highYield p then .fraction (prohibitedNumerator p) p.toMaturity else .amount 0
  | .certificate i c => .amount (reduceForCertificate i c)
  | .registered p n => .amount (if formBar p then 0 else n)
  | .auto p => .amount (carPaid p)
  | .commercial x => .business (carryAt x true)
  | .tax k m i => .amount (taxDebt k m i)
  | .convertible p i b => let out := equityInterest p i b; .withBasis out.1 out.2

def notLimited : Question → Answer
  | .commercial x => .business (carryAt x false)
  | _ => .referForOtherRules

def ruling : Question → Answer
  | .commercial x => .business (business x)
  | z => standard z

theorem federal_override (z : Question) :
    ruling z = if unbounded z then notLimited z else standard z := by
  cases z <;> simp [ruling,unbounded,notLimited,standard,business]
  grind

def federalInterest : Article "US:163" :=
  ⟨checked relevant unbounded standard notLimited ruling (fun x _ => federal_override x)⟩

theorem proceeds_rule (s : Subject HomeLoan) (sep : Bool) :
    let p := s.facts
    Rules.Clauses (s.governing = some true ∧ qualifies sep p = true)
      (amtHousing p (trace p.loan 20250101) ≥ caLimit sep (trace p.loan 20250101) p.valueForEquityLimit)
      (unavailable s)
      (.effect ((loanAmounts sep p).california.difference))
      (.effect (0:Int))
      (applyWhen s (qualifies sep p) (loanAmounts sep p).california.difference) := by
  simp only [Rules.Clauses,applyWhen,Bool.and_eq_true,beq_iff_eq]
  refine ⟨fun h => by rw [ite_eq_right h],fun h _ => by rw [ite_eq_left h],?_⟩
  intro h enough
  rw [ite_eq_left h,identical_housing _ _ _ rfl]
  simpa [loanAmounts,h.2] using enough

def amtInterest : Article "US:56" :=
  ⟨direct (fun q : Question => match q with
      | .home .. | .margin .. => relevant q
      | _ => false) (fun q => match q with
    | .home s l => some (loanAmounts s l).federal.difference
    | .margin m => some ((accounts m).us.allowed - ((accounts m).usAMT.allowed : Int))
    | _ => none)⟩

/-- SB 1435 §§10,46 controls taxable years beginning in 2025. The
    computation is expressly limited to that calendar year's parameters. -/
def stateYear (begins : Nat) := 20250101 ≤ begins && begins < 20260101

structure StateQuestion where
  begins : Nat
  query : Question

def isPIT (x : StateQuestion) := stateYear x.begins && match x.query with
  | .home s l => (calculateLoan s l).toOption.isSome
  | .commercial p => p.entity == .individual || p.entity == .partnership
  | _ => false

def businessException (x : StateQuestion) := match x.query with
  | .commercial _ => true
  | _ => false

def homeDecision (x : StateQuestion) := match x.query with
  | .home s l => Answer.housing (loanAmounts s l).california
  | _ => .referForOtherRules

def stateBusiness (x : StateQuestion) := match x.query with
  | .commercial p => Answer.amount p.current
  | _ => .referForOtherRules

def stateRuling (x : StateQuestion) := match x.query with
  | .commercial p => Answer.amount (business p).californiaCurrent
  | _ => homeDecision x

theorem amended_for_2025 (d : Nat) (b : Business) (person : b.entity = .individual) :
    let q := StateQuestion.mk d (.commercial b)
    (isPIT q = true ↔ 20250101 ≤ d ∧ d < 20260101) ∧
      stateRuling q = .amount b.current := by
  simp [isPIT,person,stateYear,stateRuling,business,carryAt]

def pitInterest : Article "CA:17225" :=
  ⟨checked isPIT businessException homeDecision stateBusiness stateRuling
    (by intro x _; cases x with | mk d q => cases q <;> rfl)⟩

structure CorporateSource where
  otherwiseAllowableWithout163j : Nat
  income25101or25110 : Bool
  apportionableInterest : Nat
  nonApportionedNetOfSpecifiedDividends : Nat
  otherwiseQualifiedForeignExpense : Nat
  deductionPercent24411inBps : Nat

def domesticAndForeign (p : CorporateSource) :=
  (apportionedExpense p.otherwiseAllowableWithout163j p.apportionableInterest p.nonApportionedNetOfSpecifiedDividends,
   directOffset p.otherwiseAllowableWithout163j p.apportionableInterest p.nonApportionedNetOfSpecifiedDividends,
   foreignOffset 2025 p.otherwiseQualifiedForeignExpense p.deductionPercent24411inBps)

def companyInterest : Article "CA:24344" :=
  ⟨checked (fun p : CorporateSource => decide (p.deductionPercent24411inBps ≤ 10000))
    CorporateSource.income25101or25110 (fun p => (p.otherwiseAllowableWithout163j,0,0))
    domesticAndForeign
    (fun p => if p.income25101or25110 then domesticAndForeign p else (p.otherwiseAllowableWithout163j,0,0))
    (fun _ _ => rfl)⟩

def issueReading := checked (fun p : DebtPeriod => 19870101 ≤ p.start && !p.pastDisposition)
  catchUp (fun p => (p.federalPortions:Int)) (fun p => p.federalPortions+p.before1987Difference)
  stateDiscount (by intro p _; unfold stateDiscount; split <;> simp_all)

def personalOID : Article "CA:17224" := ⟨issueReading⟩
def companyOID : Article "CA:24344.5" := ⟨issueReading⟩

theorem oid_exception (s : Subject DebtPeriod) :
    let p := s.facts
    Rules.Clauses (s.governing = some true ∧ (19870101 ≤ p.start && !p.pastDisposition) = true)
      (catchUp p = true) (unavailable s) (.effect (p.federalPortions:Int))
      (.effect (p.federalPortions+p.before1987Difference))
      (applyWhen s (19870101 ≤ p.start && !p.pastDisposition) (stateDiscount p)) :=
  apply_checked s _ _ _ _ _ (by intro _; unfold stateDiscount; split <;> simp_all)

def olderRevision : Article "CA:24344.7" :=
  ⟨direct (fun taxYearBegins : Nat => decide (19960101 ≤ taxYearBegins))
     (fun _ => "Apply PL 103-66 §13228 subject to later amendments")⟩

def agencyPayment : Article "CA:17230" :=
  ⟨direct (fun p : Bool × Nat => p.1) (fun p => ("§163 interest for CalHFA borrower under HSC 52514",p.2))⟩

structure Method where
  prohibitedShelter : Bool
  cOrTaxableTrustOrCPartnerAfterServiceRule : Bool
  farming : Bool
  qualifiedService : Bool
  prior : List Receipts

def exemptMethod (p : Method) :=
  !p.prohibitedShelter && (p.farming || p.qualifiedService || small p.prior)

def mustChange (p : Method) := cashProhibited p.prohibitedShelter
  p.cOrTaxableTrustOrCPartnerAfterServiceRule p.farming p.qualifiedService (small p.prior)

def cashMethod : Article "US:448" :=
  ⟨checked (fun p : Method => p.prohibitedShelter || p.cOrTaxableTrustOrCPartnerAfterServiceRule)
    exemptMethod (fun _ => true) (fun _ => false) mustChange
    (by intro p h; simp [cashProhibited,mustChange,exemptMethod] at *; grind)⟩

theorem lender_branches (p : Lender) :
    Rules.Clauses (reportable p) (transition p) Notice.noneDue
      (.fullReturnAndStatement ((p.year+1)*10000+131)) .satisfiedNo6721or6722 (reporting p) := by
  unfold Rules.Clauses reporting; grind

def autoReporting : Article "US:6050AA" :=
  ⟨checked reportable transition (fun p => Notice.fullReturnAndStatement ((p.year+1)*10000+131))
     (fun _ => Notice.satisfiedNo6721or6722) reporting (by intro p h; simp [reporting,h])⟩

end TaxLaw.Interest
