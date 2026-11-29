import TaxLaw.ChangeConsent
import TaxLaw.DebtorEstate
import TaxLaw.AllowanceLimits
namespace TaxLaw.AccountingYear
open Lean
open SourceReading
open Accounts (Short Taxpayer Scale)
open California (Date)

-- §443(e) turns off paragraph (b) for particular computations.
-- It does not excuse filing the short return or disapply (d).
inductive Calculation where
  | regular | accumulatedEarnings | holdingCompany | regulatedIncome | realEstateTrustIncome
  deriving Repr, FromJson, ToJson, DecidableEq

def method (u : Short) (task : Calculation) :=
  Accounts.scale (if task == .regular then u else {u with body := .specialAnnualException})

theorem special_base (q : Short) (c : Calculation) (special : c ≠ .regular)
    (notMerged : ¬(q.approvedChange && q.change52Weeks && q.days < 7)) :
    method q c = .actual := by
  simp [method,special,Accounts.scale]
  grind

/-- §1398(d)(2)(E),(F) treats the two returns as changed-year returns
    for §443(b) through (d) even without a §442 approval. -/
def debtorScale (q : Elections.Petition) (spouse : Bool) (months : Nat) : Option Scale :=
  if (if spouse then Elections.bothSplit q else Elections.firstShort q)
  then some (.annual months 12) else none

theorem two_returns (p : Elections.Petition) (m n : Nat) (h : Elections.firstShort p) :
    debtorScale p false m = some (.annual m 12) ∧ debtorScale p false n = some (.annual n 12) ∧
    (debtorScale p true m = some (.annual m 12) ↔ p.firstPeriodJoint ∧ p.marriedSpouseTimelyElects) := by
  simp [debtorScale,Elections.bothSplit,h,and_comm]

theorem reassign_only (s : Expense.Services) :
    Expense.reassign s = true ↔ s.personIsEmployee ∧ 1000 < s.greatestOwnershipBPWithModified318 ∧
      s.servicesArePrincipalAndSubstantiallyByEmployeeOwners ∧ s.substantiallyAllForOneRelatedRecipientGroup ∧
      s.purposeIsAvoidanceForEmployeeOwners ∧ s.neededToPreventAvoidanceOrClearlyReflectIncome := by
  simp [Expense.reassign,and_assoc]

def exemption (company alternative : Bool) (part whole full : Nat) :=
  if company then 0 else if alternative then full else DRD.ratio part whole full

def incomeBasis (ca : Bool) (gross deductions personal : Nat) :=
  if ca then (gross-deductions,personal) else (gross-deductions-personal,0)

theorem exemption_credit (gross costs full m : Nat) :
    let b := exemption false false m 12 full
    (incomeBasis true gross costs b).1 = gross-costs ∧
    (incomeBasis true gross costs b).2 = DRD.ratio m 12 full ∧
    (incomeBasis false gross costs b).1 = gross-costs-b ∧
    (incomeBasis false gross costs b).2 = 0 ∧ exemption false true m 12 full = full := by
  simp [incomeBasis,exemption]

/-- Positive tax bases. Values throughout the computation are cents.
    The three liability inputs must be computed on the three corresponding
    bases under the law for the short period. Offsets apply before scaling. -/
structure ChangeTaxes where
  company : Bool
  ca : Bool
  caChapterTwo : Bool
  approvedChangeShort : Bool
  switchWeeks : Bool
  days : Nat
  months : Nat
  task : Calculation
  gross : Nat
  deductionsOtherThanExemption : Nat
  fullExemptionOrCredit : Nat
  annualTax : Nat
  offsetOnAnnualTax : Nat
  directTaxOnShortFullExemption : Nat
  modified12 : Nat
  taxOnModified12 : Nat
  deriving FromJson, ToJson, Repr

def scaleOf (x : ChangeTaxes) :=
  let body := if x.company then Taxpayer.company else .person
  method ⟨body,x.approvedChangeShort,false,false,false,false,x.switchWeeks,x.days,x.months⟩ x.task

structure Application where
  asRegulationsRequire : Bool
  specialClosingInventorySatisfiedIfRequired : Bool
  applied : Option Date
  regulatoryDeadline : Date
  statutoryLatestDeadline : Date
  ceasedAtEndOfComparisonYear : Bool
  disposedSubstantiallyAllBeforeEnd : Bool
  amountsAndComparisonPeriodEstablished : Bool
  comparisonEndsAtEndOfShort : Bool
  initiallyFiledWithoutRelief : Bool
  deriving FromJson, ToJson, Repr

def timely (a : Application) := a.asRegulationsRequire &&
  a.regulatoryDeadline.valid && a.statutoryLatestDeadline.valid &&
  a.regulatoryDeadline.stamp ≤ a.statutoryLatestDeadline.stamp &&
  a.applied.any (fun d => d.valid && d.stamp ≤ a.regulatoryDeadline.stamp)

def backward (x : ChangeTaxes) (a : Application) :=
  (x.company && a.disposedSubstantiallyAllBeforeEnd) || (!(x.ca && x.company) && a.ceasedAtEndOfComparisonYear)

theorem comparison_year (x : ChangeTaxes) (a : Application)
    (corp : x.company = true) (closed : a.ceasedAtEndOfComparisonYear = true) :
    backward {x with ca := false} a = true ∧
    backward {x with ca := true} a = a.disposedSubstantiallyAllBeforeEnd := by simp [backward,corp,closed]

def ready (x : ChangeTaxes) (a : Application) :=
  timely a && a.amountsAndComparisonPeriodEstablished && a.specialClosingInventorySatisfiedIfRequired &&
    backward x a == a.comparisonEndsAtEndOfShort

theorem due_boundary (x : ChangeTaxes) (a : Application) (r : ready x a) :
    ∃ t, a.applied = some t ∧ t.valid = true ∧ t.stamp ≤ a.regulatoryDeadline.stamp ∧
         t.stamp ≤ a.statutoryLatestDeadline.stamp := by
  cases k : a.applied <;> simp [ready,timely,k] at *
  grind

structure ReliefClaim where
  taxes : ChangeTaxes
  request : Application
  deriving Repr, FromJson, ToJson

structure Reduction where
  incomeWithProration : Nat
  annualIncome : Nat
  incomeWithFullExemption : Nat
  stateCreditProrated : Nat
  comparisonLooksBack : Bool
  fileFirstWithoutRelief : Bool
  shortTaxByScaling : Nat
  taxAfterApplication : Nat
  creditOrRefundClaim : Nat
  deriving ToJson, Repr, DecidableEq

def reduction (x : ChangeTaxes) (a : Application) (n d : Nat) : Reduction :=
  let full := x.fullExemptionOrCredit
  let income := incomeBasis x.ca x.gross x.deductionsOtherThanExemption
  let ordinary := income (exemption x.company false n d full)
  let direct := income (exemption x.company true n d full)
  let r := Accounts.Relief.mk n d (x.annualTax-x.offsetOnAnnualTax) ordinary.1
    x.directTaxOnShortFullExemption x.modified12 x.taxOnModified12 a.comparisonEndsAtEndOfShort
    (x.company && a.disposedSubstantiallyAllBeforeEnd) a.ceasedAtEndOfComparisonYear (ready x a)
  let (normal,outcome) := Accounts.benefit (x.ca && x.company) r
  ⟨ordinary.1,DRD.ratio d n ordinary.1,direct.1,ordinary.2,backward x a,!(backward x a),
    normal,outcome,if a.initiallyFiledWithoutRelief then normal-outcome else 0⟩

theorem reduction_only (x : ChangeTaxes) (a : Application) (n d : Nat) :
    let q := reduction x a n d
    q.taxAfterApplication ≤ q.shortTaxByScaling ∧
      (q.taxAfterApplication < q.shortTaxByScaling →
        ready x a ∧ x.directTaxOnShortFullExemption ≤ q.taxAfterApplication) ∧
      (a.initiallyFiledWithoutRelief → q.taxAfterApplication+q.creditOrRefundClaim = q.shortTaxByScaling) := by
  simp [reduction,Accounts.benefit]
  grind

def annualize (s : ReliefClaim) : Except String Reduction := do
  let x := s.taxes
  let a := s.request
  let .annual n d := scaleOf x | throw "No separate annualization under this rule"
  unless n > 0 && n < d && (!x.company || x.fullExemptionOrCredit == 0) &&
      (!(x.ca && x.company) || x.caChapterTwo) &&
      !(x.ca && !x.company && x.switchWeeks && x.fullExemptionOrCredit > 0) do
    throw "Check tax class, year transition and credit proration"
  if x.gross < x.deductionsOtherThanExemption || (ready x a && x.modified12 == 0) then
    throw "Losses or nonpositive comparison income require separate treatment"
  if !backward x a && !a.initiallyFiledWithoutRelief then
    throw "File without relief first unless the backward period applies"
  return reduction x a n d

/-- §443(d), R&TC §24636(c). Scale tentative minimum tax separately,
    not the excess over regular tax. §59A, if applicable, is added to
    the federal regular-tax comparison before calculating the excess. -/
def tentative (months amti yTMT : Nat) : Option (Nat × Nat) :=
  if months == 0 || months > 12 then none
  else some (DRD.ratio 12 months amti,DRD.ratio months 12 yTMT)

def amtAddedUS (shortTMT regular applicable59A : Nat) :=
  shortTMT-(regular+applicable59A)

theorem short_automatic_minimum (m income tmt regular other : Nat)
    (m1 : 0 < m) (m2 : m ≤ 12) :
    let t := DRD.ratio m 12 tmt
    tentative m income tmt = some (DRD.ratio 12 m income,t) ∧
    (amtAddedUS t regular other > 0 ↔ t > regular+other) := by
  simp [tentative,amtAddedUS]; omega

-- Treasury Regulation 1.443-1(b)(2)(iv), example 1.
-- The dates of the claim are illustrative. The exemption and tax rates
-- in this worked example are historical.
def example1956 (late : Bool) : ReliefClaim :=
  ⟨⟨false,false,false,true,false,305,10,.regular,1120000,20000,120000,
    334840,0,252900,1100000,297000⟩,
   ⟨true,true,some ⟨1958,2,if late then 12 else 11⟩,⟨1958,2,11⟩,⟨1958,2,15⟩,
    false,false,true,false,true⟩⟩

def companyShortClaim (disposed : Bool) : ReliefClaim :=
  ⟨⟨true,true,true,true,false,181,6,.regular,4500000,500000,0,
     707200,12000,335000,8000000,674000⟩,
   ⟨true,true,some ⟨2026,3,10⟩,⟨2027,3,10⟩,⟨2027,3,10⟩,false,disposed,true,false,true⟩⟩

theorem treasury_amounts :
    (annualize (example1956 false)).toOption =
      some ⟨1000000,1200000,980000,0,false,true,279033,270000,9033⟩ ∧
    (annualize (example1956 true)).toOption.map (·.creditOrRefundClaim) = some 0 ∧
    (annualize (companyShortClaim false)).toOption.map (·.taxAfterApplication) = some 337000 ∧
    (annualize (companyShortClaim true)).toOption.map (·.taxAfterApplication) = some 347600 := by
  decide +kernel
end TaxLaw.AccountingYear
