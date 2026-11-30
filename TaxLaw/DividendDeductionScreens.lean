import TaxLaw.AdditionalCompanyTaxes
import TaxLaw.CorporateAllowances

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (Norm clause)

abbrev Finding := List (Norm Effect)
def instructionIf (yes : Bool) (message : String) : Finding :=
  [clause yes False (.instruction message)]
def amountIf (yes : Bool) (n : Nat) : Finding :=
  [clause yes False (.dollars n)]
def balanceIf (yes : Bool) (n : Int) : Finding :=
  [clause yes False (.signedDollars n)]
def shareIf (yes : Bool) (n d : Nat) : Finding :=
  [clause yes (d = 0) (.rationalDollars n d)]
def ratioIf (yes : Bool) (n d : Nat) : Finding :=
  [clause yes (d = 0) (.ratio n d)]
def countIf (yes : Bool) (n : Nat) : Finding :=
  [clause yes False (.count n)]

inductive RiskReason where
  | putContractOrOpenShort | grantedCall | relatedPosition | issuerStatusLost | holderStatusLost
  deriving Repr, FromJson, ToJson, DecidableEq
structure RiskPeriod where
  first : Date
  last : Date
  reason : RiskReason
  covered1092c4IgnoringOrdinary : Bool := false
  applies1092f : Bool := false
  deriving Repr, FromJson, ToJson
def protectedCall (x : RiskPeriod) :=
  x.reason == .grantedCall && x.covered1092c4IgnoringOrdinary && !x.applies1092f
def daysReduced (foreign : Bool) (x : RiskPeriod) :=
  match x.reason with
  | .holderStatusLost | .issuerStatusLost => foreign
  | _ => !protectedCall x

-- For an ordinary continuous lot, enter inclusive spans; wash-sale
-- holding periods under §1223(3) are excluded from the acquisition date.
-- Use the union of spans in the statutory window, not the sum.
structure DividendWindow where
  acquired : Date
  exDay : Date
  through : Date
  preferred : Bool := false
  coveredDays : Nat := 0
  reduced : List RiskPeriod := []
  deriving Repr, FromJson, ToJson
def asHolding (x : DividendWindow) : DRD.Holding :=
  ⟨x.acquired,x.exDay,x.through,0,x.preferred && x.coveredDays > 366⟩
def holdingWithRisk (x : DividendWindow) (foreign : Bool) : DRD.Holding :=
  let h := asHolding x
  let first := max (civilDay h.acquired + 1) (civilDay h.exDividend - DRD.needed foreign h)
  let blocked := (x.reduced.filter (daysReduced foreign)).map (fun r => (civilDay r.first,civilDay r.last))
  let lost := if blocked.isEmpty then 0 else
    ((List.range' first (DRD.inRange foreign h)).filter
      (fun d => blocked.any (fun span => span.1 ≤ d && d ≤ span.2))).length
  {h with uncountableDaysInWindow := lost}
def regularWindow (x : DividendWindow) :=
  DRD.valid false (asHolding x) && x.reduced.all
    (fun r => r.first.valid && r.last.valid && r.first.stamp ≤ r.last.stamp)
def longWindow (x : DividendWindow) (foreign : Bool) :=
  regularWindow x && DRD.longEnough foreign (holdingWithRisk x foreign)

theorem covered_call_risk (f : Bool) (r : RiskPeriod) (h : r.reason = .grantedCall)
    (c : r.covered1092c4IgnoringOrdinary) :
    daysReduced f r = r.applies1092f := by simp [daysReduced,h,protectedCall,c]

structure LoanBank where
  currentDividend : Nat
  accumulatedDividend : Nat
  freddieThisYear : Nat
  otherCurrentStatementEP : Int
  freddieFromEPAfter1984 : Nat
  previouslyTreatedDistributed : Nat
  retainedAt19850101 : Int
  accumulatedChangeThroughPayment : Int
  nonCalendarYearAuthorized : Bool
  deriving Repr, FromJson, ToJson
def currentEP (x : LoanBank) := (x.otherCurrentStatementEP + x.freddieThisYear).toNat
def previousEP (x : LoanBank) := (x.retainedAt19850101 + x.accumulatedChangeThroughPayment).toNat
def leftFreddie (x : LoanBank) := x.freddieFromEPAfter1984-x.previouslyTreatedDistributed
def bankEligible (x : LoanBank) :=
  DRD.ratio x.freddieThisYear (currentEP x) x.currentDividend +
    DRD.ratio (leftFreddie x) (previousEP x) x.accumulatedDividend
def bankValid (x : LoanBank) :=
  x.previouslyTreatedDistributed ≤ x.freddieFromEPAfter1984 &&
  (x.currentDividend == 0 || (x.freddieThisYear ≤ currentEP x && x.currentDividend ≤ currentEP x)) &&
  (x.accumulatedDividend == 0 || (leftFreddie x ≤ previousEP x && x.accumulatedDividend ≤ previousEP x))

-- Adjustments are signed reversals of any §1059 amount included in
-- income; the other addbacks are the amounts actually subtracted.
structure IncomeLimit where
  income : Int
  nol172 : Nat := 0
  deducted199A : Nat := 0
  deducted243a1And245ab : Nat := 0
  deducted250 : Nat := 0
  reverse1059 : Int := 0
  capitalCarryback : Nat := 0
  gross20Percent : Nat := 0
  nominal65 : Nat := 0
  nominal50 : Nat := 0
  nominal250 : Nat := 0
  loss172WithoutLimit : Bool := false
  deriving Repr, FromJson, ToJson
def limitBase (x : IncomeLimit) :=
  x.income+x.nol172+x.deducted199A+x.deducted243a1And245ab+x.deducted250+x.reverse1059+x.capitalCarryback
def worksheet (x : IncomeLimit) : DRD.Worksheet :=
  ⟨limitBase x,x.gross20Percent,x.nominal65,x.nominal50,x.nominal250,x.loss172WithoutLimit⟩

inductive DeductionPart where
  | us243 | us245 | foreign245A
  deriving Repr, FromJson, ToJson, DecidableEq
structure Screening where
  part : DeductionPart
  grossDividend : Nat
  exempt501or521InEitherYear : Bool := false
  fhlb : Option LoanBank := none
  period : DividendWindow
  disjointRelatedPayments : Nat := 0
  disjointDiscAccumulatedTaxedOr995b1 : Nat := 0
  limits : IncomeLimit
  deriving Repr, FromJson, ToJson
def passesExempt (s : Screening) :=
  (s.fhlb.map bankEligible).getD (if s.exempt501or521InEitherYear then 0 else s.grossDividend)
def discBar (s : Screening) :=
  if s.part = .us243 then s.disjointDiscAccumulatedTaxedOr995b1 else 0
def screenValid (s : Screening) :=
  regularWindow s.period && s.disjointRelatedPayments + discBar s ≤ passesExempt s &&
  match s.fhlb with
  | none => true
  | some b => s.part == .us243 && bankValid b && b.currentDividend+b.accumulatedDividend == s.grossDividend
def remainingDividend (s : Screening) :=
  if longWindow s.period (s.part == .foreign245A) then
    passesExempt s - s.disjointRelatedPayments - discBar s else 0

def ordinaryWindow : DividendWindow :=
  { acquired := ⟨2025,1,1⟩, exDay := ⟨2025,2,16⟩, through := ⟨2025,2,16⟩ }
def overlappingRisk : DividendWindow :=
  let r : RiskPeriod := {first := ⟨2025,1,16⟩, last := ⟨2025,1,16⟩, reason := .relatedPosition}
  {ordinaryWindow with reduced := [r,{r with reason := .grantedCall}]}
def bankDividend : Screening :=
  {part := .us243, grossDividend := 300, exempt501or521InEitherYear := true,
   fhlb := some ⟨200,100,750,2250,900,300,1200,800,false⟩,
   period := ordinaryWindow, limits := {income := 100, nominal50 := 40}}
set_option maxRecDepth 20000 in
theorem count_each_day_once :
    DRD.counted false (holdingWithRisk ordinaryWindow false) = 46 ∧
    DRD.counted false (holdingWithRisk overlappingRisk false) = 45 ∧
    screenValid bankDividend ∧ remainingDividend bankDividend = 80 ∧
    remainingDividend {bankDividend with period := overlappingRisk} = 0 := by decide +kernel

def screenRows (s : Screening) : List Finding :=
  let q := s.part == .foreign245A
  let x := s.period
  let h := holdingWithRisk x q
  let ok := screenValid s
  let bank := ok && s.fhlb.isSome
  let b := s.fhlb.getD ⟨0,0,0,0,0,0,0,0,false⟩
  let l := s.limits
  let result := DRD.limit (worksheet l)
  let risk := fun r => ok && x.reduced.any (fun span => span.reason == r && daysReduced q span)
  let preferred := ok && !q && h.preferredDividendCoversOver366Days
  [[clause (ok ∧ s.exempt501or521InEitherYear) bank (.dollars 0),
    clause (¬ok) False (.review "Check bank earnings, dates and disjoint amounts within the eligible portion.")],
   shareIf bank (b.currentDividend*b.freddieThisYear) (currentEP b),
   amountIf bank b.freddieThisYear, amountIf bank (currentEP b),
   shareIf bank (b.accumulatedDividend*leftFreddie b) (previousEP b),
   amountIf bank (leftFreddie b), amountIf bank b.freddieFromEPAfter1984,
   amountIf bank b.previouslyTreatedDistributed, amountIf bank (previousEP b),
   balanceIf bank b.retainedAt19850101,
   amountIf bank (bankEligible b),
   instructionIf bank "Apply the §246(a)(2) bank definitions and accounting period.",
   instructionIf bank "The payer is a Federal Home Loan Bank.",
   instructionIf bank "Use dividends from the Federal Home Loan Mortgage Corporation.",
   [clause bank b.nonCalendarYearAuthorized (.instruction "Use the calendar year.")],
   amountIf bank (currentEP b), amountIf bank b.freddieThisYear, balanceIf bank b.otherCurrentStatementEP,
   [clause True l.loss172WithoutLimit (.signedDollars (limitBase l)),
    clause True False (.dollars (result.large+result.small+result.section250))],
   instructionIf l.loss172WithoutLimit "Allow the nominal deductions without the taxable-income ceiling.",
   amountIf (!l.loss172WithoutLimit) result.section250,
   amountIf (!l.loss172WithoutLimit) result.large, amountIf (!l.loss172WithoutLimit) result.small,
   amountIf ok (remainingDividend s),
   [clause (ok ∧ ¬DRD.longEnough q h) False (.dollars 0)],
   amountIf ok s.disjointRelatedPayments,
   instructionIf preferred "Use the preferred-stock rule for distributions covering more than 366 days.",
   [clause preferred False (.days 90)], [clause preferred False (.days 181)],
   [clause ok False (.days (DRD.counted q h))],
   [clause ok False (.days (DRD.inRange q h))],
   instructionIf ok "Exclude the §1223(3) wash-sale holding period.",
   [clause ok False (.days h.uncountableDaysInWindow)],
   instructionIf (risk .putContractOrOpenShort) "Exclude the put, contract or open short period.",
   instructionIf (risk .grantedCall) "Exclude the written option period.",
   instructionIf (risk .relatedPosition) "Exclude the diminished-risk period.",
   instructionIf (ok && x.reduced.any protectedCall) "Disregard qualifying covered calls outside §1092(f).",
   instructionIf q "Use the special holding and status rules for §245A.",
   [clause (q ∧ ok) False (.days (DRD.counted true h))],
   [clause q False (.days 365)], [clause q False (.days 731)],
   instructionIf q "Ignore the preferred-stock substitution.",
   instructionIf q "Count only days on which both statuses hold.",
   instructionIf (risk .issuerStatusLost) "Omit days the issuer is not a specified foreign company.",
   instructionIf (risk .holderStatusLost) "Omit days the recipient lacks U.S.-shareholder status.",
   amountIf (s.part == .us243 && ok) (discBar s)]
end TaxLaw.CorporateEarningsLaw
