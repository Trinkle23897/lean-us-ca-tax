import TaxLaw.ProcedureForAMember
namespace TaxLaw.MembersLaw
open Lean
open PassThrough StateOwner

/-! One calendar year, two unrelated 35-year-old single active general
partners of an LLC taxed as a partnership. No corporate, exempt,
publicly traded, combined or other statuses. One entirely California
non-SSTB trade. Net ordinary profits and expenses split equally with
substantial economic effect, including any tax payment. -/
structure Person where
  resident : Bool
  earnedWages : Nat
  californiaWages : Nat
  guaranteedServices : Nat
  consents : Bool
  taxedTwice : Option Reciprocal.Overlap
  previousCredits : List PteLedger.Lot
  deriving Repr,ToJson,FromJson

structure TwoMembers where
  annualGrossReceiptsAllLocal : Nat
  netAfterGuaranteesBeforeAnnualTaxFeeOrPte : Nat
  first : Person
  second : Person
  priorPteTax : Nat
  payments : PteLedger.Evidence
  equalAllocationsAllLocalAndNoCOGSOrTiersConfirmed : Bool
  timelyTaxAndFeePaidAllDeductionsAndNoSpecialSourcingConfirmed : Bool
  bothActiveGeneralPartnersPersonalFactsCreditsAndOverlapConfirmed : Bool
  deriving Repr,ToJson,FromJson

def company (x : TwoMembers) :=
  let q := facts x.annualGrossReceiptsAllLocal
  {q with paidTimelyFee := fee q}
def stateGrossShare (x : TwoMembers) :=
  (x.netAfterGuaranteesBeforeAnnualTaxFeeOrPte - fee (company x))/2
def namedShare (p : Person) (x : TwoMembers) : Share :=
  ⟨.individual,p.consents,stateGrossShare x,p.guaranteedServices⟩
def requested (x : TwoMembers) (paid : Nat) (timely : Bool) : EntityElection :=
  ⟨.partnership,true,true,false,false,[namedShare x.first x,namedShare x.second x],timely,x.priorPteTax,paid⟩
def estimated (x : TwoMembers) := amount (netAmount (requested x 0 false))
def paidPeriod (x : TwoMembers) (a : PteLedger.Assessment) : PteLedger.Annual :=
  {yearWith false 2025 with
    facts := requested x a.firstByDeadline a.originalElectionFiled,
    otherTaxAndFees := limitedTax (company x)+fee (company x)}

def validOwner (p : Person) :=
   60000 ≤ p.earnedWages && p.californiaWages ≤ p.earnedWages &&
     p.previousCredits.all (fun c => !c.newerProvision && c.firstOwnerYear<2025) &&
     p.taxedTwice.all (fun c => Reciprocal.recognized c.authority && Reciprocal.reasonable c.tax &&
       c.adjustedIncomeTaxedThere > 0 && !c.authority.californiaGroupNonresident &&
       !c.authority.otherStateGroup18535Return)

def matched (x : TwoMembers) :=
  x.equalAllocationsAllLocalAndNoCOGSOrTiersConfirmed &&
  x.timelyTaxAndFeePaidAllDeductionsAndNoSpecialSourcingConfirmed &&
  x.bothActiveGeneralPartnersPersonalFactsCreditsAndOverlapConfirmed &&
  validOwner x.first && validOwner x.second &&
  x.annualGrossReceiptsAllLocal ≥ x.netAfterGuaranteesBeforeAnnualTaxFeeOrPte +
       x.first.guaranteedServices+x.second.guaranteedServices &&
  x.annualGrossReceiptsAllLocal%2 == 0 && x.netAfterGuaranteesBeforeAnnualTaxFeeOrPte%2 == 0

structure EntityBook where
  operating : Charges
  datedPayments : PteLedger.Assessment
  election : PteLedger.Summary
  deductibleStateTaxesEach : Nat
  stateOrdinaryEach : Nat
  federalOrdinaryEach : Nat
  firstCredit : Nat
  secondCredit : Nat
  deriving Repr,ToJson

def memberAward (x : TwoMembers) (p : Person) (binding : Bool) :=
  if binding then amount (consentingAmount (namedShare p x)) else 0

def makeBook (x : TwoMembers) (l : Charges) (a : PteLedger.Assessment) (t : PteLedger.Summary) : EntityBook :=
  let writeoff := (a.paidDuring2025+l.annual)/2
  ⟨l,a,t,writeoff,stateGrossShare x,stateGrossShare x-writeoff,
    memberAward x x.first t.result.bindingElection,memberAward x x.second t.result.bindingElection⟩

def supportBook (x : TwoMembers) (l : Charges) (a : PteLedger.Assessment) (t : PteLedger.Summary) :=
  PteLedger.noMiscash x.payments && l.annual==800 && a.totalDesignated==t.result.additionalTax &&
    a.paidThroughBalanceDeadline≥t.result.additionalTax && a.paidDuring2025 % 2 == 0 &&
    2*stateGrossShare x + l.feeDue == x.netAfterGuaranteesBeforeAnnualTaxFeeOrPte &&
    l.annual+a.paidDuring2025 < 2*stateGrossShare x

def books (x : TwoMembers) : Except String EntityBook := do
  if !matched x then throw "Verify 2025 partners, guarantees, all-California receipts, equal expenses, deduction and credit evidence"
  let some l := accountFirm (some .llc) (company x) | throw "Review LLC tax and fee"
  let a ← PteLedger.check x.priorPteTax (estimated x) x.payments
  let some t := electPeriod false (paidPeriod x a) | throw "Review election period and formation"
  if !supportBook x l a t then
    throw "Reconcile actual payments, unpaid tax or unapplied cash, receipts, positive profit and equal whole dollar shares"
  return makeBook x l a t

theorem entity_entries (x : TwoMembers) (v : EntityBook) (ok : books x = .ok v) :
    matched x ∧ accountFirm (some .llc) (company x) = some v.operating ∧
    PteLedger.check x.priorPteTax (estimated x) x.payments = .ok v.datedPayments ∧
    electPeriod false (paidPeriod x v.datedPayments) = some v.election ∧
    supportBook x v.operating v.datedPayments v.election ∧
    v = makeBook x v.operating v.datedPayments v.election := by
  unfold books at ok
  dsimp only at ok
  cases m : matched x <;> simp only [m,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
  · cases ok
  cases a : accountFirm (some .llc) (company x) <;> simp only [a] at ok
  · cases ok
  rename_i l
  cases g : PteLedger.check x.priorPteTax (estimated x) x.payments <;> simp only [g,Bind.bind,Except.bind] at ok
  · cases ok
  rename_i p
  cases h : electPeriod false (paidPeriod x p) <;> simp only [h] at ok
  · cases ok
  rename_i q
  cases s : supportBook x l p q <;> simp only [s,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
  · cases ok
  cases ok
  exact ⟨rfl,rfl,rfl,h,s,rfl⟩

end TaxLaw.MembersLaw
