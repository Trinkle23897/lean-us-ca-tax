import TaxLaw.Paycheck
import TaxLaw.BusinessDeduction
namespace TaxLaw.SoleTips
open Lean
open TaxCode.Individual

-- Single Schedule C, employee wages possible, but all claimed
-- tips belong to ONE operator and ONE non-SSTB. Allocated trade
-- deductions outside Schedule C are limited here to §164(f).
structure Trade where
  before : Personal.Input
  operatorIsSpouse : Bool
  grossOtherThanListedReceipts : Nat
  customerPayments : List ExtraPay.Tip
  scheduleCExpenses : Nat
  eligibleW2UBIAAndExpensesConfirmed : Bool
  entireClaimOneQualifiedBusinessAndNoOtherAdjustments : Bool
  w2ProperlyAllocableTimely : Nat
  property : List QBI.Asset
  deriving Repr, FromJson, ToJson

def gross (q : Trade) :=
  q.grossOtherThanListedReceipts + (q.customerPayments.map ExtraPay.Tip.retained).sum
def profit (q : Trade) : Int := (gross q : Int)-q.scheduleCExpenses
def qualifyingSSN (q : Trade) :=
  let e := q.before.elections
  e.earnerEmploymentSSN && (if q.operatorIsSpouse then e.spouseEmploymentSSN else e.headEmploymentSSN)
def usable (q : Trade) :=
  let x := q.before
  let h := x.base.household
  let c := x.base.california
  q.eligibleW2UBIAAndExpensesConfirmed && q.entireClaimOneQualifiedBusinessAndNoOtherAdjustments &&
    !q.customerPayments.any (·.specifiedServiceBusiness) &&
    h.seIncome == 0 && h.qbi == 0 && h.qualifiedTips == 0 &&
    (h.filing == .single || h.filing == .mfj || h.filing == .hoh) &&
    (!q.operatorIsSpouse || h.filing == .mfj) &&
    x.selfEmployment?.isNone && x.businessDeduction?.isNone &&
    c.preferences.business.isNone && c.residence.source?.isNone &&
    x.child.isNone && !Personal.has2555 x && !x.elections.specifiedServiceBusiness &&
    x.elections.qbiWages + x.elections.qbiUnadjustedPropertyBasis == 0 &&
    q.w2ProperlyAllocableTimely ≤ q.scheduleCExpenses && profit q ≥ 0

def seed (q : Trade) : Personal.Input :=
  let x := q.before
  let h := {x.base.household with seIncome := profit q}
  let isPair := h.filing == .mfj
  let c := x.base.california
  let j : SE.Work := ⟨if q.operatorIsSpouse then .spouse else .first,gross q,false⟩
  let ca := if isPair then c else {c with preferences :=
      {c.preferences with business := some { grossReceipts := gross q,taxableBusinessIncome := profit q - A.halfSeTax h }}}
  {x with base := {x.base with household := h,california := ca},selfEmployment? := if isPair then some j else none}

def partOfSE (q : Trade) (p : Personal.Prepared) : Int :=
  (p.events.selfEmployment?.map SE.adjustment).getD (A.halfSeTax (seed q).base.household)
def net (q : Trade) (p : Personal.Prepared) : Int := profit q-partOfSE q p
def approved (q : Trade) (p : Personal.Prepared) :=
  if qualifyingSSN q then ExtraPay.qualifying ⟨q.customerPayments,some (net q p)⟩ else 0

def tips224 (q : Trade) (p : Personal.Prepared) (m : Int) : Int :=
  B.tipsDeduction {p.h with qualifiedTips := approved q p} m (Personal.deductions (seed q) 0 false)

theorem within_net (q : Trade) (p : Personal.Prepared) (m : Int) :
    0 ≤ tips224 q p m ∧ tips224 q p m ≤ min 25000 (max 0 (net q p)) ∧
      (qualifyingSSN q = false → tips224 q p m = 0) := by
  have a := ExtraPay.separate_business ⟨q.customerPayments,some (net q p)⟩ (net q p) rfl
  cases h : qualifyingSSN q <;> simp [tips224,B.tipsDeduction,B.tipsReduction,approved,h] <;> grind
end TaxLaw.SoleTips
