import TaxLaw.CropBook
import TaxLaw.TipReturn
namespace TaxLaw.Growers
open Lean
open TaxCode.Individual Personal

-- One full-year resident farmer, ordinary positive net SE income
-- with the same federal/state basis. No farm optional method, income
-- averaging, inventory or losses requiring another worksheet.
structure Farm where
  before : Input
  farmerIsSpouse : Bool
  seller : Exchange
  reported : Notice
  outsideSales : Nat
  expensesBeforeHalfSE : Nat
  allocableWagesIncluded : Nat
  property : List QBI.Asset
  directAllocation? : Option Costs
  cashFarmNoSpecialMethodsAllocationsAndAllAmountsQualifiedConfirmed : Bool
  deriving Repr, FromJson, ToJson

def totalSales (f : Farm) := f.outsideSales+described f.reported.kind
def singleTrade (f : Farm) : SoleTips.Trade :=
  ⟨f.before,f.farmerIsSpouse,totalSales f,[],f.expensesBeforeHalfSE,
    true,true,f.allocableWagesIncluded,f.property⟩

def completeCash (p : Payment) :=
  match p with
  | .dividend x => Patron.patronage x && x.writtenNoticeFace+x.otherPropertyAtFairValue == 0
  | .perUnit yes _ face _ => yes && face == 0
  | .other => false

def admissible (f : Farm) :=
  let t := f.reported
  f.cashFarmNoSpecialMethodsAllocationsAndAllAmountsQualifiedConfirmed &&
    SoleTips.usable (singleTrade f) && f.seller.source.patronage && !f.seller.unrelatedBusiness511 &&
    (t.yearCoop == 2024 || t.yearCoop == 2025) && t.paymentReceived.year == 2025 &&
    t.payee == .nonCorporate && !t.payeeNonpatronage && completeCash t.kind && calendar t &&
    (t.writtenAllocation == 0 || commonYear t == some 2025) &&
    t.awardAndQualifiedAmountsOnFormOrAttachment &&
    qualifying f.seller t == t.qualifiedPortionOfPayment &&
    designated f.seller t == t.writtenAllocation &&
    100*described t.kind ≤ f.seller.source.otherwise1382 &&
    100*t.deductionAttributable ≤ allowable f.seller.cooperative false f.seller.source

def expenses (f : Farm) (p : Prepared) : Costs :=
  ⟨f.expensesBeforeHalfSE + (SoleTips.partOfSE (singleTrade f) p).toNat,f.allocableWagesIncluded⟩
def portion (f : Farm) (p : Prepared) :=
  assigned (qualifying f.seller f.reported) (totalSales f) (expenses f p) f.directAllocation?
def crop (f : Farm) (p : Prepared) :=
  block (totalSales f) (qualifying f.seller f.reported) (expenses f p) (portion f p) f.property
def claim (f : Farm) (p : Prepared) (n : Nat) :=
  QBI.withBook (SoleTips.seed (singleTrade f)) (some (book (crop f p) n))

theorem one_state_tax (f : Farm) (p : Prepared) (m n : Nat) (i j : Bool) :
    let first := claim f p m
    let other := claim f p n
    let us := federal first p i
    let alt := federal other p j
    (finish first p us).california = (finish other p alt).california ∧
    us.line.agi = alt.line.agi ∧ us.line.seTax = alt.line.seTax :=
  ⟨QBI.still_california _ _ _ _ _ _,rfl,rfl⟩

structure Joint where
  cooperativeCents : Balance
  qualifiedPayment : Nat
  allocatedCost : Costs
  grossFarm : Nat
  afterHalfSE : Int
  notified : Nat
  lostNotCarried : Nat
  owner : Output
  deriving Repr, ToJson

def result (f : Farm) (b : Balance) (p : Prepared) (v : Output) (d : QBI.Deduction) :=
  let award := designated f.seller f.reported
  Joint.mk b (qualifying f.seller f.reported) (portion f p) (totalSales f)
    (earnings (totalSales f) (expenses f p)) award (award-d.cooperativeG) v

def file (f : Farm) : Except String Joint := do
  let b ← distribute f.seller
  if !admissible f then
    throw "Review farm payment, notice dates, 1099-PATR, 2025 award, QBI or duplicate items. Different payment and notice years require review."
  let p ← prepare (SoleTips.seed (singleTrade f))
  if !proper (totalSales f) (qualifying f.seller f.reported) (expenses f p) (portion f p) then
    throw "Reconcile expenses (including the adjustment for SE tax) and allocated wages."
  let v ← Personal.calculate (claim f p (designated f.seller f.reported))
  match v.federal.audit.qualifiedBusinesses? with
  | none => throw "Missing business worksheet."
  | some d =>
    if f.directAllocation?.isNone && (d.before:Int) ≥ B.qbiThreshold p.h.filing then
      throw "The ratable safe harbor requires income under the threshold. Supply a reviewed allocation."
    return result f b p v d
end TaxLaw.Growers
