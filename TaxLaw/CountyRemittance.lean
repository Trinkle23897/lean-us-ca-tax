import TaxLaw.CountyPosting
namespace TaxLaw.CountyCharge
open Lean
open California

structure RollAndPayments where
  plan : Plan
  owner : Personal.Input
  paidToCollector : List Parcel.Remitted
  stillInEscrow : Nat
  personalAssessmentAndSeparateReceiptTotalsVerified : Bool
  deriving ToJson, FromJson, Repr

structure Result where
  firstDue : Date
  secondDue : Date
  firstCents : Nat
  secondCents : Nat
  deductiblePaidCents : Nat
  paid : Parcel.PaidHome
  deriving ToJson, Repr

def receipts (x : RollAndPayments) : Parcel.HomePayments :=
  ⟨x.plan.lien,x.owner,x.paidToCollector,x.stillInEscrow,
    x.personalAssessmentAndSeparateReceiptTotalsVerified⟩

def showOnRoll (x : RollAndPayments) (r : Parcel.PaidHome) : Result :=
  let (a,b) := Property.installments r.bill.totalCents 0 x.plan.oddCentToSecond false
  ⟨Secured.dueDate false,Secured.dueDate true,a,b,Parcel.paidEligible x.paidToCollector,r⟩

def file (x : RollAndPayments) : Except String Result := do
  let b ← extend x.plan
  let p ← Parcel.paidAgainst (receipts x) b
  return showOnRoll x p

theorem sum_before_rounding (ledger : SALT.Ledger) (xs : List Parcel.Remitted) :
    (Parcel.addProperty xs ledger).domesticRealOther =
      (100*ledger.domesticRealOther + Parcel.paidEligible xs+50)/100 := by
  simp only [Parcel.addProperty,Parcel.paidDollars]; omega

theorem payment_columns (x : RollAndPayments) (paid : Parcel.PaidHome) :
    let r := showOnRoll x paid
    r.firstDue = ⟨2025,11,1⟩ ∧ r.secondDue = ⟨2026,2,1⟩ ∧
    r.firstCents + r.secondCents = r.paid.bill.totalCents := by
  exact ⟨rfl,rfl, Property.installments_preserve _ 0 _ _⟩

theorem entered_and_paid (x : RollAndPayments) (b : Property.Bill) (p : Parcel.PaidHome)
    (cleared : Parcel.paidAgainst (receipts x) b = .ok p) :
    p.bill = b ∧ p.propertyEligibleDollars = (Parcel.paidEligible x.paidToCollector+50)/100 ∧
    ∃ ledger, x.owner.localTaxes? = some ledger ∧
      Personal.calculate {x.owner with localTaxes? := some (Parcel.addProperty x.paidToCollector ledger)} = .ok p.owner := by
  unfold Parcel.paidAgainst receipts at cleared
  dsimp only at cleared
  cases l : x.owner.localTaxes? with
  | none => simp [l,throw,throwThe] at cleared
  | some ledger =>
    rw [l] at cleared
    dsimp only at cleared
    split at cleared
    · simp [Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at cleared
    · cases z : Personal.calculate {x.owner with localTaxes? := some (Parcel.addProperty x.paidToCollector ledger)} <;>
        simp [Bind.bind,Except.bind,z] at cleared
      cases cleared
      exact ⟨rfl,rfl,ledger,rfl,z⟩

theorem complete_receipt (x : RollAndPayments) (r : Result) (ok : file x = .ok r) :
    extend x.plan = .ok r.paid.bill ∧ r.firstCents+r.secondCents = r.paid.bill.totalCents ∧
    r.paid.propertyEligibleDollars = (r.deductiblePaidCents+50)/100 ∧
    (∀ rate ∈ x.plan.outstandingDebts, constitutional rate) := by
  unfold file at ok
  cases b : extend x.plan with
  | error _ => simp [b,Bind.bind,Except.bind] at ok
  | ok t =>
    cases p : Parcel.paidAgainst (receipts x) t <;> simp [b,p,Bind.bind,Except.bind] at ok
    cases ok
    obtain ⟨eq,h,_⟩ := entered_and_paid _ _ _ p
    exact ⟨by change .ok t = Except.ok _; rw [←eq]; rfl,(payment_columns _ _).2.2,h,(allowable _ _ b).1⟩

def school : Debt :=
  ⟨⟨2016,11,8⟩,true,true,200,110,some ⟨true,true,true,true,true,true⟩,true,320⟩

def generalBond : Debt := ⟨⟨2008,11,4⟩,true,true,300,200,none,false,450⟩

def annualPlan (combined oddOrder : Bool) : Plan :=
  ⟨.newlyEstablished 1631931,1700000,.ordinary true .principal .carried,
    [school,generalBond],[3105],combined,if oddOrder then some ⟨2020,true,false⟩ else none,false,true⟩

-- Synthetic outlays on the specified 2025–26 secured roll.
-- They are supplied independently and checked against the bill.
def paidCase (combined oddOrder : Bool) : RollAndPayments :=
  let basic := if oddOrder then 1624930 else 1624931
  let debt := if combined then (if oddOrder then 125120 else 125119)
              else if oddOrder then 125116 else 125118
  let charge := if oddOrder then 3104 else 3105
  let onFirst := if combined && !oddOrder then 1553 else if !combined && oddOrder then 1550 else 1552
  let a : Parcel.Remitted := ⟨⟨2025,12,1⟩,812465,62560,0,onFirst⟩
  let z : Parcel.Remitted := ⟨⟨2025,12,31⟩,basic-812465,debt-62560,0,charge-onFirst⟩
  let l := SALT.Ledger.mk true 8000 [] 0 0 none .income 0 0 none 0
  ⟨annualPlan combined oddOrder,{Cases.baseline with localTaxes? := some l},[a,z],0,true⟩
end TaxLaw.CountyCharge
