import TaxLaw.RetirementRules
namespace TaxLaw.RetirementLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
theorem wage_tax_from_both (x : Return409) (v : Remuneration.Result) (ok : deferredReturn x = .ok v) :
    ReturnPosting x v ∧
    Gives .nonqualified (.total x.arrangement) (.total (v.event.wageAddition,v.event.fedAdditional)) ∧
    Gives .state409 (.total x.arrangement) (.total (v.event.wageAddition,v.event.caAdditional)) := by
  have q := wage_in_both_additions_separate x v ok
  have f := (premium_added_to_percentage ..).mpr q.2.1
  have c := (premium_added_to_percentage ..).mpr q.2.2.1
  exact ⟨q, (entered ..).mpr (liftRule .total f), (entered ..).mpr (liftRule .total c)⟩

def TwoPensionReadings (x : BeneficiaryReturn) (v : RecipientTax) :=
    SalariedBeneficiary x v ∧
    Gives .paidToEmployee (.pair x.plans) (.pair v.assessed) ∧
    Gives .statePayment (.pair x.plans) (.pair v.assessed) ∧
    v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax

theorem inherited_and_elected (x : BeneficiaryReturn) (v : RecipientTax) :
    wageAndPension x = .ok v ↔ TwoPensionReadings x v := by
  rw [two_returns_through_ordinary]
  refine ⟨fun h => ?_, fun h => h.1⟩
  have ok := liftRule .pair ((two_schedules_one_method ..).mpr h.2.1)
  refine ⟨h,(entered ..).mpr ok,(entered ..).mpr ok,?_⟩
  obtain ⟨r,_,_,_,hv⟩ := h.2.2
  rw [hv]
  exact (line16_and_minimum ..).1

def QCDReadings (x : IRACharityReturn) (v : QCDReturn) :=
   JointGift x v ∧ Gives .savingsTrust (.gift x.gift) (.gift (some v.gift)) ∧
     Gives .savingsTrust (.required (donationFacts x)) (.required v.due) ∧
     Gives .missedPlan (.charge (planShortfall x v.due.2)) (.charge (some v.missed)) ∧
     v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax ∧
     v.pendingToAprilCents+v.missed.missedCents=v.due.2-x.gift.gift.amount*100

theorem counted_once_toward_minimum (x : IRACharityReturn) (v : QCDReturn) :
    charityDue x = .ok v ↔ QCDReadings x v := by
  rw [income_itemization_and_excise]
  refine ⟨fun h => ?_, fun h => h.1⟩
  have b := two_due_years_one_balance x v h
  exact ⟨h, (entered ..).mpr (liftRule .gift h.2.1),
            (entered ..).mpr (liftRule .required h.2.2.1),
            (entered ..).mpr (liftRule .charge h.2.2.2.1), b.1,b.2.1⟩

def EmployerReadings (x : SponsorReturn) (v : SponsorResult) :=
   CompanyPension x v ∧
   ∃ r, Gives .reversion (.replacePlan x.termination) (.replacePlan (r,v.federalExciseCents)) ∧
        (r ↔ MinimumTransfer x.termination) ∧
        (r → v.federalExciseCents=20*v.taxableCash)

theorem sponsor_receipt_at_lower_rate (x : SponsorReturn) (v : SponsorResult) :
   sponsorBooks x = .ok v ↔ EmployerReadings x v := by
  rw [employer_receipt_once]
  refine ⟨fun h => ⟨h,?_⟩, fun h => h.1⟩
  obtain ⟨r,d,t,_,_,_,paid,_⟩ := h
  obtain ⟨_,_,agree,lower,_⟩ := (additional_thirty_points ..).mp t
  exact ⟨r,(entered ..).mpr (liftRule .replacePlan t),agree,fun live =>
         paid ▸ lower (Or.inl (agree.mp live))⟩

theorem all_violations_to_4979A (x : AllocationToWorker) :
    let result := Reply.allot (allocationCosts x)
    Gives .forbidden (.allot x) result ∧
      match x with
      | .sold _ => Gives .esop (.allot x) result ∧ ¬Gives .donated (.allot x) result
      | .bequest .. => Gives .donated (.allot x) result ∧ ¬Gives .esop (.allot x) result := by
  cases x <;> simp only [entered] <;> exact ⟨rfl,rfl,by intro no; cases no⟩
end TaxLaw.RetirementLaw
