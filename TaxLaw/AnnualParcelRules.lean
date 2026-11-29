import TaxLaw.MovingRules
namespace TaxLaw.RealLaw
open Lean
open CountyCharge (RollAndPayments Result)
def annualCodes := [Code.adjusted,.appraisal,.fullRatio,.general,.bond,.roll,.order,
                    .homeowner,.first,.second,.paid,.deductible,.omitted]
def careCodes := [Code.familyDefinition,.homeowner]
def CareAdmitted (x : Away) :=
  Gives .homeowner (.care x) (.care true) ∧
  Gives .homeowner (.occupy (admission x)) (.occupy true) ∧
  ∀ t ∈ x.tenants, Gives .familyDefinition (.relative t) (.relative true)
theorem hospitalized (x : Away) (h : retainedDuringCare x) : CareAdmitted x := by
  refine ⟨?_,?_,?_⟩
  · rw [entered];exact liftRule Reply.care (congrArg some h)
  · rw [entered];exact liftRule Reply.occupy (congrArg some h)
  intro t m
  have named := ((continuous_occupancy x true).mp (congrArg some h)).mp rfl |>.2.2.2 t m
  have yes := (named_kin t true).mpr (by simp [named])
  rw [entered]; exact liftRule Reply.relative yes

def AppliedReceipts (x : RollAndPayments) (v : Result) :=
  (∀ r ∈ x.paidToCollector,
     Gives .paid (.taxes (generalTax r)) (.taxes (allowedBasic r)) ∧
     Gives .deductible (.taxes (generalTax r)) (.taxes (allowedBasic r)) ∧
     Gives .paid (.taxes (special r)) (.taxes (allowedExtra r)) ∧
     Gives .deductible (.taxes (special r)) (.taxes (allowedExtra r))) ∧
  ∃ l, x.owner.localTaxes? = some l ∧
     Gives .omitted (.stateColumn (Parcel.addProperty x.paidToCollector l))
           (.stateColumn (stateColumn l+v.paid.propertyEligibleDollars))
def LevyAndPayments (x : RollAndPayments) (v : Result) (o : Bool) (u : Realty.Occupation) (t : Realty.FilingTime) :=
  let b := v.paid.bill
  Gives .adjusted (.factor x.plan.assessment) (.factor b.factoredCents) ∧
  Gives .appraisal (.minimum (assessedYear x)) (.minimum b.assessedCents) ∧
  Gives .homeowner (.ordinary (dwellingOf x.plan.lien o u t)) (.ordinary b.exemptCents) ∧
  Gives .fullRatio (.ratio 2025) (.ratio 100) ∧ Gives .general (.full true) (.full 100) ∧
  Gives .bond (.basicRate 100) (.basicRate (basicLevy x v).ratePPM) ∧
  Gives .order (.order (countyOrder x)) (.order (basicLevy x v).discardOddCent) ∧
  Gives .roll (.cents (basicLevy x v)) (.cents b.basicCents) ∧
  Gives .first (.installment (personalRoll x v)) (.installment (v.firstDue,v.firstCents)) ∧
  Gives .second (.installment (personalRoll x v)) (.installment (v.secondDue,v.secondCents)) ∧
  AppliedReceipts x v ∧ EnteredOnRoll x v o u t ∧ MatchedOutlays x v
theorem annual_paid_tax (x : RollAndPayments) (v : Result) (o : Bool) (u : Realty.Occupation)
    (t : Realty.FilingTime) (own : x.plan.relief = .ordinary o u t)
    (ok : CountyCharge.file x = .ok v) : LevyAndPayments x v o u t := by
  have levied := roll_of_record _ _ _ _ _ own ok
  have cash := unique_payments _ _ ok
  have ⟨home,a,b,_,basic,_,_,one,two⟩ := levied
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,levied,cash⟩
  · rw [entered];exact liftRule Reply.factor (congrArg some a)
  · rw [entered];exact liftRule Reply.minimum (congrArg some b)
  · rw [entered];exact liftRule Reply.ordinary home
  · rw [entered];rfl
  · rw [entered];rfl
  · rw [entered];rfl
  · rw [entered];rfl
  · rw [entered];exact liftRule Reply.cents (congrArg some basic.symm)
  · rw [entered];exact liftRule Reply.installment (congrArg some one)
  · rw [entered];exact liftRule Reply.installment (congrArg some two)
  obtain ⟨get,_,l,e,_,s,_⟩ := cash
  refine ⟨?_,l,e,?_⟩
  · intro r k
    have ⟨j,w⟩ := get r k
    refine ⟨?_,?_,?_,?_⟩ <;> rw [entered]
    · exact liftRule Reply.taxes j
    · exact liftRule Reply.taxes j
    · exact liftRule Reply.taxes w
    · exact liftRule Reply.taxes w
  · rw [entered];exact liftRule Reply.stateColumn (congrArg some s)
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
end TaxLaw.RealLaw
