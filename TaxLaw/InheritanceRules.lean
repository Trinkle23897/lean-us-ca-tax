import TaxLaw.RealRules
namespace TaxLaw.RealLaw
open Lean
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence ⟨c,some true,q⟩ = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
def inheritedCodes := [Code.ownership,.unchanged,.spouse,.inheritedProperty,.death,.gift,.disposition,
                         .personalDisposition,.holding,.capital,.personalCharacter,.home,.stateHome]
def basisAct (p : Wealth.Parcel) := if deathForm p then Code.death else .gift
def TaxedSale (x : Passage) (v : Sold) :=
  let t := x.lot.title
  let b := v.incomeTaxBasis
  let g := Gain.mk v.recognizedGain true v.longTerm
  Gives .ownership (.fee t) (.fee true) ∧
  Gives .unchanged (.nominal t) (.nominal false) ∧ Gives .spouse (.marriage t) (.marriage false) ∧
  Gives .inheritedProperty (.family t) (.family v.assessmentAtReceipt) ∧
  (ordinaryFile t → Gives .earlyFamily (.family t) (.family v.assessmentAtReceipt)) ∧
  Gives (basisAct x.lot) (.acquisition x.lot) (.acquisition b) ∧
  Gives .personalDisposition (.underO x.lot) (.underO b) ∧
  Gives .disposition (.realized (saleValue x b)) (.realized v.recognizedGain) ∧
  Gives .personalDisposition (.realized (saleValue x b)) (.realized v.recognizedGain) ∧
  Gives .holding (.duration (duration x)) (.duration v.longTerm) ∧
  Gives .personalCharacter (.duration (duration x)) (.duration v.longTerm) ∧
  Gives .capital (.gainClass g) (.gainClass (gainBook x v)) ∧
  Gives .personalCharacter (.gainClass g) (.gainClass (gainBook x v)) ∧
  Gives .home (.exclusion (newSale x b)) (.exclusion (earned v.recognizedGain)) ∧
  Gives .stateHome (.exclusion (newSale x b)) (.exclusion (earned v.recognizedGain)) ∧
  Matched x v
theorem separate_taxes_on_same_home (x : Passage) (v : Sold) (ok : passAndSell x = .ok v) :
    TaxedSale x v := by
  have title := (passage_trace x v ok).1
  have byTransfer : Realty.presumptive x.lot.title := by grind [unitSold]
  obtain ⟨p,m,s⟩ := (event_priority _).mp byTransfer
  have matchV := full_passage _ _ ok
  obtain ⟨a,b,hold,gain,excl,_⟩ := full_passage _ _ ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,matchV⟩
  · rw [entered]; exact liftRule Reply.fee (congrArg some p)
  · rw [entered]; exact liftRule Reply.nominal (congrArg some s)
  · rw [entered]; exact liftRule Reply.marriage (congrArg some m)
  · rw [entered]; exact liftRule Reply.family a
  · intro h; rw [entered]
    exact liftRule Reply.family ((old_and_new _ h).trans a)
  · unfold basisAct
    cases d : deathForm x.lot <;> rw [d] at b <;>
        rw [entered] <;> exact liftRule Reply.acquisition b
  · rw [entered]; exact liftRule Reply.underO b
  · rw [entered]; exact liftRule Reply.realized gain
  · rw [entered]; exact liftRule Reply.realized gain
  · rw [entered]; exact liftRule Reply.duration hold
  · rw [entered]; exact liftRule Reply.duration hold
  · rw [entered]; exact liftRule Reply.gainClass (congrArg some (on_the_return x v))
  · rw [entered]; exact liftRule Reply.gainClass (congrArg some (on_the_return x v))
  · rw [entered]; exact liftRule Reply.exclusion (excl false)
  · rw [entered]; exact liftRule Reply.exclusion (excl true)
end TaxLaw.RealLaw
