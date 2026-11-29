import TaxLaw.AssetCharacterRules
namespace TaxLaw.AssetCharacterLaw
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
def needed : List Code := [.kind,.netting,.patents,.specialAssets,.companyAssets,.equipment]
def SaleClassification (p : Invention) (r : Return) :=
 Computed p r ∧ ∃ b, Compared p r b ∧
   Gives .kind (.asset (what p)) (.asset (!p.createdOrReferenceBasis)) ∧
   Gives .specialAssets (.asset (what p)) (.asset true) ∧
   (∀ q, p.patentRights=some q → Gives .patents (.patent q) (.patent b))

theorem seller_and_loss (p : Invention) (r : Return) :
 invention p=.ok r ↔ SaleClassification p r := by
 constructor
 · intro h
   obtain ⟨b,t⟩:= same_difference p r h
   refine ⟨(accounting ..).mp h,b,t,?_,?_,?_⟩
   · exact (entered ..).mpr (liftRule .asset (different_work false p))
   · exact (entered ..).mpr (liftRule .asset (different_work true p))
   · intro q hq
     have ok : patent q=some b := by simpa [patentRule,hq] using t.1
     exact (entered ..).mpr (liftRule .patent ok)
 · intro h
   exact (accounting ..).mpr h.1

def ProductionChange (q : Machinery) :=
 Gives .equipment (.equipment q) (.equipment (machinery true q)) ∧
 Gives .oldMachine (.equipment q) (.equipment (machinery false q)) ∧
 (machinery true q ≠ machinery false q ↔
    q.everDepreciable167 ∧ q.qualifiedProduction168n ∧ ¬previously q)
theorem only_new_facilities (q : Machinery) : ProductionChange q :=
 ⟨(entered ..).mpr rfl,(entered ..).mpr rfl,change_in_2025 q⟩
end TaxLaw.AssetCharacterLaw
