import TaxLaw.TaxableRemainder
import TaxLaw.CounterOrders
namespace TaxLaw.SaleExemptionsLaw
open Lean
/-! §6359. Missing classification, the representative sales ratios, and
required substantiation can each leave a claim undecided. -/
def readCounter (x : Dine.Counter) : Option Dine.Claim :=
 if x.date.valid2025 && Dine.actualSize x.sale.serving then some (Dine.claim x) else none

def foodGrant (x : Dine.Counter) :=
 x.sale.humanConsumption ∧ Dine.foodProduct x.sale.item=some true ∧
 ¬Dine.specified x.sale ∧ ¬Dine.admission x.sale.door ∧ ¬x.sale.vending ∧
 (¬Dine.suitable x.sale.serving ∨ Dine.separate x.sale ∨ x.tests=some false) ∧
 ¬Dine.missingEvidence x.sale x.tests

theorem food_test (x : Dine.Counter) : (Dine.claim x).exempt6359=some true ↔ foodGrant x := by
 rw [Dine.substantiation,Dine.exempt_conditions]
 simp [foodGrant,Dine.specified];grind

def foodDenial (x : Dine.Counter) :=
 ¬x.sale.humanConsumption ∨ Dine.foodProduct x.sale.item=some false ∨
    Dine.denial x.sale x.tests=some true

theorem food_exclusion (x : Dine.Counter) : (Dine.claim x).exempt6359=some false ↔ foodDenial x := by
 have and3 (a : Bool) (b c : Option Bool) :
     Lists.combine true [some a,b,c.map Bool.not]=some false ↔ ¬a ∨ b=some false ∨ c=some true := by
   cases b <;> cases c <;> simp [Lists.combine] <;> grind
 have fails : Dine.exemption x.sale x.tests=some false ↔ foodDenial x :=
    and3 _ _ _
 unfold Dine.claim
 simp only
 split <;> grind

theorem general_food_exemption (x : Dine.Counter) (r : Dine.Claim) :
 readCounter x=some r ↔ x.date.valid2025 ∧ Dine.actualSize x.sale.serving ∧
   (r.exempt6359=some true ↔ foodGrant x) ∧
   (r.exempt6359=some false ↔ foodDenial x) ∧
   (r.revoked ↔ x.sale.election = .electedFailedRecords) := by
 have ext (a b : Dine.Claim) : a=b ↔
     (b.exempt6359=some true ↔ a.exempt6359=some true) ∧
     (b.exempt6359=some false ↔ a.exempt6359=some false) ∧ (b.revoked ↔ a.revoked) := by
   cases a with
   | mk pa ra =>
     cases b with
     | mk pb rb =>
       cases pa <;> cases pb <;> simp <;> grind
 simp [readCounter,ext,food_test,food_exclusion,Dine.revoked,and_assoc]

def restaurantSample (e : Dine.Election) :=
 (Dine.drinkSize 8000 false e).counter

theorem same_counter_two_bills :
 ((Dine.calculate (Dine.drinkSize 8000 false .electedFailedRecords)).toOption.map
    Dine.Summary.ruling)=some ⟨some false,true⟩ ∧
 ((Dine.calculate (Dine.drinkSize 8000 false .separatelyAccountedFullRecords)).toOption.map
    Dine.Summary.ruling)=some ⟨some true,false⟩ := by decide +kernel
end TaxLaw.SaleExemptionsLaw
