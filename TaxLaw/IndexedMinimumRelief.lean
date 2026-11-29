import TaxLaw.FarmCarryYear
namespace TaxLaw.FinancingLaw
open Lean
inductive HouseholdP where
 | joint | survivor | unmarried | marriedSeparate | estateOrTrust
 deriving DecidableEq,Repr,FromJson,ToJson
def startingP : HouseholdP → Nat × Nat
 | .joint | .survivor => (57260,214725)
 | .unmarried => (42945,161044)
 | .marriedSeparate | .estateOrTrust => (28630,107362)
theorem distinct_base_rows (x : HouseholdP) (v : Nat × Nat) :
 some (startingP x)=some v ↔
 ((x=.joint ∨ x=.survivor) ∧ v=(57260,214725)) ∨
 (x=.unmarried ∧ v=(42945,161044)) ∨
 ((x=.marriedSeparate ∨ x=.estateOrTrust) ∧ v=(28630,107362)) := by
 cases x <;> simp [startingP,eq_comm]
structure Spike where
 precedingExemption : Nat
 precedingPhaseout : Nat
 year : Nat
 allItemsCaliforniaJuneToJuneChangeBps : Int
 transmitted : California.Date
 deriving Repr,FromJson,ToJson
def applyIndex (x : Spike) : Option (Nat × Nat × Bool) :=
 let factor:=10000+x.allItemsCaliforniaJuneToJuneChangeBps
 if x.year<1999 || factor<0 || !x.transmitted.valid then none else
 some ((factor.toNat*x.precedingExemption+5000)/10000,
   (factor.toNat*x.precedingPhaseout+5000)/10000,x.transmitted.stamp≤10000*x.year+801)
theorem index_each_year (x : Spike) (v : Nat × Nat × Bool) :
 applyIndex x=some v ↔
 let a:=10000+x.allItemsCaliforniaJuneToJuneChangeBps
 x.transmitted.valid ∧ x.year≥1999 ∧ a≥0 ∧
 10000*v.1≤a.toNat*x.precedingExemption+5000 ∧ a.toNat*x.precedingExemption+5000<10000*(v.1+1) ∧
 10000*v.2.1≤a.toNat*x.precedingPhaseout+5000 ∧ a.toNat*x.precedingPhaseout+5000<10000*(v.2.1+1) ∧
 (v.2.2 ↔ x.transmitted.stamp≤10000*x.year+801) := by
 rcases v with ⟨e,l,z⟩;simp [applyIndex,ExclusionLaw.sameAnswer z];grind
theorem rate_calendar (y v : Nat) :
 Alt.taxRateCA y=some v ↔
 (1991≤y ∧ y≤1995 ∧ v=850) ∨
 (1996≤y ∧ (y≤2008 ∨ y≥2011) ∧ v=700) ∨ (2009≤y ∧ y<2011 ∧ v=725) := by
 simp [Alt.taxRateCA];grind
structure IndividualTMT where
 year : Nat
 worldRecomputed : Int
 exemptionAfterLimits : Nat
 stateAMTI? : Option Int
 taxBeforeCredits : Nat
 lump17560d1Ande1 : Nat
 deriving Repr,FromJson,ToJson
def CaliforniaDue (x : IndividualTMT) (r : Nat) : Int :=
 let t:=California.portion (California.pos (x.worldRecomputed-x.exemptionAfterLimits)) r
 match x.stateAMTI? with
 | none=>t
 | some i=>California.portion (California.pos i) (California.share t x.worldRecomputed)
def scheduleP (x : IndividualTMT) :=
 (Alt.taxRateCA x.year).map (fun r=>
   let t:=CaliforniaDue x r
   (t,California.addAMT (Alt.anyRegular x.taxBeforeCredits x.lump17560d1Ande1) t))
theorem greater_after_exemption (x : IndividualTMT) (v : Int × Int) :
 scheduleP x=some v ↔
 let base:Int:=↑(x.taxBeforeCredits-x.lump17560d1Ande1)
 ∃ r, Alt.taxRateCA x.year=some r ∧ v.1=CaliforniaDue x r ∧ v.2+base=max base v.1 := by
 rcases v with ⟨a,b⟩; unfold scheduleP
 cases Alt.taxRateCA x.year <;> simp [California.addAMT,California.pos,Alt.anyRegular] <;> omega
structure AMTItem where
 adjusted : Int
 residentPeriod : Bool
 deferredSuspendedOrCarried : Bool
 derivedWithin : Bool
 deriving Repr,FromJson,ToJson
def statePortion (x : AMTItem) :=
 if (x.residentPeriod && !x.deferredSuspendedOrCarried) || x.derivedWithin then x.adjusted else 0
theorem cross_year_source (x : AMTItem) (v : Int) :
 some (statePortion x)=some v ↔
 if (x.deferredSuspendedOrCarried ∨ ¬x.residentPeriod) ∧ ¬x.derivedWithin then v=0 else v=x.adjusted := by
 simp [statePortion];grind
end TaxLaw.FinancingLaw
