import TaxLaw.InterestInBusiness
import TaxLaw.DisasterRules
import TaxLaw.DebtWorthlessness
import TaxLaw.DisasterBill
namespace TaxLaw.DamageLaw
open Lean
open Disaster
deriving instance Repr,FromJson,ToJson for Purpose,Classification,General,Receipts,Instrument,Worthless,RegistrationRule,Insolvency,Election,Unsafe,StateAdjustment
def classification (x : General) := (lossYear x,classify x)
theorem assess_loss (x : General) (v : Nat × Classification) :
 some (classification x)=some v ↔
 v.1=x.theftDiscoveredIn.getD x.yearOtherwiseSustained ∧
 (let adjusted:=x.lossBasedOn1011-x.insuranceOrOtherRecovery
 if v.1≠2025 ∨ (x.individual ∧ x.purpose=.otherPersonal) then v.2=.outside
 else if x.individual ∧ x.purpose=.personalCasualtyOrTheft then v.2=.subject165h adjusted
 else if x.capitalSaleOrExchange then v.2=.subject1211and1212 adjusted
 else v.2=.ordinary adjusted) := by
 rcases v with ⟨a,b⟩;simp [classification,classify,lossYear];grind
structure Wagers where
 loss : Nat
 otherwiseAllowedRelatedExpense : Nat
 winnings : Nat
 deriving Repr,FromJson,ToJson
-- Tenths of a dollar subject to this cap, expenses outside
-- this particular cap in whole dollars (deductibility separate).
inductive Edition where
 | pre2018 | tcja | newRule
 deriving DecidableEq,Repr,FromJson,ToJson
def usGaming (year : Nat) : Edition := if year<2018 then .pre2018 else if year≤2025 then .tcja else .newRule
def capGame (e : Edition) (x : Wagers) :=
 let untouched:=if e==.pre2018 then x.otherwiseAllowedRelatedExpense else 0
 (wagering (e==.newRule) x.loss (x.otherwiseAllowedRelatedExpense-untouched) x.winnings,untouched)
theorem different_caps (e : Edition) (x : Wagers) (v : Nat × Nat) :
 some (capGame e x)=some v ↔ match e with
 | .pre2018=>v=(10*min x.loss x.winnings,x.otherwiseAllowedRelatedExpense)
 | .tcja=>v=(10*min (x.loss+x.otherwiseAllowedRelatedExpense) x.winnings,0)
 | .newRule=>v=(min (9*(x.loss+x.otherwiseAllowedRelatedExpense)) (10*x.winnings),0) := by
 rcases v with ⟨a,b⟩;cases e <;>simp [capGame,wagering] <;>omega
theorem first_year (n : Nat) (v : Edition) :
 some (usGaming n)=some v ↔
 (n<2018 ∧ v=.pre2018) ∨ (2018≤n ∧ n<2026 ∧ v=.tcja) ∨ (2026≤n ∧ v=.newRule) := by
 simp [usGaming];grind
def excepted (x : StateAdjustment) := x != .other
theorem modifications (x : StateAdjustment) (v : Bool) :
 some (excepted x)=some v ↔ (v ↔ x=.oldDisaster165h3 ∨ x=.limitation165h5 ∨
    x=.tcja11028c ∨ x=.CAA304EE ∨ x=.disasterAct2) := by
 cases x <;> cases v <;>decide
def winning : Wagers := ⟨9700,480,10000⟩
end TaxLaw.DamageLaw
