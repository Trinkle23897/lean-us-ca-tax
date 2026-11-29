import TaxLaw.ExchangeGainRules
import TaxLaw.EquityUnderTwoSystems
import TaxLaw.AnLLCUnderBothActs
namespace TaxLaw.ExchangeGainLaw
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
theorem listed_income (w g s : Nat) (x : Personal.Output)
    (t : StockExclusionLaw.checked w g s x) : StockExclusionLaw.TaxableInvestment w g x := by
 simp only [StockExclusionLaw.checked,Bool.and_eq_true,beq_iff_eq] at t
 apply StockExclusionLaw.counts_income
 rw [t.2,StockExclusionLaw.investment_only]

def landReferences : List Code :=
 [.land,.annualStatus,.portion,.total,.taxable,.fraction,.credit,.ftb]
def ReadingReturns (p : Follow) (r : Outcome) :=
 let s:=r.owner.california
 let y:=yearSources p r.daysResident
 Reported p r ∧ OnReturn p r ∧
 Gives .land (.meet p.qualifiedExchange) (.meet true) ∧
 Gives .land (.cash (p.money,0)) (.cash (fields p.money 0)) ∧
 RealLaw.Gives .disposition (.realized (finalPrice p)) (.realized r.domesticGain) ∧
 RealLaw.Gives .personalDisposition (.realized (finalPrice p)) (.realized r.domesticGain) ∧
 StockExclusionLaw.TaxableInvestment (grossPay p) r.domesticGain r.owner ∧
 Gives .annualStatus (.statement (recordProperty (sites p))) (.statement (r.reportThisYear,false)) ∧
 (¬r.residentAtClosing → MembersLaw.Gives .nonresident
     (.gross ⟨true,r.taxedHere,.notProtected⟩) (.gross r.taxedHere)) ∧
 (r.daysResident≠365 →
     Gives .portion (.sources (sites p)) (.sources r.taxedHere) ∧
     Gives .portion (.amount y) (.amount s.source.agi) ∧
     Gives .total (.amount y) (.amount s.worldAGI) ∧
     Gives .taxable (.amount y) (.amount s.worldTaxable) ∧
     Gives .fraction (.deduction y) (.deduction s.source.deduction) ∧
     Gives .ftb (.deduction y) (.deduction s.source.deduction) ∧
     ∃ e,Gives .credit (.limit (prorateCredit p r.daysResident r.owner)) (.limit (some e)) ∧
        min (e:Int) s.source.regular=s.exemptionCredit)
theorem each_return (p : Follow) (r : Outcome) :
 laterSale p=.ok r ↔ ReadingReturns p r := by
 rw [closes]
 constructor
 · intro rep
   have holds:=published_effects p r rep
   obtain ⟨met,_,_,us,ca,who,_,_,_,_,less⟩:=holds
   refine ⟨rep,published_effects p r rep,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · exact (entered ..).mpr (liftRule .meet met)
   · have b:mixed (p.money,0)=some (fields p.money 0):=by simp [mixed]
     exact (entered ..).mpr (liftRule .cash b)
   · exact (RealLaw.entered ..).mpr (RealLaw.liftRule .realized us)
   · exact (RealLaw.entered ..).mpr (RealLaw.liftRule .realized us)
   · have f:=rep.2.2.2.1
     simp only [comparisons,Bool.and_eq_true] at f
     rw [rep.2.2.2.2]; exact listed_income _ _ _ _ f.1.1.1
   · exact (entered ..).mpr (liftRule .statement ca)
   · intro _;exact (MembersLaw.entered ..).mpr rfl
   · intro nr
     obtain ⟨here,all,pay,ded,n,me,limit⟩:=less nr
     exact ⟨(entered ..).mpr (liftRule .sources who),
        (entered ..).mpr (liftRule .amount here), (entered ..).mpr (liftRule .amount all),
        (entered ..).mpr (liftRule .amount pay),
        (entered ..).mpr (liftRule .deduction ded),(entered ..).mpr (liftRule .deduction ded),
        n,(entered ..).mpr (liftRule .limit me),limit⟩
 · exact fun ok=>ok.1

def twoSystems : List Code := [.employees,.stateEmployee,.coPlan,.noFarm]
def CorrectEmployeeSale (p : OwnerSale) (v : StockTransfer) :=
 BothHolders p v ∧
 StockExclusionLaw.TaxableInvestment p.wages v.us.recognized v.owner ∧
 Gives .employees (.replaced p.facts) (.replaced v.us) ∧
 Gives .stateEmployee (.replaced p.facts) (.replaced v.ca) ∧
 (∀ q,TaxLaw.Disposition.farmPath .companyCA q=false ∧
      TaxLaw.Disposition.farmPath .individualCA q=false ∧
      eligible .individualCA q=eligible .companyCA q)
theorem each_employee_sale (p : OwnerSale) (v : StockTransfer) :
 toCooperative p=.ok v ↔ CorrectEmployeeSale p v := by
 rw [shares_reinvested]
 constructor
 · intro h
   have t:=listed_income _ _ _ _ h.2.2.2.2.1
   refine ⟨h,t,?_,?_,?_⟩
   · exact (entered ..).mpr (liftRule .replaced ((recognized_and_reduced ..).mpr h.2.1))
   · exact (entered ..).mpr (liftRule .replaced ((recognized_and_reduced ..).mpr h.2.2.1))
   · intro q
     obtain ⟨a,b,c⟩:=both_remove_farm_exception q
     exact ⟨a,b,c.symm⟩
 · exact fun b=>b.1
end TaxLaw.ExchangeGainLaw
