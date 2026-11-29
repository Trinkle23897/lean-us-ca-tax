import TaxLaw.BankShareholders
namespace TaxLaw.SubSLaw
open Lean
/-- 'firstQ' to 'throughQ' is one verified QSub interval during
    the parent year. Entry dates cover CA incorporation, registration,
    beginning business. Last covered days include effective withdrawal
    and actual cessation where applicable. No global exemptions. -/
structure Branch where
 owned : Nat
 issued : Nat
 domesticNonbarredAndSParent : Bool
 validUSQSubElection : Bool
 regulationRequiresSeparation : Bool
 informationReturns61AIII : Bool
 secretaryExtendsToInformationReturns : Bool
 firstQ : Nat
 throughQ : Nat
 caEntries : List Nat
 lastDaysIfAllCeased : Option (Nat × Nat)
 taxableIntervalChecked : Bool
 deriving Repr,FromJson,ToJson
def qSub (x : Branch) := x.owned==x.issued && x.domesticNonbarredAndSParent && x.validUSQSubElection
def contact (x : Branch) :=
 x.caEntries.any (· ≤ x.throughQ) &&
 !x.lastDaysIfAllCeased.any (fun d=>max d.1 d.2<x.firstQ)
def subPeriod (x : Branch) :=
 x.taxableIntervalChecked && x.owned≤x.issued && x.issued>0 &&
 20250101≤x.firstQ && x.firstQ≤x.throughQ && x.throughQ≤20251231
structure CombineSub where
 statusFollowsFederal : Bool
 itemsLiabilitiesAttributed : Bool
 activitiesUnder23101 : Bool
 parentAnnual : Nat
 deriving Repr,DecidableEq,ToJson
def inParent (ca : Bool) (x : Branch) :=
 let q:=qSub x
 let items:=q && (ca || (!x.regulationRequiresSeparation &&
   (!x.informationReturns61AIII || x.secretaryExtendsToInformationReturns)))
 if subPeriod x then some (CombineSub.mk q items (ca && q)
    (if ca && q && contact x then 800 else 0))
 else none
theorem earliest_entry_latest_exit (x : Branch) :
 contact x=true ↔ (∃ i∈x.caEntries,i≤x.throughQ) ∧
    ∀ d,x.lastDaysIfAllCeased=some d → (x.firstQ≤d.1 ∨ x.firstQ≤d.2) := by
 cases h:x.lastDaysIfAllCeased <;>simp [contact,h] <;>grind
def ParentRule (ca : Bool) (x : Branch) (v : CombineSub) :=
 subPeriod x ∧
 (v.statusFollowsFederal=true ↔ x.domesticNonbarredAndSParent ∧ x.validUSQSubElection ∧ x.issued=x.owned) ∧
 (v.itemsLiabilitiesAttributed=true ↔ v.statusFollowsFederal ∧ (ca ∨
   (¬x.regulationRequiresSeparation ∧ (x.informationReturns61AIII → x.secretaryExtendsToInformationReturns)))) ∧
 (v.activitiesUnder23101=true ↔ v.statusFollowsFederal ∧ ca) ∧
 v.parentAnnual=(if v.activitiesUnder23101 && contact x then 800 else 0)
theorem parent_obligation (ca : Bool) (x : Branch) (v : CombineSub) :
 inParent ca x=some v ↔ ParentRule ca x v := by
 rcases v with ⟨a,b,c,d⟩
 cases ca <;> simp [inParent,ParentRule,qSub] <;>grind
def oldBranch (last : Nat) : Branch :=
 ⟨995,995,true,true,false,false,false,20250101,20251231,
   [20220101,20220102],some (20241216,last),true⟩
structure LostSubsidiary where
 ceased : Bool
 unitsSold : Nat
 total : Nat
 waitingYearAfterFirstTermination : Nat
 consent : Bool
 deriving Repr,ToJson,FromJson
def successor (q : LostSubsidiary) :=
 if q.unitsSold≤q.total && q.total>0 then
 some (q.ceased,if q.ceased then q.unitsSold else 0,q.total,
       q.ceased && !q.consent && q.waitingYearAfterFirstTermination<5) else none
theorem deemed_then_formed (q : LostSubsidiary) (v : Bool × Nat × Nat × Bool) :
 successor q=some v ↔ 0<q.total ∧ q.unitsSold≤q.total ∧
 v.1=q.ceased ∧ v.2.2.1=q.total ∧ v.2.1=(if v.1 then q.unitsSold else 0) ∧
 (v.2.2.2=true ↔ v.1 ∧ q.waitingYearAfterFirstTermination<5 ∧ ¬q.consent) := by
 rcases v with ⟨a,b,c,d⟩
 simp [successor];grind
end TaxLaw.SubSLaw
