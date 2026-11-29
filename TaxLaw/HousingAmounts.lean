import TaxLaw.HousingPurchasers
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Project HousingEffects housingEffects sellerPath projectCosts projectDelay)
def housingOK (p : Project) :=
 p.verifiedTracingAndFinalPlan && p.gain ≤ p.received && p.sold.valid &&
    (ISO.afterMonths p.sold 24).valid && p.buys.all (·.purchased.valid) &&
    !p.noticeToFTB.any (fun d => !d.valid || d.stamp < p.sold.stamp || !(ISO.afterMonths d 48).valid)
def CoveredSale (c : Bool) (x : Project) :=
 let recorded:=Disposition.assistedBuyer x ∧ x.yearsOfAffordability≥30 ∧
   x.yearsOfAffordability≥x.remainingAssistanceYears
 let count:=x.numberSoldOrBuying≤x.totalUnitsOrEligibleResidents ∧
   x.numberSoldOrBuying*2>x.totalUnitsOrEligibleResidents
 let condo:=count ∧ x.condominiumConversion783
 let live:=x.lawfulExistingLowerOrVeryLowIncome ∧ if c then x.qualifies23610dot5 else x.qualifies17058
 match x.route with
 | .development=>recorded
 | .assistedCondominiums=>recorded ∧ condo
 | .residents=>count ∧ live
 | .residentCondominiums=>condo ∧ live
theorem majority_and_duration (company : Bool) (p : Project) :
 sellerPath company p=some true ↔ CoveredSale company p := by
 cases company <;> cases k:p.route <;>
    simp [sellerPath,CoveredSale,Disposition.majority,Disposition.residentGroup,k,Disposition.mandatoryYears] <;>grind

def totalEffect (x : Project) (qualifies : Bool) : HousingEffects :=
 let prices:=projectCosts x
 let b:=reductions x.gain (projectDelay x qualifies) prices
 let d:=qualifies && x.gain>0
 ⟨b.recognized,b.delayed,prices,b.denominator,b.lowerBy,d,
    if d then x.noticeToFTB.map fun y=>ISO.afterMonths y 48 else none,
    qualifies && (x.route==.residents || x.route==.residentCondominiums)⟩
def consistentParts (c : Bool) (p : Project) (v : HousingEffects) :=
 v.recognizedCA+v.deferredCA=p.gain ∧
 (v.deferredCA>0 ↔ CoveredSale c p ∧ p.gain>0 ∧ p.received≤v.qualifyingPrices.sum) ∧
 v.denominator>0 ∧ v.basisReductionNumerators.sum=v.deferredCA*v.denominator

theorem all_or_none (c : Bool) (p : Project) (v : HousingEffects) :
 housingEffects c p=some v ↔ housingOK p ∧
   (∃ k,sellerPath c p=some k ∧ v=totalEffect p k) ∧ consistentParts c p v := by
 have raw:housingEffects c p=some v ↔ housingOK p ∧ ∃ k,sellerPath c p=some k ∧ v=totalEffect p k:=by
   change ((sellerPath c p).bind fun k=>do guard (housingOK p);pure (totalEffect p k))=some v ↔ _
   cases q:sellerPath c p <;> cases e:housingOK p <;> simp [guard,eq_comm]
   intro w; cases w
 rw [raw]
 constructor
 · rintro ⟨h,k,z,rfl⟩
   refine ⟨h,⟨k,z,rfl⟩,?_⟩
   have le:p.gain≤p.received:=by simp only [housingOK,Bool.and_eq_true,decide_eq_true_eq] at h;grind
   have pass:=majority_and_duration c p
   have small:projectDelay p k ≤ p.gain ∧ projectDelay p k ≤ (projectCosts p).sum:=by
      simp [projectDelay];grind
   have two:=fractions_cover p.gain _ _ small.1 small.2
   simp only [consistentParts,totalEffect,reductions] at *
   refine ⟨by omega,?_,two.2.1,two.2.2.1⟩
   simp [projectDelay];grind
 · rintro ⟨d,x,_⟩;exact ⟨d,x⟩
def housingAmount (c : Bool) := housingEffects c
def lessThanBoth : Project :=
 {groupBuyer 8 with route:=.assistedCondominiums,condominiumConversion783:=true,yearsOfAffordability:=25}
theorem one_condition_changes_coverage :
 (housingAmount false (groupBuyer 5)).map (·.deferredCA)=some 0 ∧
 (housingAmount false (groupBuyer 6)).map (·.deferredCA)=some 100000 ∧
 (housingAmount true (groupBuyer 6)).map (·.deferredCA)=some 0 ∧
 housingAmount false lessThanBoth=none := by decide +kernel
end TaxLaw.ExchangeGainLaw
