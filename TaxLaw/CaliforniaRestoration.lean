import TaxLaw.RatableHistoricCredit
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives
inductive BonusSite where
  | ordinary | designatedSurplus | lowIncomeHousing | census | baseReuse
  | denserMixedTransit (walkingFeet : Nat)
  deriving Repr,ToJson,FromJson

def enhancedRate : BonusSite → Bool
 | .ordinary => false | .denserMixedTransit d => decide (d≤2640) | _ => true

structure RestorationClaim where
   site : Preservation
   location : BonusSite
   inStateHistoricAndOnCaliforniaRegister : Bool
   budgetAuthorizesAward : Option Bool
   workBeganInRegulatoryWindow : Bool
   receivedCostCertificate : Bool
   signedByCPA : Bool
   usedPhasedRuleForResidence : Bool
   otherFutureCreditsOfTaxpayer : Nat
   incomeTaxCapacity : Nat
   deriving Repr,ToJson,FromJson

def siteWithBonus (x : RestorationClaim) :=
  {x.site with surplusAffordableTractBaseOrTransit:=enhancedRate x.location}

def stateSiteOK (future corp : Bool) (x : RestorationClaim) :=
  stateApproved future corp x.site && x.budgetAuthorizesAward==some true &&
  x.inStateHistoricAndOnCaliforniaRegister && x.workBeganInRegulatoryWindow &&
  x.receivedCostCertificate && (x.site.caCost≤250000 || x.signedByCPA) &&
  !(x.site.residenceOnly && x.usedPhasedRuleForResidence)

def projectCredit (future : Bool) (x : RestorationClaim) :=
  let candidate := rehabCost future (siteWithBonus x)
  if future then min candidate (5000000-x.otherFutureCreditsOfTaxpayer) else candidate

structure HistoricState where
  posted : Posting
  claimed : Allowed
  reduceBasis : Nat
  belowTentativeMinimum : Bool
  forfeitedAllocation : Nat
  deriving DecidableEq,Repr,ToJson

def caHistory (future corp : Bool) (x : RestorationClaim) : Option HistoricState :=
  if x.budgetAuthorizesAward.isNone || (future && 5000000<x.otherFutureCreditsOfTaxpayer) then none
  else
    let n := if stateSiteOK future corp x then projectCredit future x else 0
    let a := grant n (some 8) (if n=0 then 0 else x.site.caCost)
    some ⟨post a x.incomeTaxCapacity 0,a,n,true,
      if x.workBeganInRegulatoryWindow then 0 else x.site.allocated⟩

def ResidentRestoration (p : Preservation) : Prop :=
   p.ownerOccupiedWithinTwoYears ∧ p.modified86≤200000 ∧
   (∀ n, p.yearsSinceLastResidentialCredit=some n → n≥10)
def StateCertification (future corp : Bool) (x : RestorationClaim) : Prop :=
  let p := x.site
  (if future then 2027≤p.placed ∧ p.placed<2032 else 2021≤p.placed ∧ p.placed<2027) ∧
  p.californiaApprovedTimelyQualifiedAndAuthorized ∧ x.budgetAuthorizesAward=some true ∧
  x.inStateHistoricAndOnCaliforniaRegister ∧ p.allocated>0 ∧ x.workBeganInRegulatoryWindow ∧
  x.receivedCostCertificate ∧ (250000<p.caCost → x.signedByCPA) ∧
  (p.residenceOnly → ¬corp ∧ ¬future ∧ ResidentRestoration p ∧ ¬x.usedPhasedRuleForResidence)

theorem owner_and_costs (future corp : Bool) (x : RestorationClaim) :
    stateSiteOK future corp x ↔ StateCertification future corp x := by
  cases future <;> cases h : x.site.yearsSinceLastResidentialCredit <;>
    simp [stateSiteOK,stateApproved,StateCertification,ResidentRestoration,h] <;> grind

theorem service_year_allocation (future corp : Bool) (x : RestorationClaim) (v : HistoricState) :
    caHistory future corp x=some v ↔ x.budgetAuthorizesAward≠none ∧
     (future → x.otherFutureCreditsOfTaxpayer≤5000000) ∧
     ((StateCertification future corp x ∧ v.reduceBasis=projectCredit future x) ∨
      (¬StateCertification future corp x ∧ v.reduceBasis=0)) ∧
     v.claimed=grant v.reduceBasis (some 8) (if v.reduceBasis>0 then x.site.caCost else 0) ∧
     v.posted=⟨min x.incomeTaxCapacity v.reduceBasis,v.reduceBasis-x.incomeTaxCapacity,0⟩ ∧
     v.belowTentativeMinimum ∧
     v.forfeitedAllocation=(if x.workBeganInRegulatoryWindow then 0 else x.site.allocated) := by
  rw [←owner_and_costs]
  cases v
  by_cases h : stateSiteOK future corp x <;>
      simp [caHistory,grant,post,h] <;> grind

theorem combined_restoration_limit (corp : Bool) (x : RestorationClaim)
     (ok : caHistory true corp x = some result) :
     result.reduceBasis+x.otherFutureCreditsOfTaxpayer ≤ 5000000 := by
  have h := (service_year_allocation true corp x result).mp ok
  simp [projectCredit] at h
  omega

def listedSite (home future : Bool) : RestorationClaim :=
  let p := {works false home with placed:=if future then 2027 else 2025}
  ⟨p,.denserMixedTransit 2640,true,some true,true,true,false,false,
     if future then 4990000 else 0,15995⟩
end TaxLaw.StateCreditLaw
