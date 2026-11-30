import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

structure CleanHydrogen where
  owned : Bool
  facilityService : Date
  unableBeforeConversion : Bool
  convertedToQualifiedProduction : Bool
  conversionCapitalized : Bool
  conversionService : Option Date
  domesticOrPossession : Bool
  ordinaryBusiness : Bool
  producedForSaleOrUse : Bool
  unrelatedProductionAndSaleOrUseVerification : Bool
  greetOrApprovedProvisionalEmissions1000 : Option Nat
  provisional : Bool
  lotsDateAndOwnKg : List (Date × Nat)
  anyPriorOrCurrent45QOnEquipment : Bool
  investmentElection : Bool
  funding : TaxExemptFunding
  labor : LaborCompliance
  deriving Repr, ToJson, FromJson

def conversionResets (x : CleanHydrogen) :=
  x.facilityService.year < 2023 && x.unableBeforeConversion &&
    x.convertedToQualifiedProduction && x.conversionCapitalized &&
    x.conversionService.any (fun d => d.valid && d.stamp > x.facilityService.stamp)
def hydrogenClock (x : CleanHydrogen) :=
  if conversionResets x then x.conversionService.getD x.facilityService else x.facilityService
def cleanKnown (x : CleanHydrogen) :=
  fundingKnown x.funding && x.greetOrApprovedProvisionalEmissions1000.isSome &&
    x.labor.began.valid && x.facilityService.valid &&
    (!x.convertedToQualifiedProduction ||
      x.conversionService.any (fun d => d.valid && d.stamp > x.facilityService.stamp)) &&
    x.labor.began.stamp ≤ (hydrogenClock x).stamp &&
    (ISO.afterMonths (hydrogenClock x) 120).valid && x.lotsDateAndOwnKg.all (fun r => r.1.valid)
def lifecycleRate (x : CleanHydrogen) := x.greetOrApprovedProvisionalEmissions1000.getD 4001
def cleanOutput (x : CleanHydrogen) :=
  x.domesticOrPossession && x.ordinaryBusiness && x.producedForSaleOrUse &&
    x.unrelatedProductionAndSaleOrUseVerification && lifecycleRate x ≤ 4000
def qualifiedKg (x : CleanHydrogen) :=
  (x.lotsDateAndOwnKg.map (fun p =>
    if p.1.year == 2025 && creditPeriodContains (hydrogenClock x) 10 p.1 then p.2 else 0)).sum
def hydrogenPreBond (x : CleanHydrogen) :=
  if cleanKnown x && cleanOutput x && x.owned && x.labor.began.year < 2028 &&
    !x.anyPriorOrCurrent45QOnEquipment && !x.investmentElection then
    DRD.ratio (Production.hydrogenMills (lifecycleRate x) * pwaMultiplier (repairEvenIfGrandfathered x.labor))
      1000 (qualifiedKg x) else 0
def hydrogenAmount (x : CleanHydrogen) := fundedCredit x.funding (hydrogenPreBond x)

theorem prior_capture_blocks_hydrogen (x : CleanHydrogen) (past : x.anyPriorOrCurrent45QOnEquipment) :
    hydrogenAmount x = 0 := by simp [hydrogenAmount,hydrogenPreBond,past,fundedCredit]

def hydrogenRows (x : CleanHydrogen) : CreditRows :=
  let k := cleanKnown x
  let e := lifecycleRate x
  let clean := cleanOutput x
  let eligible := k && x.owned && x.labor.began.year < 2028 && clean
  let p := x.labor
  let upgrade := repairEvenIfGrandfathered p
  let inBand := fun (b : Bool) => [countWhen (k && b) e]
  let rate := fun (b : Bool) (n : Nat) => [rateWhen (k && b) n]
  let amount := hydrogenAmount x
  [[money k amount, requireReview (!k) "Verify service and conversion dates, financing and approved well-to-gate emissions rate.",
      requireReview (!p.recordsRatesAllContractorsAndReliefConfirmed) "Only base amount tested. Establish PWA eligibility before using a multiplier."],
   [countWhen eligible (qualifiedKg x),clause eligible False (.date (hydrogenClock x))],
   [fractional eligible (Production.hydrogenMills e) 1000],
   [note k "Apply tier to indexed $0.60 and round per-kilogram amount to the nearest mill."],
   [countWhen k e,note k "Rate units are grams CO2e per kilogram of hydrogen."],
   inBand (2500 ≤ e && e ≤ 4000),
   inBand (e ≤ 4000),
   inBand (e ≥ 2500),
   rate (2500 ≤ e && e ≤ 4000) 2000,
   inBand (1500 ≤ e && e < 2500),
   inBand (e < 2500),
   inBand (e ≥ 1500),
   rate (1500 ≤ e && e < 2500) 2500,
   inBand (450 ≤ e && e < 1500),
   inBand (e < 1500),
   inBand (e ≥ 450),
   rate (450 ≤ e && e < 1500) 3340,
   rate (e < 450) 10000,
   [fractional true 637 1000],
   [note k "Use clean hydrogen definitions."],
   [note k "Apply Clean Air Act lifecycle emissions definition."],
   [note k "Use well-to-gate 45VH2-GREET or approved alternative."],
   [countWhen clean e],
   [note clean "Geography, business purpose and independent verification satisfied."],
   [note clean "Qualifying production."],
   [note x.domesticOrPossession "Produced in United States or possession."],
   [note x.ordinaryBusiness "Ordinary trade or business."],
   [note x.producedForSaleOrUse "Production for sale or use."],
   [note x.unrelatedProductionAndSaleOrUseVerification "Production and disposition independently verified."],
   [note (k && x.provisional) "Secretary's provisional rate.", requireReview (!k) "Petition if no emissions rate exists."],
   [note eligible "Qualified clean hydrogen production facility."],
   [note x.owned "Taxpayer owns the facility."],
   [note clean "Produces qualified hydrogen."],
   [clause p.began.valid (p.began.year ≥ 2028) (.date p.began)],
   [note eligible "Allocate jointly owned production under §45(e)(3)."],
   [money x.anyPriorOrCurrent45QOnEquipment 0],
   [money k (hydrogenPreBond x-amount),note k "Tax-exempt financing reduction."],
   [note (conversionResets x) "Conversion restarts the ten-year production period."],
   [note (x.facilityService.year < 2023 && x.unableBeforeConversion) "Pre-2023 facility did not produce clean hydrogen."],
   [note (x.conversionService.any (fun d => d.stamp > x.facilityService.stamp)) "Later modification."],
   [note x.convertedToQualifiedProduction "Converted to clean hydrogen production."],
   [note x.conversionCapitalized "Capital-account modification costs."],
   [clause (conversionResets x) False (.date (hydrogenClock x))],
   [countWhen (eligible && upgrade) 5],
   [note upgrade "One increased-rate route satisfied."],
   [note (beforeGuidance p && repairMet p) "Early construction and repair wage compliance."],
   [note (beforeGuidance p) "Construction began before January 29, 2023."],
   [note (repairMet p) "After guidance cutoff, applicable repair and alteration wages met."],
   [note (fullPwa p) "Wages and apprenticeship satisfied."],
   [note p.recordsRatesAllContractorsAndReliefConfirmed "Include all contractors and subcontractors."],
   [note (p.construction.all wageMet) "Construction wages."],
   [note (repairMet p) "Current applicable alterations and repairs during ten years."],
   [note upgrade "Labor Department local prevailing rates."],
   [money upgrade ((p.repairInApplicablePeriod++p.construction).map workerPenalty).sum],
   [note (apprenticeshipMet p.began p.training) "Apply §45(b)(8)."],
   [note upgrade "Maintain records for the increased credit."],
   [note k "Apply Treasury lifecycle emissions guidance."]]

def converted (intensity : Nat) : CleanHydrogen :=
  let p := {(recordedWork 180) with began := ⟨2009,1,1⟩}
  ⟨true,⟨2010,1,1⟩,true,true,true,some ⟨2025,1,15⟩,true,true,true,true,some intensity,false,
   [(⟨2025,1,14⟩,1200),(⟨2025,1,15⟩,1000)],false,false,⟨0,0⟩,p⟩

theorem conversion_and_emission_tiers :
    hydrogenAmount (converted 449) = 3185 ∧ hydrogenAmount (converted 450) = 1065 ∧
    hydrogenAmount (converted 1500) = 795 ∧ hydrogenAmount (converted 4000) = 635 ∧
    hydrogenAmount (converted 4001) = 0 ∧
    hydrogenAmount {(converted 449) with conversionCapitalized := false} = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
