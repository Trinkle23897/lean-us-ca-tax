import TaxLaw.SalePower
namespace TaxLaw.DefaultSale
open SourceReading Procedure Merchants Lean
-- Ordinary §7425(b) nonjudicial realty sale with a federal lien.
-- Federal sale date under §301.7425-2(b) must be independently confirmed.
structure Notice where
 federalSaleDate : Date
 filedInProperPlace : Option Date
 effectiveWrittenService : Option Date
 serviceMethodContentAndRecipientApproved : Bool
 satisfyingLienSeniorToIRS : Bool
 localLawWouldDischarge : Bool
 consentToFreeAndClear : Bool
 localPeriodForOtherSecuredDays : Nat
 priorityEntitlementNoReleaseOrSpecialSaleVerified : Bool
 deriving Repr,ToJson,FromJson
def entitled (x : Notice) :=
 x.filedInProperPlace.any (fun d => civilDay d+30<civilDay x.federalSaleDate)
def timely (x : Notice) :=
 x.serviceMethodContentAndRecipientApproved &&
 x.effectiveWrittenService.any (fun d => civilDay d+25≤civilDay x.federalSaleDate)
def discharge (x : Notice) :=
 x.consentToFreeAndClear || (x.localLawWouldDischarge && (!entitled x || timely x))
def period (x : Notice) :=
 Proceedings.federalWindow x.satisfyingLienSeniorToIRS (entitled x) (discharge x)
   x.localPeriodForOtherSecuredDays
theorem noNoticeWithFiledLien (x : Notice)
 (h : entitled x) (n : timely x=false) (c : x.consentToFreeAndClear=false) :
 discharge x=false ∧ period x=none := by
 simp [discharge,period,Proceedings.federalWindow,h,n,c]
theorem short_filing_blocks_redemption (x : Notice) (h : entitled x=false) :
 period x=none := by simp [period,Proceedings.federalWindow,h]
theorem redeemed_only_if_discharged (x : Notice) (days : Nat) (h : period x=some days) :
 discharge x=true ∧ 120≤days ∧ x.localPeriodForOtherSecuredDays≤days := by
 unfold period Proceedings.federalWindow at h
 split at h <;> simp_all
 omega
structure LienEffect where
 noticeEntitlement : Bool
 ordinaryNoticeMet : Bool
 remainsOnDeed : Bool
 redemptionPeriod : Option Nat
 nominalLast : Option Date
 deriving Repr,ToJson,DecidableEq
def federalEffect (x : Notice) : Except String LienEffect := do
 if !x.priorityEntitlementNoReleaseOrSpecialSaleVerified || !x.federalSaleDate.valid ||
   x.federalSaleDate.year != 2025 || x.localPeriodForOtherSecuredDays>3660 ||
   (x.filedInProperPlace.toList++x.effectiveWrittenService.toList).any
     (fun d => !d.valid || d.stamp>x.federalSaleDate.stamp) then
   throw "Verify nonjudicial sale, federal dates, discharge, waiver and creditor priority."
 return ⟨entitled x,timely x,!discharge x,period x,
    (period x).map (fun n => California.Statute.plusDays n x.federalSaleDate)⟩
-- All eight classes of §3712(a)-(h). Later-created burdens are outside the rule.
inductive Burden where
 | laterSecuredInstallment
 | nonconsentingAgency
 | specialAssessment (omittedFromRedemptionIncludingAgency : Bool)
 | easementSeparateRecordWaterOrRecordRestriction
 | qualifyingRecordedOfferOrOption
 | improvementBond (unpaidAfterDistribution judicialCollection : Bool)
 | federal (notice : Notice)
 | melloRoos (unpaidAfterDistribution judicialCollection : Bool)
 | ordinaryPrior
 deriving Repr,ToJson,FromJson
def survives : Burden → Except String Bool
 | .ordinaryPrior => .ok false
 | .specialAssessment omitted => .ok omitted
 | .improvementBond unpaid action | .melloRoos unpaid action => .ok (unpaid || action)
 | .federal n => (federalEffect n).map LienEffect.remainsOnDeed
 | _ => .ok true
theorem foreclosure_undisturbed (paidDown : Bool) :
 survives (.improvementBond paidDown true) = .ok true ∧
 survives (.melloRoos paidDown true) = .ok true := by simp [survives]
def execute : Article "CA:3708" :=
  ⟨onFacts (fun fullPrice : Bool => if fullPrice then some 0 else none)⟩
def delivered : Article "CA:3708.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (executed,recorded) := q
    (executed,recorded))⟩
def clerical : Article "CA:3708.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (clericalOrFactual,statesReasons) := q
    if clericalOrFactual && statesReasons then some 0 else none)⟩
def acknowledgeDeed : Article "CA:3709" :=
  ⟨CivicProperty.institution "County clerk acknowledges deed free of charge."⟩
def contents : Article "CA:3710" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (usual,taxDefaultLien,powerSale,objection,agencyNamed,purchaserDateAmount,conveyance) := q
    usual && taxDefaultLien && powerSale && (!objection || agencyNamed) && purchaserDateAmount && conveyance)⟩
def conclusive : Article "CA:3711" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (acknowledgedOrProved,actualFraud) := q
    acknowledgedOrProved && !actualFraud)⟩
def priorEncumbrance : Article "CA:3712" :=
  ⟨onFacts survives⟩
def rankOfDeeds : Article "CA:3713" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (coveredAgencyAndFinalDeed,bothRealtyInCA) := q
    if coveredAgencyAndFinalDeed && bothRealtyInCA then some "equal regardless of date" else none)⟩
end TaxLaw.DefaultSale
