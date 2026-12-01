import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


inductive HealthAgency where
  | publicHealth | healthCareServices
  deriving Repr, ToJson, DecidableEq

structure BreastRevenue where
  action : Date
  millsCollectedFromOneMillIncrease : Nat
  legislatureAppropriatedResearchCents : Nat
  legislatureAppropriatedControlCents : Nat
  deriving Repr, ToJson, FromJson

structure BreastFlow where
  depositIntoEachAccountHalfMills : Nat
  surveillanceTenthsOfCent : Nat
  universityResearchTenthsOfCent : Nat
  controlProgramCents : Nat
  surveillance : HealthAgency
  control : HealthAgency
  controlAdministrationCapTenthsOfCent : Option Nat
  granteeIndirectCostLimitPercent : Option Nat
  annualReportFebruary28 : Bool
  deriving Repr, ToJson, DecidableEq

def cancerFlow (x : BreastRevenue) : BreastFlow :=
  let first := decide (x.action.stamp < 20250917)
  let control := if first then HealthAgency.publicHealth else .healthCareServices
  let surveillance := if 20260629 ≤ x.action.stamp then .publicHealth else control
  let n := x.legislatureAppropriatedResearchCents
  let c := x.legislatureAppropriatedControlCents
  ⟨x.millsCollectedFromOneMillIncrease,n,9*n,c,surveillance,control,
    if first then some c else none,if first then some 12 else none,!first⟩

def breastAccounts (x : BreastRevenue) (r : BreastFlow) : Prop :=
  r.depositIntoEachAccountHalfMills = x.millsCollectedFromOneMillIncrease ∧
  r.surveillanceTenthsOfCent = x.legislatureAppropriatedResearchCents ∧
  r.universityResearchTenthsOfCent + r.surveillanceTenthsOfCent = 10*x.legislatureAppropriatedResearchCents ∧
  r.controlProgramCents = x.legislatureAppropriatedControlCents ∧
  ((x.action.stamp < 20250917 ∧ r.surveillance = .publicHealth ∧ r.control = .publicHealth ∧
    r.controlAdministrationCapTenthsOfCent = some r.controlProgramCents ∧
    r.granteeIndirectCostLimitPercent = some 12 ∧ ¬r.annualReportFebruary28) ∨
   (20250917 ≤ x.action.stamp ∧ r.control = .healthCareServices ∧
    ((x.action.stamp < 20260629 ∧ r.surveillance = .healthCareServices) ∨
      (20260629 ≤ x.action.stamp ∧ r.surveillance = .publicHealth)) ∧
    r.granteeIndirectCostLimitPercent = none ∧ r.controlAdministrationCapTenthsOfCent = none ∧
    r.annualReportFebruary28))

def breastFlowRun (x : BreastRevenue) : Outcome BreastFlow :=
  recordWhen (x.action.year ≥ 2025) x.action.valid "Supply allocation date." (cancerFlow x)

def breastFlowLaw (x : BreastRevenue) : Outcome BreastFlow → Prop :=
  recordLaw (2025 ≤ x.action.year) x.action.valid "Supply allocation date." (breastAccounts x)

theorem breastFlow_agrees (x : BreastRevenue) (y : Outcome BreastFlow) :
    breastFlowRun x = y ↔ breastFlowLaw x y := by
  apply record_agrees
  · simp
  · rfl
  · rintro ⟨m,n,u,c,a,b,e,g,h⟩
    unfold cancerFlow breastAccounts
    simp
    grind

def allocations : Rule := rule breastFlowLaw breastFlowRun breastFlow_agrees
  ⟨⟨2025,9,17⟩,2000000,100000,100000⟩

theorem surveillance_dates :
    (cancerFlow ⟨⟨2025,9,16⟩,2,100,100⟩).controlAdministrationCapTenthsOfCent = some 100 ∧
    (cancerFlow ⟨⟨2025,9,17⟩,2,100,100⟩).surveillance = .healthCareServices ∧
    (cancerFlow ⟨⟨2026,6,28⟩,2,100,100⟩).surveillance = .healthCareServices ∧
    (cancerFlow ⟨⟨2026,6,29⟩,2,100,100⟩).surveillance = .publicHealth ∧
    (cancerFlow ⟨⟨2026,6,29⟩,2,100,100⟩).control = .healthCareServices := by decide +kernel

structure TobaccoSale where
  sold : Date
  retailIntoOrInCalifornia : Bool
  cigaretteUnder15USC375 : Bool
  tobaccoProductUnderPartExceptCigar : Bool
  buyerLicensedAndLawfullyTradingInTobacco : Bool
  orderByVoiceMailOrOnline : Bool
  sellerAbsentAtOrder : Bool
  carrierOrRemoteDelivery : Bool
  sellerAbsentOnReceipt : Bool
  sellerOrAgentPresentAndVendorAssistsAtSale : Bool
  independentlyLawfulVendingSale : Bool
  jenkinsActBreach : Bool
  missingRequiredCaliforniaLicense : Bool
  manufacturerEscrowOrPaymentDefault : Bool
  stateOrLocalRetailRestrictionBreached : Bool
  attorneyGeneralReportRequiredAndOmitted : Bool
  priorViolationsWithinFiveYears : Nat
  deriving Repr, ToJson, FromJson

def remoteDelivery (x : TobaccoSale) : Bool :=
  !x.buyerLicensedAndLawfullyTradingInTobacco && (x.orderByVoiceMailOrOnline || x.sellerAbsentAtOrder ||
    x.carrierOrRemoteDelivery || x.sellerAbsentOnReceipt)

def permittedSale (x : TobaccoSale) : Bool :=
  (x.tobaccoProductUnderPartExceptCigar && x.independentlyLawfulVendingSale) ||
  if remoteDelivery x then !(x.jenkinsActBreach || x.missingRequiredCaliforniaLicense ||
    x.manufacturerEscrowOrPaymentDefault || x.stateOrLocalRetailRestrictionBreached ||
    x.attorneyGeneralReportRequiredAndOmitted) else x.sellerOrAgentPresentAndVendorAssistsAtSale

def delivery (x : TobaccoSale) : Prop :=
  (x.sellerAbsentOnReceipt ∨ x.carrierOrRemoteDelivery ∨ x.sellerAbsentAtOrder ∨ x.orderByVoiceMailOrOnline) ∧
    ¬x.buyerLicensedAndLawfullyTradingInTobacco

def permissibleRoute (x : TobaccoSale) : Prop :=
  (x.independentlyLawfulVendingSale ∧ x.tobaccoProductUnderPartExceptCigar) ∨
  (x.sellerOrAgentPresentAndVendorAssistsAtSale ∧ ¬delivery x) ∨
  (delivery x ∧ ¬x.manufacturerEscrowOrPaymentDefault ∧ ¬x.attorneyGeneralReportRequiredAndOmitted ∧
    ¬x.missingRequiredCaliforniaLicense ∧ ¬x.stateOrLocalRetailRestrictionBreached ∧ ¬x.jenkinsActBreach)

theorem delivery_agrees (x : TobaccoSale) : remoteDelivery x ↔ delivery x := by
  simp [remoteDelivery,delivery]; grind

theorem route_agrees (x : TobaccoSale) : permittedSale x ↔ permissibleRoute x := by
  simp [permittedSale,permissibleRoute,←delivery_agrees]; grind

def civilSchedule (prior : Nat) : Nat × Nat :=
  if prior ≥ 4 then (0,10000) else (1000+1500*prior,2000+1500*prior)

def assessedRange (prior : Nat) (v : Nat × Nat) : Prop :=
  (prior = 0 ∧ v = (1000,2000)) ∨ (prior = 1 ∧ v = (2500,3500)) ∨
  (prior = 2 ∧ v = (4000,5000)) ∨ (prior = 3 ∧ v = (5500,6500)) ∨
  (4 ≤ prior ∧ v = (0,10000))

theorem scheduleExact (prior : Nat) (v : Nat × Nat) : civilSchedule prior = v ↔ assessedRange prior v := by
  by_cases h : prior ≥ 4
  · unfold civilSchedule assessedRange; grind
  have c : prior = 0 ∨ prior = 1 ∨ prior = 2 ∨ prior = 3 := by omega
  rcases c with rfl | rfl | rfl | rfl <;> simp [civilSchedule,assessedRange,eq_comm]

structure SellerObligations where
  deliverySale : Bool
  allowedBySection30101_7 : Bool
  misdemeanorUpTo5000DollarsAndOrOneYear : Bool
  civilDollarBoundsIfEnforced : Option (Nat × Nat)
  cdtfaExpresslyNamedInEnforcementText : Bool
  deriving Repr, ToJson, DecidableEq

def tobaccoRun (x : TobaccoSale) : Outcome SellerObligations :=
  let ok := permittedSale x
  recordWhen (x.sold.year ≥ 2025 && x.retailIntoOrInCalifornia &&
    (x.cigaretteUnder15USC375 || x.tobaccoProductUnderPartExceptCigar))
    x.sold.valid "Supply the sale date."
    ⟨remoteDelivery x,ok,!ok,if ok then none else some (civilSchedule x.priorViolationsWithinFiveYears),
      x.sold.year ≥ 2026⟩

def tobaccoLaw (x : TobaccoSale) : Outcome SellerObligations → Prop :=
  recordLaw ((x.tobaccoProductUnderPartExceptCigar ∨ x.cigaretteUnder15USC375) ∧
    x.retailIntoOrInCalifornia ∧ 2025 ≤ x.sold.year) x.sold.valid "Supply the sale date." fun a =>
    (a.deliverySale ↔ delivery x) ∧ (a.allowedBySection30101_7 ↔ permissibleRoute x) ∧
    (a.cdtfaExpresslyNamedInEnforcementText ↔ x.sold.year > 2025) ∧
    ((a.allowedBySection30101_7 ∧ ¬a.misdemeanorUpTo5000DollarsAndOrOneYear ∧
      a.civilDollarBoundsIfEnforced = none) ∨
     (¬a.allowedBySection30101_7 ∧ a.misdemeanorUpTo5000DollarsAndOrOneYear ∧
      ∃ v, assessedRange x.priorViolationsWithinFiveYears v ∧ a.civilDollarBoundsIfEnforced = some v))

theorem tobacco_agrees (x : TobaccoSale) (y : Outcome SellerObligations) :
    tobaccoRun x = y ↔ tobaccoLaw x y := by
  apply record_agrees
  · simp; grind
  · rfl
  · rintro ⟨d,a,m,c,n⟩
    simp only [SellerObligations.mk.injEq,←scheduleExact,←delivery_agrees,←route_agrees]
    rw [bool_equivalence _ d, bool_equivalence _ a, bool_equivalence _ n]
    simp
    grind

def remoteSeller : TobaccoSale :=
  ⟨⟨2025,7,16⟩,true,false,true,false,true,true,false,false,true,false,false,true,false,false,false,2⟩

def saleOfTobacco : Rule := rule tobaccoLaw tobaccoRun tobacco_agrees remoteSeller

theorem delivery_excludes_face_to_face :
    tobaccoRun remoteSeller = .ordinary ⟨true,false,true,some (4000,5000),false⟩ ∧
    tobaccoRun {remoteSeller with missingRequiredCaliforniaLicense := false} =
      .ordinary ⟨true,true,false,none,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia.Amendment
