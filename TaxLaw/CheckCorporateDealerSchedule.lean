import TaxLaw.CheckCorporateChange
import TaxLaw.Registration

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

def dealerFormer := "CA:6295@RTC6295.20224742"
def dealerCurrent := "CA:6295@RTC6295.2025172"

/-- One fiscal decision concerning a dealer. Volume is measured
    at the date of the exemption test, which may differ from sale. -/
structure Permission where
  assessed : Date
  retailVehiclesCurrentCalendarYear : Nat
  retailVehiclesPrecedingCalendarYear : Nat
  timelyReturnsPaymentsPrepaymentsForLastTwelveQuarters : List Bool
  grantedByCDTFAAfterConsultingDMV : Bool
  noLongerInGoodStanding : Bool
  notifiedOfThisGround : Option Date
  actuallyRevoked : Option Date
  deriving Repr, ToJson, FromJson

def grantRecord (q : Permission) : Registration.Exemption :=
  ⟨q.assessed.stamp,q.retailVehiclesPrecedingCalendarYear,q.retailVehiclesCurrentCalendarYear,
   q.timelyReturnsPaymentsPrepaymentsForLastTwelveQuarters,q.grantedByCDTFAAfterConsultingDMV,
   q.noLongerInGoodStanding,false,none,false⟩

def QualifiesForGrant (q : Permission) :=
  20250627 ≤ q.assessed.stamp ∧
    (1000 ≤ q.retailVehiclesPrecedingCalendarYear ∨ 1000 ≤ q.retailVehiclesCurrentCalendarYear) ∧
    q.timelyReturnsPaymentsPrepaymentsForLastTwelveQuarters.length = 12 ∧
    ∀ ok ∈ q.timelyReturnsPaymentsPrepaymentsForLastTwelveQuarters, ok = true

def eligibleGrant (q : Permission) := Registration.mayGrant (grantRecord q)

theorem eligibility_at_issuance (q : Permission) : eligibleGrant q ↔ QualifiesForGrant q :=
  Registration.grant_predicates _

/-- The first calendar year starting on or after June 27, 2025
    starts in 2026. Only loss of good standing can trigger a notice
    and revocation in the year under examination. -/
def canRevokeOn (q : Permission) (d : Date) :=
  q.grantedByCDTFAAfterConsultingDMV && q.noLongerInGoodStanding &&
   q.notifiedOfThisGround.any (fun n => civilDay n + 30 < civilDay d)

def AuthorityToRevoke (q : Permission) (d : Date) :=
  ∃ n, q.notifiedOfThisGround = some n ∧ civilDay d - civilDay n > 30 ∧
    q.noLongerInGoodStanding ∧ q.grantedByCDTFAAfterConsultingDMV

theorem thirty_day_notice (q : Permission) (d : Date) :
    canRevokeOn q d ↔ AuthorityToRevoke q d := by
  cases h : q.notifiedOfThisGround <;> simp [canRevokeOn,AuthorityToRevoke,h]
  grind

def authorized (q : Permission) (through : Date) :=
  q.assessed.valid && q.assessed.stamp ≤ through.stamp &&
  (!q.grantedByCDTFAAfterConsultingDMV || eligibleGrant q) &&
  q.notifiedOfThisGround.all (fun n => n.valid && q.assessed.stamp ≤ n.stamp && n.stamp ≤ through.stamp) &&
  q.actuallyRevoked.all (fun v => v.valid && canRevokeOn q v && v.stamp ≤ through.stamp)

def protectedOn (q : Permission) (day : Date) :=
  q.grantedByCDTFAAfterConsultingDMV && eligibleGrant q && q.assessed.stamp ≤ day.stamp &&
   q.actuallyRevoked.all (fun d => day.stamp < d.stamp)

def Released (q : Permission) (day : Date) :=
  QualifiesForGrant q ∧ q.grantedByCDTFAAfterConsultingDMV ∧ q.assessed.stamp ≤ day.stamp ∧
   ¬∃ d, q.actuallyRevoked = some d ∧ d.stamp ≤ day.stamp

theorem actual_decision_controls (q : Permission) (d : Date) :
    protectedOn q d ↔ Released q d := by
  cases h : q.actuallyRevoked <;> simp [protectedOn,Released,eligibility_at_issuance,h] <;> grind

inductive Recreational where
  | truckMounted | permanentlyTowableWithoutPermit | parkTrailer | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure DealerSale where
  asOf : Date
  sale : Date
  license : Registration.DealerClass
  originallyLicensed : Date
  retail : Bool
  motorVehicleSubjectToRegistration : Bool
  rv18010 : Recreational
  sellerPermitReinstatedWithinTwoYearsAtScheduling : Bool
  findingOfUnderreportingWithinTwoYearsAtScheduling : Bool
  precedingCalendarYearRetailSalesAtScheduling : Nat
  startApprovedForOperationalNeeds : Option Date
  decision : Option Permission
  deriving Repr, ToJson, FromJson

def dealerRecord (t : DealerSale) : Registration.Dealer :=
  ⟨t.license,t.retail && t.motorVehicleSubjectToRegistration,t.rv18010 != .other,
    t.sale.stamp,t.originallyLicensed.stamp,
    t.sellerPermitReinstatedWithinTwoYearsAtScheduling || t.findingOfUnderreportingWithinTwoYearsAtScheduling,
    t.precedingCalendarYearRetailSalesAtScheduling,t.startApprovedForOperationalNeeds.map Date.stamp⟩

def licensedRetail (t : DealerSale) :=
  20210101 ≤ t.sale.stamp && t.license == .licensed11700 && t.motorVehicleSubjectToRegistration &&
    t.rv18010 == .other && t.retail

def CoveredDealerSale (t : DealerSale) :=
  t.retail ∧ t.motorVehicleSubjectToRegistration ∧ t.license = .licensed11700 ∧
   t.sale.stamp ≥ 20210101 ∧
   t.rv18010 ∉ [Recreational.truckMounted,.permanentlyTowableWithoutPermit,.parkTrailer]

def FirstDealers (t : DealerSale) :=
  20190101 ≤ t.originallyLicensed.stamp ∨ t.sellerPermitReinstatedWithinTwoYearsAtScheduling ∨
    t.findingOfUnderreportingWithinTwoYearsAtScheduling

def Schedule (t : DealerSale) (latest : Nat) :=
  (FirstDealers t ∧ latest = 20210101) ∨
  (¬FirstDealers t ∧ 300 < t.precedingCalendarYearRetailSalesAtScheduling ∧ latest = 20260101) ∨
  (¬FirstDealers t ∧ t.precedingCalendarYearRetailSalesAtScheduling ≤ 300 ∧ latest = 20230101)

theorem class_and_deadline (t : DealerSale) (d : Nat) :
    (licensedRetail t ↔ CoveredDealerSale t) ∧
    (Registration.latest (dealerRecord t) = d ↔ Schedule t d) := by
  constructor
  · cases h : t.rv18010 <;> simp [licensedRetail,CoveredDealerSale,h]
    grind
  · have early : Registration.early (dealerRecord t) ↔ FirstDealers t := by
      simp [Registration.early,dealerRecord,FirstDealers]
      grind
    simp only [Schedule,←early,Registration.latest]
    cases Registration.early (dealerRecord t) <;> simp [dealerRecord] <;> grind

def remitsToDMV (t : DealerSale) :=
  licensedRetail t && Registration.start (dealerRecord t) ≤ t.sale.stamp &&
    !t.decision.any (fun q => protectedOn q t.sale)

def ByVehicleDepartment (t : DealerSale) :=
  CoveredDealerSale t ∧ (∀ q, t.decision = some q → ¬Released q t.sale) ∧
    ((t.startApprovedForOperationalNeeds = none ∧ 20210101 ≤ t.sale.stamp) ∨
      ∃ d, t.startApprovedForOperationalNeeds = some d ∧ d.stamp ≤ t.sale.stamp)

theorem phased_automatic_and_actual (t : DealerSale) : remitsToDMV t ↔ ByVehicleDepartment t := by
  have spec := (class_and_deadline t 0).1
  cases k : t.decision <;> cases j : t.startApprovedForOperationalNeeds <;>
    simp [remitsToDMV,ByVehicleDepartment,Registration.start,dealerRecord,k,j,←spec,←actual_decision_controls] <;> grind

end TaxLaw.CheckCorporate
