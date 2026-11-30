import TaxLaw.HousingBasisReduction
import TaxLaw.BusinessJointBooks

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution permits resolve prescribed_effect)

/-- One active calendar-year ordinary C corporation and one building.
    A separate California award uses the existing constant-basis path.
    Any transfer, subsidy, passive limitation, agency adjustment, prior
    carry reduction or income effect must be reconciled in these inputs. -/
structure HousingFiling where
  company : Corp.Corporation2025
  project : DwellingClaim
  stateAward : Option Incentives.Housing := none
  claims : CreditSchedule := ⟨[],[],[],true⟩
  sameBuildingActiveDirectOwnerNoSpecialLimits : Bool
  deriving Repr, ToJson, FromJson

structure HousingResult where
  federal : HousingCurrent
  caEarned : Nat
  caUnused : Nat
  verifyFinalCertificate : Bool
  recapture : HousingRestitution
  taxes : JointCreditResult
  deriving Repr, DecidableEq, ToJson

def companyHousingReady (q : HousingFiling) :=
  let s := q.company.state
  let x := q.project
  q.sameBuildingActiveDirectOwnerNoSpecialLimits && !s.bankOrFinancial &&
    s.solicitation.isNone && s.lowIncomeHousingCredit == 0 && !x.property.holding.estateOrTrust &&
    x.recapture.all (fun a => a.partnerCountAfterSpousesCombined == 0) &&
    q.claims.otherClaims.all (fun l => l.origin != 2025 || l.component != .c42) &&
    q.stateAward.all (fun ca => s.priorMinimumCredit == 0 && s.businessAboveTMT == 0 &&
      s.businessBelowTMT == 0 && s.unusedSpecialCreditAgainstAMT == 0 &&
      x.recapture.isNone && x.nonprofitLoan.isNone && x.property.growthHistory.isNone &&
      ca.inCreditYear == housingPeriod x.property && Incentives.complete ca &&
      Incentives.validOld ca.category && ca.sponsorAndProjectApprovedInState)

def incorporateHousing (q : HousingFiling) : Option HousingResult := do
  guard (companyHousingReady q)
  let x := q.project
  let us ← creditToOwner x
  guard (us.initialQualified ≤ us.closingQualified || us.complianceYear == 1 || x.recapture.isSome)
  let recapture ← currentRestitution x
  let localEarned := ((q.stateAward.map (Incentives.stateHousing false)).map (·.earned)).getD 0
  let localState := {q.company.state with lowIncomeHousingCredit := localEarned}
  let lot := {currentLot .c42 us.taxpayerCredit with service := some x.property.service}
  let schedule := {q.claims with otherClaims := lot :: q.claims.otherClaims}
  let (r,b) ← corporationWithGBC {q.company with state := localState} .standard schedule
  let taxes := companyAccounts r b
  -- §42(j)(4)(D) and (k)(4)(C). Assess tax and interest after §38.
  let add := recapture.taxable + recapture.interest
  let final := {taxes with usNetTax := taxes.usNetTax + add,combinedNetTax := taxes.combinedNetTax + add}
  return ⟨us,localEarned,localEarned-r.california.credits.toNat,
    localEarned > 0 && q.stateAward.any (·.usedCPACertificateOnly),recapture,final⟩

def housingFilingRule (k : String) (q : HousingFiling) : Option (Resolution HousingResult) := do
  guard (k == "US:42")
  let r ← incorporateHousing q
  return .onlyWhen true r r

theorem housingFiling_exact (k : String) (q : HousingFiling) (v : HousingResult) :
    resolve (housingFilingRule k) q = some v ↔ permits (housingFilingRule k) q v :=
  prescribed_effect _ _ _

def affordableFiling (first : Nat) : HousingFiling :=
  let home := Incentives.homes (2026-first)
  {company := {Cases.company with operatingProfit := home.profitAfterExpenses},
   project := {property := fundedHomes first 45000},stateAward := some home.building,
   sameBuildingActiveDirectOwnerNoSpecialLimits := true}

def oldHousingResult (n : Nat) :=
  (Incentives.allocatedHouse (Incentives.homes n)).toOption.map (fun r =>
    (r.taxes.company.netTax,r.taxes.usedUS,r.taxes.surplusCA,r.amendIfFinalDifferent))
def currentHousingResult (first : Nat) :=
  (incorporateHousing (affordableFiling first)).map (fun r =>
    (r.taxes.combinedNetTax,basketTotal r.taxes.business.used,r.caUnused,r.verifyFinalCertificate))

def apartmentSale (expected : Bool) : HousingFiling :=
  let h := affordableFiling 2024
  let loss : HousingLoss :=
    {previousBasisUsed := 500000,previousAdditional := 0,currentBasisUsed := 500000,
     soldInterest := true,expectsQualifiedRemainingUse := expected,originalCreditsBeforeLimit := 11250,
     recomputed38 := [⟨2024,11250,if expected then 11250 else 7500⟩],
     overpaymentInterestByYear := [if expected then 0 else 170],allVintagesAndAdjustmentsVerified := true}
  let dwelling := {h.project.property with holding := {qualifyingDays := 181}}
  {h with project := {property := dwelling,recapture := some loss}, stateAward := none}

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem housing_returns_agree :
    currentHousingResult 2025 = oldHousingResult 1 ∧
    currentHousingResult 2022 = oldHousingResult 4 ∧
    currentHousingResult 2015 = oldHousingResult 11 ∧
    (incorporateHousing (affordableFiling 2025)).map (·.caEarned) = some 45000 := by decide +kernel

theorem housing_return_after_sale :
    (incorporateHousing (apartmentSale false)).map
      (fun r => (r.federal.taxpayerCredit, r.recapture.taxable, r.recapture.interest)) =
        some (0,3750,170) ∧
    (incorporateHousing (apartmentSale true)).map
      (fun r => (r.federal.taxpayerCredit, r.recapture.taxable)) =
        some (DRD.ratio 181 365 45000,0) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
