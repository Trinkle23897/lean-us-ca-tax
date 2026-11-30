import TaxLaw.ElectricityBonusTerms
import TaxLaw.ActiveCommunityInvestment

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive BenefitAward where
  | none | tract | indianLand | rentalProgram | economic
  deriving DecidableEq, Repr, ToJson, FromJson
structure ElectricityBenefit where
  householdIncome : Nat
  householdPovertyLine : Nat
  adjustedAreaMedian : Nat
  benefit : Nat
  deriving Repr, ToJson, FromJson

def qualifiesByPoverty (p : ElectricityBenefit) := decide (p.householdIncome < 2*p.householdPovertyLine)
def qualifiesByArea (p : ElectricityBenefit) := decide (5*p.householdIncome < 4*p.adjustedAreaMedian)
def householdQualifies (p : ElectricityBenefit) := qualifiesByPoverty p || qualifiesByArea p

structure BonusLoss where
  fullYears : Nat
  increasePreviouslyUsed : Nat
  monthsToRestorationFromActualOrImputedKnowledge : Option Nat
  reliefAvailableAndUnused : Bool
  generalCessation : Bool
  deriving Repr, ToJson, FromJson

def awardRestored (e : BonusLoss) := e.reliefAvailableAndUnused &&
  e.monthsToRestorationFromActualOrImputedKnowledge.any (fun m => m ≤ 12)
def awardRecapture (e : BonusLoss) :=
  if e.generalCessation || awardRestored e then 0
  else DRD.ratio (Incentives.rateRemaining e.fullYears) 5 e.increasePreviouslyUsed

structure CapacityAward where
  kind : BenefitAward
  tract : Option CommunityTract
  indianLand : Bool
  onParticipatingRentalBuilding : Bool
  benefitsEquitablyAllocated : Bool
  householdBenefits : List ElectricityBenefit
  otherBenefits : Nat
  belowMarketPower : Bool
  allocationReceived : Option Date
  allocatedWattsDC : Nat
  totalNameplateWattsDC : Nat
  lostEligibility : Option BonusLoss
  deriving Repr, ToJson, FromJson

def economicBeneficiaries (a : CapacityAward) :=
  let total := (a.householdBenefits.map ElectricityBenefit.benefit).sum + a.otherBenefits
  let eligible := ((a.householdBenefits.filter householdQualifies).map ElectricityBenefit.benefit).sum
  total > 0 && 2*eligible ≥ total

def capacityTier (a : CapacityAward) : Production.CommunityAward :=
  match a.kind with
  | .tract => if a.tract.any lowIncomeTract then .ten else .noAward
  | .indianLand => if a.indianLand then .ten else .noAward
  | .rentalProgram => if a.onParticipatingRentalBuilding && a.benefitsEquitablyAllocated then .twenty else .noAward
  | .economic => if economicBeneficiaries a then .twenty else .noAward
  | .none => .noAward

def timelyAward (a : CapacityAward) (placed : Date) :=
  a.allocationReceived.any (fun d => d.valid && ISO.within d 48 placed)
def assignedBonus (a : CapacityAward) (placed : Date) (eligible : Bool) (watts basis : Nat) :=
  if eligible && timelyAward a placed && watts < 5000000 && a.totalNameplateWattsDC > 0 then
    DRD.ratio (Production.extraPoints (capacityTier a)*min a.allocatedWattsDC a.totalNameplateWattsDC)
      (100*a.totalNameplateWattsDC) basis else 0

theorem bonus_excludes_five_megawatts (a : CapacityAward) (d : Date) (eligible : Bool)
    (w b : Nat) (big : w ≥ 5000000) : assignedBonus a d eligible w b = 0 := by
  have h : ¬w < 5000000 := by omega
  simp [assignedBonus,h]

def benefitAndCapacityRows (a : CapacityAward) (placed : Date) (eligible : Bool)
    (generationTest : Norm CreditEffect) (watts basis : Nat) : CreditRows :=
  let extra := assignedBonus a placed eligible watts basis
  let yes := decide (extra > 0)
  let tier := capacityTier a
  [[money eligible extra],
   [rateWhen yes (100*Production.extraPoints tier)],
   [rateWhen (yes && tier == .ten) 1000],
   [rateWhen (yes && tier == .twenty) 2000],
   [money yes extra,note yes "Prorated by allocated capacity capped at total nameplate."],
   [countWhen yes a.allocatedWattsDC],
   [countWhen yes a.totalNameplateWattsDC],
   [note eligible "Check award category and eligibility."],
   [note (eligible && watts < 5000000 && tier != .noAward) "Applicable facility."],
   [generationTest],
   [note (watts < 5000000) "Net AC output below five megawatts."],
   [note (tier != .noAward) "Qualifying location or low-income project."],
   [note (tier == .ten) "Low-income community or Indian land."],
   [note (tier == .twenty) "Qualifying rental building or economic benefit project."],
   [note (a.kind == .rentalProgram && tier == .twenty) "Residential benefit project."],
   [note a.onParticipatingRentalBuilding "Installed on participating assisted rental building."],
   [note a.benefitsEquitablyAllocated "Equitable allocation to occupants."],
   [note (economicBeneficiaries a) "At least half the benefits reach eligible households."],
   [countWhen eligible (a.householdBenefits.filter qualifiesByPoverty).length],
   [countWhen eligible (a.householdBenefits.filter qualifiesByArea).length],
   [note a.belowMarketPower "Include below-market electricity as financial benefit."],
   [money yes basis]]

def capacityExpirationRows (a : CapacityAward) (placed : Date) : CreditRows :=
  let expiration := ISO.afterMonths (a.allocationReceived.getD placed) 48
  let e := a.lostEligibility
  [[clause (a.allocationReceived.isSome && expiration.valid) False (.date expiration)],
   [note (a.allocationReceived.isSome && expiration.valid && placed.stamp > expiration.stamp) "Expired award contributes to unused capacity."],
   [money (e.any (fun t => !t.generalCessation)) ((e.map awardRecapture).getD 0),
    note (e.any awardRestored) "One timely restoration of award eligibility.",
    note (e.any (·.generalCessation)) "Apply general §50 instead of bonus-only recapture."]]

def capacityRows (a : CapacityAward) (placed : Date) (eligible nonCombustion : Bool)
    (watts basis : Nat) : CreditRows :=
  benefitAndCapacityRows a placed eligible (note nonCombustion "Excludes combustion or gasification.") watts basis ++
  [[note true "Treasury establishes annual allocation program by January 1, 2025."],
   [note a.allocationReceived.isSome "Capacity allocation subject to annual national limit."],
   [countWhen true 1800000000,note true "Annual direct-current watts from 2025 through applicable year."],
   [note true "Roll over unused capacity through third year after applicable year."],
   [note true "Carry unused 2024 §48(e) capacity into 2025."]] ++ capacityExpirationRows a placed

def discountedPower (income : Nat) : CapacityAward :=
  ⟨.economic,none,false,false,false,[⟨income,20000,50000,50⟩],50,true,
   some ⟨2025,1,14⟩,500000,1000000,none⟩

theorem strict_household_inclusive_project :
    assignedBonus (discountedPower 39999) ⟨2025,9,1⟩ true 999999 80000 = 8000 ∧
    assignedBonus (discountedPower 40000) ⟨2025,9,1⟩ true 999999 80000 = 0 ∧
    awardRecapture ⟨2,1000,some 12,true,false⟩ = 0 ∧
    awardRecapture ⟨2,1000,some 12,false,false⟩ = 600 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
