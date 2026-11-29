import TaxLaw.AggregatePrice
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
structure LeaseBack where
  publiclyOwnedSimultaneousLeaseDuty : Bool
  monthsObligated : Nat
  totalMonths : Nat
  separateControlBarred : Bool
  repurchaseEntireRights : Bool
  maxPVReceivableIncludingRepurchase : Nat
  pvPayable : Nat
  deriving ToJson, Repr, FromJson
def nonIndependent (x : LeaseBack) :=
  x.publiclyOwnedSimultaneousLeaseDuty && x.totalMonths > 0 && 100*x.monthsObligated ≥ 85*x.totalMonths &&
  x.separateControlBarred && x.repurchaseEntireRights && x.maxPVReceivableIncludingRepurchase ≤ x.pvPayable
def leaseback : Article "CA:107.8" := ⟨direct nonIndependent (fun _ => "No independent possession")⟩
structure Military where
  meetsEachOfFourteenConditionsOf107_4a : Bool
  rentedToNonmemberPublic : Bool
  residentPropertyManagementOrMaintenanceEmployee : Bool
def publicOccupant (x : Military) :=
  x.rentedToNonmemberPublic && !x.residentPropertyManagementOrMaintenanceEmployee
def militaryHomes : Article "CA:107.4" :=
  ⟨asRule ⟨Military.meetsEachOfFourteenConditionsOf107_4a,publicOccupant,
    fun _ => "No independent possession",
    fun _ => "No §107.4 exclusion. Contractor reports preceding lien date units by February 15 and bears applicable tax."⟩⟩
def publicHousing : Article "CA:107.10" :=
  ⟨direct (fun publicProjectLowAndAffordable : Bool × Bool × Bool =>
     publicProjectLowAndAffordable.1 && publicProjectLowAndAffordable.2.1 && publicProjectLowAndAffordable.2.2)
    (fun _ => "No independent possession")⟩
structure Occupancy where
  claimedLandOrImprovementWithSeparateControlBeyondAgency : Bool
  durableReasonablyCertainForDeterminablePeriod : Bool
  beneficialAndAbleToExcludeInterference : Bool
  namedExclusiveUseOrPresumptionDefeated : Bool
  ownershipCoupledInSamePerson : Bool
  housing107_4Or107_10 : Bool
  back : Option LeaseBack
  separatelyTaxableImprovementsOnExemptLand : Bool
  deriving Repr, ToJson, FromJson
def excluded (x : Occupancy) := x.housing107_4Or107_10 || x.back.any nonIndependent
def interestLand (x : Occupancy) :=
  x.claimedLandOrImprovementWithSeparateControlBeyondAgency && x.durableReasonablyCertainForDeterminablePeriod &&
  x.beneficialAndAbleToExcludeInterference && x.namedExclusiveUseOrPresumptionDefeated &&
    !x.ownershipCoupledInSamePerson && !excluded x
def interest (x : Occupancy) := interestLand x || x.separatelyTaxableImprovementsOnExemptLand
def possessory : Article "CA:107" := ⟨onFacts interest⟩
theorem improvements_separate (x : Occupancy) (h : excluded x) :
    interest x = x.separatelyTaxableImprovementsOnExemptLand := by simp [interest,interestLand,h]
structure Contract where
  occupancy : Occupancy
  mayCreateTaxablePublicPrivateWrittenInterest : Bool
  adequateWarning : Bool
  actualKnowledgeEstablished : Bool
  taxableTermDollars : Nat
  deriving Repr, ToJson, FromJson
structure Notice where
  subdivisionALand : Bool
  possessoryInterest : Bool
  noticeRequired : Bool
  potentialTermRecoveryDollars : Nat
  invalidFromMissingNotice : Bool
  deriving Repr, ToJson, DecidableEq
def knowledge (c : Contract) : Notice :=
  let need := c.mayCreateTaxablePublicPrivateWrittenInterest
  let actual := interest c.occupancy
  ⟨interestLand c.occupancy,actual,need,
    if need && !c.adequateWarning && !c.actualKnowledgeEstablished && actual then c.taxableTermDollars else 0,false⟩
def prescribedWarning : Article "CA:107.6" := ⟨onFacts knowledge⟩
theorem informed (x : Contract) (proof : x.actualKnowledgeEstablished) :
    (knowledge x).potentialTermRecoveryDollars = 0 ∧ (knowledge x).invalidFromMissingNotice = false := by
  simp [knowledge,proof]
def rent (know : Bool) : Contract :=
  ⟨⟨true,true,true,true,false,false,none,false⟩,true,false,know,16500⟩
def exemptLease (build : Bool) : Contract :=
  ⟨⟨false,true,true,true,false,false,some ⟨true,102,120,true,true,500000,500000⟩,build⟩,true,false,false,
     if build then 850 else 0⟩
def missing (c : Contract) : Except String Notice := do
  if (c.taxableTermDollars > 0 && !interest c.occupancy) ||
      c.occupancy.back.any (fun s => s.monthsObligated > s.totalMonths || s.totalMonths == 0) then
    throw "Review property-specific control finding, presumption of exclusivity, contract and term."
  return knowledge c
end TaxLaw.Parcel
