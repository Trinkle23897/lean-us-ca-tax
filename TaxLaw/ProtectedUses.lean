import TaxLaw.CollegeAssets
namespace TaxLaw.CivicProperty
open SourceReading Procedure Merchants Lean
structure Parking where
  necessaryReligiousParking : Bool
  otherCommercial : Bool
  otherVehicleOrBicycleRevenue : Nat
  ordinaryNecessaryUpkeep : Nat
  churchOwnsLand : Bool
  members : Nat
  exclusiveParkingLeaseAndUse : Bool
  paysOrReimbursesTaxes : Bool
  ownerAndCountyAgreeRecapture : Bool
  changedUseInNextTwoFiscalYears : Bool
  threeYearsWithoutExemption : Nat
  deriving Repr,FromJson,ToJson
def qualifyingParking (q : Parking) := q.necessaryReligiousParking && !q.otherCommercial &&
 q.otherVehicleOrBicycleRevenue≤q.ordinaryNecessaryUpkeep &&
 (q.churchOwnsLand || (q.members≤500 && q.exclusiveParkingLeaseAndUse &&
    q.paysOrReimbursesTaxes && q.ownerAndCountyAgreeRecapture))
structure Agreement where
  exemptedThisYear : Bool
  ownerOwesOnBreach : Nat
  deriving DecidableEq,Repr,ToJson
def park (q : Parking) : Agreement :=
 let granted := qualifyingParking q
 ⟨granted,if granted && !q.churchOwnsLand && q.changedUseInNextTwoFiscalYears then
     q.threeYearsWithoutExemption else 0⟩
theorem leased_limit (q : Parking) (h : q.churchOwnsLand=false) (n : 500<q.members) :
 park q = ⟨false,0⟩ := by simp [park,qualifyingParking,h,Nat.not_le.mpr n]
def leased (n : Nat) : Parking := ⟨true,false,0,350,false,n,true,true,true,true,3210⟩
structure Polling where
  exempt214 : Bool
  registrarElectionAndWrittenRequest : Bool
  daysNotice : Nat
  religiousPractice : Bool
  affidavitLeadDays : Option Nat
  specifiedOrdinaryElectionDayUse : Bool
  qualifyingPreJuly1965Breach : Bool
def mustLend (p : Polling) :=
 p.exempt214 && p.registrarElectionAndWrittenRequest && p.daysNotice≥60 &&
 !(p.affidavitLeadDays.any (fun n => n≥45) &&
   ((p.religiousPractice && p.specifiedOrdinaryElectionDayUse) || p.qualifyingPreJuly1965Breach))
theorem prior_breach (p : Polling) (k : p.qualifyingPreJuly1965Breach)
 (a : p.affidavitLeadDays.any (fun n => n≥45)) : mustLend p = false := by simp [mustLend,a,k]
def volunteer (dept : Bool) (first : Date) (recognizedSupported exclusiveFireUse statutoryStatus certificate : Bool) :=
 dept && first.stamp≤19690101 && recognizedSupported && exclusiveFireUse && statutoryStatus && certificate
def religiousPurpose (exclusivelyReligious ownedOperatedByChurch statutoryMixedOrSchool solelyCollegiate : Bool) :=
 exclusivelyReligious || (ownedOperatedByChurch && statutoryMixedOrSchool && !solelyCollegiate)
def cemeteryScope : Article "CA:204" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (heldOrUsedOnlyBurialCare,forProfit) := q
    heldOrUsedOnlyBurialCare && !forProfit)⟩
def churchScope : Article "CA:206" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (buildingLandOrEquipment,exclusiveWorshipOrSection5) := q
    buildingLandOrEquipment && exclusiveWorshipOrSection5)⟩
def autoParking : Article "CA:206.1" :=
  ⟨onFacts park⟩
def religiousPurposeRule : Article "CA:207" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (religious,church,mixed,onlyCollege) := q
    religiousPurpose religious church mixed onlyCollege)⟩
def deemedUse : Article "CA:207.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (personalLeasedToChurch,solely207) := q
    personalLeasedToChurch && solely207)⟩
def exemptBonds : Article "CA:208" :=
  ⟨institution "Bond exemption as specified by article XIII §3(c)."⟩
def vessel : Article "CA:209" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (burdenTons,passengerOrFreightPrimary,forState) := q
    burdenTons>50 && passengerOrFreightPrimary && !forState)⟩
def duringConstruction : Article "CA:209.5" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool × Bool =>
    let (burden,displacement,hereUnderConstruction,interestOrSpecificPartsHeldThereByBuilder,forState) := q
    (burden>50 || displacement>100) && hereUnderConstruction && interestOrSpecificPartsHeldThereByBuilder && !forState)⟩
def growing : Article "CA:211" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (orchardFruitOrNut,vineyardGrape) := q
    if orchardFruitOrNut then some 4 else if vineyardGrape then some 3 else (none : Option Nat))⟩
def exhibition : Article "CA:213" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (personalExclusivelyBroughtAndUsedForExhibit,planRemoval,taxedElsewhere,paidThereWhenClaimed) := q
    personalExclusivelyBroughtAndUsedForExhibit && planRemoval && taxedElsewhere && paidThereWhenClaimed)⟩
def polling : Article "CA:213.5" :=
  ⟨onFacts mustLend⟩
def volunteerFire : Article "CA:213.7" :=
  ⟨onFacts (fun q : Bool × Date × Bool × Bool × Bool × Bool =>
    let (fireBody,firstExempt,governmentRecognitionSupport,onlyLocalFirePublicUse,currentStatus,filedClearance) := q
    volunteer fireBody firstExempt governmentRecognitionSupport onlyLocalFirePublicUse currentStatus filedClearance)⟩
end TaxLaw.CivicProperty
