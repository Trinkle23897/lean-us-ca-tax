import TaxLaw.CaliforniaBuildingMethods
import TaxLaw.PassengerAndListedProperty
import TaxLaw.LeasesAndBeneficiaries

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ExpenseLaw

def acceleratedCA (p : Machine.Work) : List Finding :=
  let ok := p.depreciableTangible && p.years≥3
  [amountIf true (Machine.acceleratedPart p),
   amountIf (ok && p.constructionCompletedAfter1958) (min p.basis p.portionBuiltAfter1958),
   amountIf (ok && p.purchasedOriginalUseAndAcquisitionAfter1958) p.basis]

def salvageCA (p : Machine.Salvage) : List Finding :=
  [optionalAmount (reducedValue p) ++ reviewIf ((reducedValue p).isNone) "Verify eligibility and the 10%-of-basis limit on reducing salvage.",
   instructionIf (p.depreciablePersonalOtherThanLivestock && p.life≥3) "Depreciable personal property other than livestock with life ≥3."]

def leaseBasisCA (p : Nat × Bool) : List Finding :=
  let q := purchasedBasis p
  [amountIf true q.1,instructionIf p.2 "Acquired subject to lease.",optionalAmount q.2,amountIf p.2 q.1]

def officialCarCA (p : Machine.Car × Bool) : List Finding :=
  let c := p.1
  let q := allowedAuto true c
  [optionalAmount q ++ reviewIf q.isNone "Verify business share and year since 2025 service.",
   instructionIf true "Modify §280F under (b), subject to (c).",
   instructionIf (!p.2) "Use Part 11 depreciation.",
   instructionIf (!p.2) "Use Part 11 class-life asset depreciation range.",
   instructionIf true "Omit investment credit.",
   instructionIf p.2 "Retain federal §168 definitions for §24356.7 assets.",
   instructionIf true "Exclude TCJA §13202(a)." ++ optionalAmount q]

inductive RecoveryMethodCA where
  | straight | declining | digits | consistent | otherwiseReasonable | incomeForecast
  deriving Repr, DecidableEq, FromJson, ToJson

/-- One full year on one homogeneous slice of basis after elections.
    An 'other' or forecast amount is the independently substantiated
    state amount. If accelerated basis is mixed, separate the slices. -/
structure RecoveringAsset where
  work : Machine.Work
  yearNumber : Nat
  salvageValue : Nat
  alreadyRecovered : Nat
  method : RecoveryMethodCA
  decliningPercent : Nat := 200
  endsAfter1958 : Bool := true
  business : Bool := true
  producesIncome : Bool := false
  building : Option DepreciatedBuilding := none
  vines : Option Machine.Vines := none
  governmentOrExemptADSMaximum : Option Nat := none
  otherStateAmount : Option Nat := none
  firstTwoThirdsCumulativeCeilingMet : Bool := false
  leasedBuildingOrImprovement : Bool := false
  excluded168f : Bool := false
  lessorForLessee : Bool := false
  irrevocableAbandonmentOrDisposalOnLeaseTermination : Bool := false
  leaseMonths : Nat := 0
  successiveRelatedSimilarMonths : Nat := 0
  renewalMonths : Nat := 0
  renewAtFutureMarketMonths : Nat := 0
  realRentalOrNonresidential : Bool := false
  deriving Repr, ToJson, FromJson

def leaseTermCA (x : RecoveringAsset) :=
  x.leaseMonths + x.successiveRelatedSimilarMonths + x.renewalMonths +
    (if x.realRentalOrNonresidential then 0 else x.renewAtFutureMarketMonths)

def fullYearRecovery (x : RecoveringAsset) : Option Nat := do
  if !x.business && !x.producesIncome then return 0
  let vine := x.vines.bind (replacement true)
  let life := (vine.map (·.years)).getD x.work.years
  let base := x.work.basis
  let room := base - x.salvageValue - x.alreadyRecovered
  if life == 0 || x.yearNumber == 0 || base < x.salvageValue+x.alreadyRecovered ||
      vine.any (!·.certificateObtained) then return ← none
  let percent := (x.building.map realDecliningPercent).getD 200
  let code := (x.building.map buildingLimit).getD .outside
  let statutory := x.endsAfter1958 && life≥3 &&
    (code == .usedLongLife || code == .ordinary ||
      Machine.acceleratedPart {x.work with years := life} == base)
  let round := fun (n d : Nat) => (n+d/2)/d
  let n ← match x.method with
    | .straight => some (round (base-x.salvageValue) life)
    | .declining =>
      if statutory && x.decliningPercent>0 && x.decliningPercent≤percent then
        some (round ((base-x.alreadyRecovered)*x.decliningPercent) (100*life)) else none
    | .digits =>
      if statutory && percent == 200 then
        some (round ((base-x.salvageValue)*(life+1-x.yearNumber)*2) (life*(life+1))) else none
    | .consistent =>
      if statutory && percent≥150 && x.firstTwoThirdsCumulativeCeilingMet then x.otherStateAmount else none
    | .otherwiseReasonable =>
      if percent≥150 || x.building.any (·.separateFTBReasonableMethod) then x.otherStateAmount else none
    | .incomeForecast => x.otherStateAmount
  let foreign := (x.building.bind foreignCap).getD n
  return min room (min n (min foreign (x.governmentOrExemptADSMaximum.getD n)))

def wearRows (x : RecoveringAsset) : List Finding :=
  let used := x.business || x.producesIncome
  let ins := instructionIf
  let statutory := used && x.endsAfter1958
  let lease := used && x.leasedBuildingOrImprovement && !x.excluded168f
  let vine := x.vines.bind (replacement true)
  let forecast := used && x.method == .incomeForecast
  let claim := fullYearRecovery x
  [optionalAmount claim ++ reviewIf (used && claim.isNone) "Verify adjusted basis, eligible method, life, prior allowances and period.",
   ins x.business "Used in trade or business.",
   ins x.producesIncome "Held for production of income.",
   ins statutory "Post-1958 illustrative methods under FTB rules.",
   optionalAmount (if x.method == .straight then claim else none),
   optionalAmount (if x.method == .declining then claim else none),
   optionalAmount (if x.method == .digits then claim else none),
   optionalAmount (if x.method == .consistent then claim else none),
   ins (x.method == .otherwiseReasonable) "Independent §24349(a) reasonable allowance.",
   countIf vine.isSome (vine.map (·.years) |>.getD 0) ++ ins vine.isSome "Obtain and retain written proof of necessary replanting from an authorized independent pest-management adviser or state commissioner or adviser." ++ reviewIf (vine.any (!·.certificateObtained)) "Restoration certificate outstanding.",
   optionalAmount x.governmentOrExemptADSMaximum,
   ins lease "Use §24349 for improvements or buildings erected on leased property.",
   ins (lease && x.lessorForLessee && x.irrevocableAbandonmentOrDisposalOnLeaseTermination) "Lessor treats the improvement as disposed of for gain or loss.",
   ins (lease && x.lessorForLessee) "Improvement by lessor for lessee.",
   ins (lease && x.irrevocableAbandonmentOrDisposalOnLeaseTermination) "Irrevocable abandonment or disposal at lessee termination.",
   ins x.excluded168f "Exclude subdivision (e). A federal §168(f)(1) election binds and replaces a separate state election.",
   countIf lease (leaseTermCA x),
   countIf lease (x.renewalMonths+(if x.realRentalOrNonresidential then 0 else x.renewAtFutureMarketMonths)),
   countIf lease x.successiveRelatedSimilarMonths,
   countIf (lease && x.realRentalOrNonresidential) x.renewAtFutureMarketMonths,
   optionalAmount (if forecast then claim else none),
   ins forecast "Use §19521 instead of §460(b)(7).",
   ins forecast "Use Part 10.2 except Article 2 beginning at §19021 and §§19142 through 19150 for §167(g)(5)(D).",
   ins forecast "Omit §167(g)(5)(E) distribution costs rule.",
   ins forecast "Omit §167(g)(7) participations and residuals rule."]

def decliningMachineCA : RecoveringAsset :=
  { work := ⟨true,10,false,0,true,100000⟩, yearNumber := 2, salvageValue := 5000,
    alreadyRecovered := 20000, method := .declining }
def passengerCA : Machine.Car × Bool := (autoUse 10000,false)

theorem asset_cost_restrictions :
    fullYearRecovery decliningMachineCA = some 16000 ∧
    fullYearRecovery {decliningMachineCA with decliningPercent := 201} = none ∧
    fullYearRecovery {decliningMachineCA with governmentOrExemptADSMaximum := some 4500} = some 4500 ∧
    allowedAuto true passengerCA.1 = some 3860 ∧ allowedAuto false passengerCA.1 = some 18000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
