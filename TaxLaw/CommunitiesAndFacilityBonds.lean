import TaxLaw.SameZoneBasis
namespace TaxLaw.StockExclusionLaw
open Lean
open Elections (FacilityIssue)
open California (Date)
open Markets (Fraction)
deriving instance Repr,FromJson,ToJson for FacilityIssue
structure Community where
 poverty : Fraction
 medianFamilyIncome : Nat
 statewideOrPossessionWideIncome : Nat
 metropolitanIncome : Option Nat
 netEmigrationOverTwentyYears : Int
 startingPopulation : Nat
 targetedByRegulation : Bool
 inNominatingJurisdiction : Bool
 deriving Repr,ToJson,FromJson
def localPercent (x : Community) :=
 if x.metropolitanIncome.isNone && 10*x.netEmigrationOverTwentyYears≥x.startingPopulation then 85 else 80
def comparator (x : Community) :=
 max x.statewideOrPossessionWideIncome (x.metropolitanIncome.getD 0)
def residence (x : Community) :=
 let ok:=x.targetedByRegulation || 5*x.poverty.owned≥x.poverty.total ||
   100*x.medianFamilyIncome≤localPercent x * comparator x
 if x.startingPopulation>0 && x.poverty.valid then some (ok,ok && x.inNominatingJurisdiction) else none
theorem low_income_and_jurisdiction (x : Community) (v : Bool × Bool) :
 residence x=some v ↔ x.startingPopulation>0 ∧ x.poverty.valid ∧
 (v.1=true ↔ x.targetedByRegulation ∨ 100*x.poverty.owned≥20*x.poverty.total ∨
     100*x.medianFamilyIncome≤localPercent x * comparator x) ∧
 (v.2=true ↔ v.1 ∧ x.inNominatingJurisdiction) := by
 cases v; simp [residence];grind
def outgoing (away : Int) : Community := ⟨⟨19,100⟩,85000,100000,none,away,50000,false,true⟩

/-- Calendar-year user. Use the issue date if the property was
    already in service and the proper service-date rule is verified. -/
structure UserWindow where
 issue : Date
 firstServiceAfter : Date
 year : Nat
 separatelyEligibleTradeAsModified : Bool
 expectedAtStartAndBonaFideEfforts : Bool
 barredBusiness1397Cd145 : Bool
 employeesCountingEligibleCommunities : Fraction
 deriving Repr,ToJson,FromJson
def initialTest (x : UserWindow) :=
 max x.issue.year (min x.firstServiceAfter.year (x.issue.year+3)) + 3
def laterWindow (x : UserWindow) :=
 !x.barredBusiness1397Cd145 &&
   100*x.employeesCountingEligibleCommunities.owned≥35*x.employeesCountingEligibleCommunities.total
def validWindow (x : UserWindow) :=
 x.issue.valid && x.firstServiceAfter.valid && x.issue.year≤x.year &&
 x.employeesCountingEligibleCommunities.valid
def accepted (x : UserWindow) :=
 let y:=initialTest x
 if validWindow x then
   some (y,x.separatelyEligibleTradeAsModified || (x.year<y && x.expectedAtStartAndBonaFideEfforts) ||
    (x.year≥y+3 && laterWindow x)) else none
theorem startup_and_testing (x : UserWindow) (v : Nat × Bool) :
 accepted x=some v ↔ validWindow x ∧ v.1=initialTest x ∧
 (v.2=true ↔ x.separatelyEligibleTradeAsModified ∨
   (x.year<v.1 ∧ x.expectedAtStartAndBonaFideEfforts) ∨
   (x.year≥v.1+3 ∧ ¬x.barredBusiness1397Cd145 ∧
     20*x.employeesCountingEligibleCommunities.owned≥7*x.employeesCountingEligibleCommunities.total)) := by
 cases v; simp [accepted,laterWindow];grind
def testYear (n : Nat) : UserWindow :=
 ⟨⟨2017,8,7⟩,⟨2019,1,1⟩,n,false,true,false,⟨7,20⟩⟩

structure Bond where
 shares : FacilityIssue
 dateIssued : Date
 zone : Round
 districtOfColumbia : Bool
 deriving Repr,ToJson,FromJson
def specialRounds (x : Bond) :=
 if x.dateIssued.stamp<20020101 then x.zone==.second
 else x.zone != .community && !x.districtOfColumbia
def localIssue (x : Bond) :=
 {x.shares with additionalDesignationEffective:=specialRounds x && x.shares.additionalDesignationEffective}
def designated (x : Bond) :=
 if x.dateIssued.valid && x.shares.shareOnEligibleZoneFacility.valid then
   let q:=localIssue x
   some (Elections.zoneExemptFacility q,Elections.zoneExemptFacility q && Elections.enlarged q)
 else none
def SpecialBond (x : Bond) :=
 specialRounds x ∧ x.shares.additionalDesignationEffective ∧
   x.shares.totalDesignatedFace≤Elections.specialCapacity x.shares
theorem waived_limits (x : Bond) (v : Bool × Bool) :
 designated x=some v ↔ x.dateIssued.valid ∧ x.shares.shareOnEligibleZoneFacility.valid ∧
 (v.1=true ↔
  (20*x.shares.shareOnEligibleZoneFacility.owned≥19*x.shares.shareOnEligibleZoneFacility.total ∨
    x.shares.principalAndIssuerGoodFaithCuredWithinReasonableTime) ∧
  (SpecialBond x ∨ x.shares.allocatedMaximumSameZone≤3000000 ∧ x.shares.allocatedMaximumAll≤20000000)) ∧
 (v.2=true ↔ v.1 ∧ SpecialBond x) := by
 have s:Elections.enlarged (localIssue x) ↔ SpecialBond x:=by
   change ((specialRounds x && x.shares.additionalDesignationEffective) &&
     decide (x.shares.totalDesignatedFace≤Elections.specialCapacity x.shares)) = true ↔ _
   simp [SpecialBond,and_assoc]
 rcases v with ⟨a,b⟩
 rw [←s]
 cases a <;>cases b <;>simp [designated,Elections.zoneExemptFacility,localIssue] <;>grind
def supportedBond (n : Nat) : Bond :=
 ⟨⟨⟨95,100⟩,false,true,4000000,22000000,230000000,false,n⟩,⟨2002,1,8⟩,.third,false⟩
end TaxLaw.StockExclusionLaw
