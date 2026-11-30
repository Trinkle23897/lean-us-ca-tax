import TaxLaw.TreasuryRetailReceipts

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive RoadAgency where
  | county | city | combined
  deriving Repr, ToJson, FromJson, DecidableEq
structure RoadShare where
  who : RoadAgency
  incorporation : Date
  feePaidAndExemptVehicles : Nat × Nat
  roadLengths : Nat × Nat
  combinedOtherNonStateRoadsInNumerator : Nat
  latestDRUPopulation : Option Nat
  section11005_3Population : Option Nat
  allCitiesPopulation : Nat
  deriving Repr, ToJson, FromJson
def roadCityPopulation (after : Bool) (q : RoadShare) :=
  q.latestDRUPopulation.orElse fun _ =>
    if q.incorporation.valid && q.incorporation.stamp > (if after then 20080101 else 19980101)
      then q.section11005_3Population else none
def localityFraction (part total : Nat) : Option Rat := do
  guard (part ≤ total && total > 0)
  return (part : Rat) / total
structure LocalRoadGrants where
  vehicle : Rat
  distance : Rat
  city : Rat
  deriving Repr, DecidableEq
def shareOfRoadGrant (after : Bool) (q : RoadShare) (countyPool cityPool : Rat) : Option LocalRoadGrants := do
  let combined := q.who == .combined
  let miles := q.roadLengths.1 + (if combined then q.combinedOtherNonStateRoadsInNumerator else 0)
  let vehicles ← if q.who == .city then some 0 else localityFraction q.feePaidAndExemptVehicles.1 q.feePaidAndExemptVehicles.2
  let roads ← if q.who == .city then some 0 else localityFraction miles q.roadLengths.2
  let population ← if q.who == .county then some 0 else
    (roadCityPopulation after q).bind (fun n => localityFraction n q.allCitiesPopulation)
  return ⟨countyPool*vehicles*3/4,countyPool*roads/4,cityPool*population⟩
inductive RoadUse where
  | patch | overlayAndSeal | rehabilitation | reconstructOverlayOrSeal
  | widen (nonFreewayMinimum3R increasesCapacityPurpose : Bool)
  | stormOrPrevention (winterRoadDrainageOrMitigation presidentialArea erEligible femaEligible : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson
def allowedRoadUse : RoadUse → Bool
  | .patch | .overlayAndSeal | .rehabilitation | .reconstructOverlayOrSeal => true
  | .widen meets increases => meets && !increases
  | .stormOrPrevention work disaster er fema => work && disaster && !er && !fema
  | .other => false
structure RoadDollars where
  recurringGeneral : Nat
  recurringUnrestricted : Nat
  oneTime : Nat
  deriving Repr, ToJson, FromJson
def localEffort (p : RoadDollars) := p.recurringGeneral + p.recurringUnrestricted
structure RoadAdministration where
  district : RoadShare
  purpose : RoadUse
  prior1996through98 : List RoadDollars
  newCityTotalThroughDecember2000 : RoadDollars
  controllerYearsIncorporatedThrough2000 : Nat × Nat
  current : RoadDollars
  next : Option RoadDollars
  amountsAllocatedThisFiscalYear : Nat
  validSpendingThroughNextJune : Nat
  controllerAdditionalDataRequestReceived : Option Date
  completeResponse : Option Date
  suppliedIncompleteData : Bool
  evaluatedOn : Date
  deriving Repr, ToJson, FromJson
def recentlyIncorporated (r : RoadAdministration) :=
  r.district.who != .county && r.district.incorporation.stamp > 19960701
def roadSpendingFloor (r : RoadAdministration) : Option Rat := do
  guard (r.district.who == .county || r.district.incorporation.valid)
  if recentlyIncorporated r then
    let (n,d) := r.controllerYearsIncorporatedThrough2000
    guard (r.district.incorporation.stamp ≤ 20001231 && n > 0 && d > 0 && 2*n ≤ 9*d)
    return (localEffort r.newCityTotalThroughDecember2000 : Rat)*d/n
  guard (r.prior1996through98.length == 3)
  return ((r.prior1996through98.map localEffort).sum : Rat)/3
def roadYearMet (r : RoadAdministration) (floor : Rat) := decide ((localEffort r.current : Rat) ≥ floor)
def roadMakeUp (r : RoadAdministration) (floor : Rat) :=
  r.next.any fun s => ((localEffort r.current + localEffort s : Nat) : Rat) ≥ 2*floor
def roadRecordsDue (r : RoadAdministration) :=
  r.controllerAdditionalDataRequestReceived.map (California.Statute.plusDays 120)
def mayWithholdRoads (r : RoadAdministration) :=
  paidByDate r.evaluatedOn r.controllerAdditionalDataRequestReceived &&
    (r.suppliedIncompleteData || (roadRecordsDue r).any
      (fun d => d.stamp < r.evaluatedOn.stamp && !paidByDate d r.completeResponse))
structure RoadQuarter where
  whenDue : Date
  estimateWithFinance : Bool
  motorFuelPortionOf7102Balance : Nat
  writtenNoticeToController : Bool
  suspensionUnderXIXB : Nat
  noLocalAllocationEntireFiscalYear : Bool
  agency : RoadAdministration
  laMetro : Bool
  lastProgramEncumbranceLiquidated : Option Date
  useRoadCashForBudgetedCostsAndReplace : Bool
  loan : TreasuryLoan
  deriving Repr, ToJson, FromJson
def reliefBeforeSplit (d : Date) :=
  if d.stamp < 20030701 || d.stamp > 20080630 then 0
  else if d.stamp ≥ 20080401 then 9340000000 else 16950000000
def noCountyOrCityTransfer (y : Nat) := y == 2006 || y == 2007
def roadPaymentDelayed (day : Date) := day.stamp / 100 == 200910 || day.stamp / 100 == 201001
def roadSpendingRows (r : RoadAdministration) (y : Nat) (active waived : Bool) :=
  let who := r.district.who
  let use := r.purpose
  let due : Date := ⟨y+2,6,30⟩
  let past := r.evaluatedOn.valid && r.evaluatedOn.stamp > due.stamp
  let need := active && !waived
  let level := roadSpendingFloor r
  let yearMet := level.any (roadYearMet r)
  let cured := r.evaluatedOn.valid && r.evaluatedOn.stamp > (Date.mk (y+1) 6 30).stamp && level.any (roadMakeUp r)
  let repay := need && past && level.isSome && r.next.isSome && !yearMet && !cured
  let left := r.amountsAllocatedThisFiscalYear-r.validSpendingThroughNextJune
  let test := fun b => regionalRow (active && b) "Qualifying use."
  [regionalRow active "Keep local grants separate.",
    regionalRow (active && who == .city) "Designated city transportation account.",
    regionalRow (active && who == .county) "County road fund.",
    regionalRow (active && who == .combined) "Designated city and county transportation account.",
    test (allowedRoadUse use) ++ regionalRow (active && !allowedRoadUse use) "Ineligible use.",
    test (use == .patch || use == .overlayAndSeal), test (use == .patch), test (use == .overlayAndSeal),
    test (use == .overlayAndSeal || use == .reconstructOverlayOrSeal || use == .widen true false),
    test (use == .stormOrPrevention true true false false),
    regionalRow (need && (yearMet || cured)) "Local spending requirement met." ++
      regionalRow waived "§7104.1 suspension without local apportionment. No maintenance-of-effort duty.",
    measured (need && level.isSome) (level.getD 0) ++ regionalAmount need (localEffort r.current) ++
      seek (need && level.isNone) "Verify historical floor, incorporation period and Controller average.",
    regionalRow (need && recentlyIncorporated r) "Use Controller average during incorporated portion through December 2000.",
    regionalRow need "Controller may request further data." ++ dueOn (need && (roadRecordsDue r).isSome)
      ((roadRecordsDue r).getD due) ++ regionalRow (need && mayWithholdRoads r) "May withhold payment.",
    regionalRow need "May audit. Reallocate amounts withheld or returned for insufficient effort to qualifying localities." ++
      regionalRow repay "Reimburse state." ++ regionalAmount repay r.amountsAllocatedThisFiscalYear,
    regionalRow (need && !yearMet && cured) "Two-year aggregate cures single-year shortfall." ++
      seek (need && !yearMet && !cured && !repay) "Check following-year expenditure before final recovery.",
    dueOn need due ++ regionalRow (need && past && left > 0)
      "Return and reallocate unspent balance by formula. Included in any full reimbursement." ++ regionalAmount (need && past) left]
def roadFundRows (src : String) (later : Bool) (p : RoadQuarter) : Plan RegionalEffect :=
  let d := p.whenDue
  let y := projectFiscal d
  let active := d.valid && (if later then y ≥ 2008 else y ≥ 2003 && y < 2008)
  let ordered := active && p.estimateWithFinance && p.writtenNoticeToController &&
    p.suspensionUnderXIXB ≤ p.motorFuelPortionOf7102Balance
  let total := p.motorFuelPortionOf7102Balance-p.suspensionUnderXIXB
  let first := reliefBeforeSplit d
  let ok := ordered && first ≤ total
  let pool : Rat := (total-first : Nat)
  let state := pool/5
  let locals := if noCountyOrCityTransfer y then 0 else pool/5
  let boost := TraderRights.transportAll y
  let transit := if boost then state else if later then state/4 else state/2
  let grant := shareOfRoadGrant later p.agency.district locals locals
  let a := grant.getD ⟨0,0,0⟩
  let apportioned := ok && grant.isSome
  let suspended := active && !later && p.suspensionUnderXIXB > 0 && p.noLocalAllocationEntireFiscalYear
  let localTerms := roadSpendingRows p.agency y active suspended
  let controller := measured ok ((state-transit)/2) ++ regionalRow (ok && !boost && (later || y == 2007))
    "Controller share continuously appropriated."
  let start := [regionalRow active "Transportation Investment Fund continuously appropriated. Apply §7104.4 succession.",
    regionalRow active "Quarterly duties.", regionalAmount (active && p.estimateWithFinance) p.motorFuelPortionOf7102Balance,
    regionalRow active "Board informs Controller in writing.",regionalAmount ordered total,
    regionalRow ordered "Apportion in statutory order subject to local eligibility, appropriation and suspension." ++
      seek (active && !ok) "Verify suspension, estimate, available money and any statutory repayment."]
  let oldPriority := [regionalAmount active first]
  let pt := [measured ok state,measured (ok && !boost) transit ++
    regionalRow (ok && !boost) "§99315 subject to appropriation.",controller,controller]
  let override := [measured (ok && boost) state ++ regionalRow (ok && boost) "All for §99315 subject to appropriation."]
  let split := [measured ok (pool-state-2*locals)] ++ (if later then [measured ok (2*locals)] else []) ++
    [measured ok locals ++ seek (ok && grant.isNone) "Verify county roads, vehicle and city population shares.",
    measured apportioned a.vehicle, measured apportioned a.distance,
    measured ok locals ++ measured apportioned a.city]
  let residents := regionalRow active "Use most recent Finance population. Apply §11005.3 only for unlisted new cities."
  let finish := Procedure.later ⟨2008,6,30⟩ p.lastProgramEncumbranceLiquidated
  let tail := if later then [residents,
    regionalRow (active && roadPaymentDelayed d) "Defer local portions until May 31, 2010.",
    regionalRow (roadPaymentDelayed d && p.useRoadCashForBudgetedCostsAndReplace)
      "May bridge from road balances including bonds. Replace on repayment. Accrue to proper source.",
    treasuryLoanRows true p.loan]
    else [regionalRow (active && p.laMetro) "Give 1996 bus consent decree priority for §§99313–14 shares.", residents,
      regionalRow active "Disregard contemporaneous §11005.3 amendments.",
      regionalRow true "Inoperative at later of liquidation and June 30, 2008. Repeal next January 1." ++
        startsOn (p.lastProgramEncumbranceLiquidated.any Date.valid) finish ++
        startsOn (p.lastProgramEncumbranceLiquidated.any Date.valid) ⟨finish.year+1,1,1⟩]
  ⟨src,start ++ (if later then [] else oldPriority) ++ pt ++ (if later then override else []) ++
     split ++ localTerms ++ tail⟩
def countyAndCity : RoadShare := ⟨.combined,⟨1901,7,1⟩,(10,1000),(48,3000),12,some 25000,none,2500000⟩
def roadOffice (y : Nat) : RoadAdministration :=
  ⟨countyAndCity,.widen true false,List.replicate 3 ⟨12000,8000,999⟩,⟨0,0,0⟩,(0,1),
    ⟨11000,8000,1000⟩,some ⟨16000,5000,0⟩,50000000,49900000,none,none,false,⟨y+2,7,1⟩⟩
def roadQuarterExample (later : Bool) : RoadQuarter :=
  let year := if later then 2009 else 2005
  ⟨⟨year,10,1⟩,true,36950000000,true,0,false,roadOffice year,false,some ⟨2012,7,31⟩,true,⟨true,false,80000,20000⟩⟩
theorem road_effort_and_priority :
    roadSpendingFloor (roadOffice 2005) = some 20000 ∧ roadYearMet (roadOffice 2005) 20000 = false ∧
    roadMakeUp (roadOffice 2005) 20000 ∧ reliefBeforeSplit ⟨2008,4,1⟩ = 9340000000 ∧
    shareOfRoadGrant true countyAndCity 40000 40000 = some ⟨300,200,400⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
