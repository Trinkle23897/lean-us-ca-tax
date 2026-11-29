import TaxLaw.DealerAdvance
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
inductive Actor where
 | city | county | special | school | superintendent | college | educationFund | redevelopment
 deriving DecidableEq,Repr,ToJson,FromJson
def localAgency (a : Actor) := a == .city || a == .county || a == .special
def education (a : Actor) := a == .school || a == .superintendent || a == .college
structure Receipts where
 assessedLevy : Nat
 stateHomeReimbursement : Nat
 priorJuly1978VotedDebt : Nat
 votedTwoThirdsRealtyBondsFromJune4_1986 : Nat
 deriving Repr,FromJson,ToJson
def debt (r : Receipts) := r.priorJuly1978VotedDebt+r.votedTwoThirdsRealtyBondsFromJune4_1986
def pool (r : Receipts) := (r.assessedLevy-debt r)+r.stateHomeReimbursement
def jurisdictions : Article "CA:95" :=
  ⟨onFacts (fun q : Actor × Receipts => (localAgency q.1,localAgency q.1 || education q.1,pool q.2,
      "Treat each portion by county separately"))⟩
def inaugural : Article "CA:96" :=
  ⟨direct (fun fyAdjustedAgencySchoolAssistance : Nat × Nat × Nat × Nat => fyAdjustedAgencySchoolAssistance.1 == 1979)
    (fun (_,agencies,schools,aid) => (agencies+aid,schools-aid))⟩
structure Change where
  fiscal : Nat
  beforeRoll : Nat
  beforeAircraftIncluded : Nat
  currentRoll : Nat
  currentAircraftIncluded : Nat
  deriving Repr,ToJson,FromJson
def movement (r : Change) : Int :=
  let a := if r.fiscal ≥ 2022 then r.beforeAircraftIncluded else 0
  let b := if r.fiscal ≥ 2022 then r.currentAircraftIncluded else 0
  let before := (r.beforeRoll-a)*(if r.fiscal == 1981 then 4 else 1)
  let rate := if r.fiscal ≥ 1981 then 1 else 4
  (((r.currentRoll-b : Nat) : Int)-before)*rate
theorem remove_aircraft (r : Change) (fy : r.fiscal ≥ 2022) (extra : Nat) :
    movement {r with currentRoll := r.currentRoll+extra, currentAircraftIncluded := r.currentAircraftIncluded+extra} =
      movement r := by simp [movement,fy,Nat.add_sub_add_right]
structure Position where
  previousAllocation : Nat
  supplementalPrior : Nat
  territorialChangeAndOtherAdjustment : Int
  adjustedGrowthPPM : Nat
  mapFiled : Bool
  deriving Repr,ToJson,FromJson
def carried (s : Position) : Int :=
  (s.previousAllocation : Int) - s.supplementalPrior + s.territorialChangeAndOtherAdjustment
def projected (s : Position) (growth : Int) :=
  carried s + (if s.mapFiled then growth*s.adjustedGrowthPPM/1000000 else 0)
theorem no_map (s : Position) (no : !s.mapFiled) (amt : Int) : projected s amt = carried s := by
  simp at no
  simp [projected,no]
def carryover : Article "CA:96.1" :=
  ⟨direct (fun fyAndGeneralBase : Nat × Bool × Position => fyAndGeneralBase.1 ≥ 1980 && fyAndGeneralBase.2.1)
    (fun r => carried r.2.2)⟩
def excludeSupplemental : Article "CA:96.5" :=
  ⟨onFacts (fun v : Change × Int × Int × Position =>
     let (c,countyGrowth,rollChange,pos) := v
     if pos.mapFiled && rollChange != 0 then some (countyGrowth*movement c*pos.adjustedGrowthPPM,rollChange*1000000)
     else none)⟩
def factors : Article "CA:96.2" :=
  ⟨direct (fun ordinaryAndPriorReceiptsFyPostAreasAll : Bool × Bool × Nat × List Nat × Nat =>
      ordinaryAndPriorReceiptsFyPostAreasAll.1 && ordinaryAndPriorReceiptsFyPostAreasAll.2.2.2.2 > 0)
    (fun (_,prior,fy,areas,all) => (if fy ≥ 1980 && prior then fy-1 else fy,areas.sum,all))⟩
def reimbursed (a : Actor) (share : Nat) :=
 if education a || a == .educationFund then 0 else share
def currentCosts : Article "CA:95.3" :=
  ⟨direct (fun v : Nat × Actor × Nat × Nat × Nat => v.1 ≥ 1990 && v.2.2.2.2 > 0)
    (fun (_,role,base,priorAllowedExpense,total) =>
      (reimbursed role (base*priorAllowedExpense),total,"Deduct and add to county. Actual reasonable administration costs only."))⟩
def pastCosts : Article "CA:95.2" :=
  ⟨direct (fun fyCountyAndPriorCityShares : Nat × Nat × List Nat => fyCountyAndPriorCityShares.1 == 1990)
    (fun x => x.2.1 + x.2.2.sum)⟩
def excludeCost : Article "CA:95.4" :=
  ⟨onFacts (fun invoiceAndSection33672 : Nat × Nat => invoiceAndSection33672.1-invoiceAndSection33672.2)⟩
theorem education_separate (a : Actor) (n : Nat) (e : education a || a == .educationFund) :
    reimbursed a n = 0 := by simp [reimbursed,e]
end TaxLaw.Allot
