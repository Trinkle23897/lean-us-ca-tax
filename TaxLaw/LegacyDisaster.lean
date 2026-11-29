import TaxLaw.DisasterList

namespace TaxLaw.Loss
open Lean

structure DisasterClaim where
  company : Bool
  event : Event
  item : Nat
  after165Or165c : Nat
  electionOnOriginalOrAmended : Bool
  filedByExtendedDueDateForDisasterYear : Bool
  earlierElectionValidUnderHistoricalLaw : Bool
  /-- Individual §1212(b)(2)(B) modified amount, or corporate net
      income using §25108 when §§25101 or 25101.15 apply. -/
  capacityThen : Nat
  capacityPrior : Nat
  separateDiminutionLawExpresslyOverrides : Bool
  reviewedAllocationAndIncome : Bool
  deriving Repr, ToJson, FromJson

def electBack (d : DisasterClaim) :=
  d.electionOnOriginalOrAmended &&
    (if d.item < 15 then d.earlierElectionValidUnderHistoricalLaw
     else d.filedByExtendedDueDateForDisasterYear)

structure Account where
  deductionYear : Nat
  separateExcess : Nat
  includedInOrdinaryComputation : Nat
  protectResultingLoss : Bool
  deriving DecidableEq, Repr, ToJson

def award (d : DisasterClaim) (prior : Bool) : Account :=
  let yr := if prior then d.event.eventDate.year-1 else d.event.yearSustained
  if protectedNOL d.item then
    ⟨yr,0,d.after165Or165c,!d.separateDiminutionLawExpresslyOverrides⟩
  else ⟨yr,d.after165Or165c - (if prior then d.capacityPrior else d.capacityThen),0,false⟩

def activated (d : DisasterClaim) :=
  d.event.eventDate.year == d.event.yearSustained &&
    qualifies d.company d.event d.item && d.reviewedAllocationAndIncome

theorem disaster_partition (d : DisasterClaim) (b : Bool) :
    let a := award d b
    (a.separateExcess = 0 ∨ a.includedInOrdinaryComputation = 0) ∧
    a.separateExcess + a.includedInOrdinaryComputation ≤ d.after165Or165c ∧
    (a.separateExcess > 0 → a.protectResultingLoss = false) := by
  simp only [award]; split <;> simp_all

/-- Capacity list is chronological. Apply the historical percentage
    *once* after year five. It applies to the unused amount only. -/
def reduction (base claimYear : Nat) :=
  (base * (if claimYear < 1987 then 50 else rate claimYear) + 50)/100

def legacyAvailable (claimYear excess : Nat) (earlierCapacity : List Nat) : Nat :=
  let count := earlierCapacity.length
  if count < 5 then excess-earlierCapacity.sum
  else if count < 15 then
    reduction (excess-(earlierCapacity.take 5).sum) claimYear - (earlierCapacity.drop 5).sum
  else 0

theorem no_sixteenth (yr left : Nat) (caps : List Nat) (h : caps.length ≥ 15) :
    legacyAvailable yr left caps = 0 := by
  simp [legacyAvailable,show ¬caps.length < 5 by omega,show ¬caps.length < 15 by omega]

theorem after_2003 (yr left : Nat) (caps : List Nat) (modern : yr ≥ 2004)
    (alive : caps.length < 15) :
    legacyAvailable yr left caps = left - caps.sum := by
  have r : rate yr = 100 := by unfold rate; grind
  have t := List.take_append_drop 5 caps
  have amounts := congrArg List.sum t
  simp only [List.sum_append] at amounts
  simp only [legacyAvailable,alive,↓reduceIte,reduction,show ¬yr < 1987 by omega,r]
  split <;> omega

structure ReliefCheck where
  claim : DisasterClaim
  amountsEarlierInOrder : List Nat
  deriving Repr, ToJson, FromJson

structure Relief where
  electionAllowed : Bool
  original : Account
  separateBefore2025Use : Nat
  deriving Repr, DecidableEq, ToJson

def inspectRelief (x : ReliefCheck) : Except String Relief := do
  let d := x.claim
  if !activated d then throw "Not a supported specified California disaster at this place and date"
  let arm := electBack d
  let a := award d arm
  if a.deductionYear ≥ 2025 || x.amountsEarlierInOrder.length != 2024-a.deductionYear then
    throw "Supply capacities for each full calendar year after the deduction through 2024"
  let balance := legacyAvailable a.deductionYear a.separateExcess x.amountsEarlierInOrder
  return ⟨arm,a,balance⟩

def quake2010 (elected : Bool) : ReliefCheck :=
  let event : Event := ⟨⟨2010,4,4⟩,2010,.quake,"Imperial","",true,true,true⟩
  let claim : DisasterClaim := ⟨false,event,45,200000,elected,true,false,25000,25000,false,true⟩
  ⟨claim,List.replicate (if elected then 15 else 14) 10000⟩

theorem election_ages :
    let unused := fun b => (inspectRelief (quake2010 b)).toOption.map Relief.separateBefore2025Use
    unused false = some 35000 ∧ unused true = some 0 := by decide +kernel

def usableAppraisal (day : Nat) (declared federalLoanOrGuarantee recognizedUnderGuidance : Bool) :=
  day ≥ 19970805 && declared && federalLoanOrGuarantee && recognizedUnderGuidance

end TaxLaw.Loss
