import TaxLaw.StateYouth
namespace TaxLaw.FilingCredit
open Lean
open TaxCode.Individual California PersonalCredit

/-- The printed 3514 calculation, whole-dollar earnings, lines
    25–28 and 36–39. At two units, truncate the doubled reduction
    instead of doubling an already-truncated one-unit reduction. -/
def graduated (earned : Int) (units : Nat) : Int :=
  let base := (Definitions.indexCA 1154 300 : Int) * 100 * units
  let threshold := (Definitions.indexCA 26626 300 : Int)
  let excess := max 0 (earned-threshold)
  let cents := base-(excess*(2171*units))/100
  if earned > 32900 ∨ cents ≤ 0 then 0 else max 1 ((cents+50)/100)

theorem graduated_amount (e : Int) (units : Nat) :
    graduated e units = youthCredit e units := rfl

theorem one_award (h : Household) (a : Int) (c : EarnedClaim) :
    let r := (refundables h a c 10000).young
    0 ≤ r ∧ r ≤ 1189 := by
  have bounded : 0 ≤ youthCredit c.earned 1 ∧ youthCredit c.earned 1 ≤ 1189 := by
    simp [youthCredit,nearest,pos]
    grind
  dsimp only [refundables,portion,nearest]
  split
  · decide
  · dsimp only []
    split <;> omega

theorem terminal_before_proration :
    graduated 32900 1 = 1 ∧ graduated 32900 2 = 1 ∧
    graduated 32901 1 = 0 ∧ graduated 32901 2 = 0 := by decide

def qualified18 (d : Date) : Bool := d.stamp ≤ 20080101

theorem state_minimum_birth : qualified18 ⟨2008,1,1⟩ = true ∧ qualified18 ⟨2008,1,2⟩ = false := by decide

-- This query also covers special 3514 births after 12/31/2007.
-- Adjust the test age for Step 4 ONLY. Do not change the foster
-- age unless the applicant satisfies Part VI on its own terms.
structure CAReview where
  headBorn : Date
  jointSpouseBorn : Option Date
  headID : Number
  jointSpouseID : Option Number
  headFoster : Option PlacementProof
  jointFoster : Option PlacementProof
  income : EarnedClaim
  agi : Int
  shareBp : Nat
  history : Denied
  otherQualificationsAndFormLinesSettled : Bool
  deriving ToJson, FromJson, Repr

def verifiedFoster (d : Date) (p : Option PlacementProof) :=
  p.any fun x => fosterUnit (historyOK (placement x)) (Kin.age d) == 1

def formAge (d : Date) : Person := {age := if qualified18 d then max 18 (Kin.age d) else Kin.age d}

def outsideCA (x : CAReview) : Bool :=
  let joint := x.jointSpouseBorn.isSome
  let dates := [x.headBorn] ++ x.jointSpouseBorn.toList
  !x.otherQualificationsAndFormLinesSettled || !validHistory x.history ||
      x.income.eligibleHeadFosterHistory || x.income.eligibleSpouseFosterHistory ||
      dates.any (fun d => !d.valid || d.year > 2025) ||
      x.shareBp > 10000 || x.income.daysInCalifornia > 365 ||
      (x.income.childUnderSix && x.income.qualifyingChildren == 0) ||
      x.jointSpouseID.isSome != joint || (x.jointFoster.isSome && !joint) ||
      x.headFoster.any (fun p => p.ageWhileInPlacement > Kin.age x.headBorn) ||
      x.jointFoster.any (fun p => x.jointSpouseBorn.any (fun d => p.ageWhileInPlacement > Kin.age d)) ||
      x.headID == .timelyITINRequestGrantedAfterDeadline ||
      x.jointSpouseID == some .timelyITINRequestGrantedAfterDeadline

def barredCA (x : CAReview) := disallowed 2025 x.history || !caFiler x.headID x.jointSpouseID
def householdCA (x : CAReview) : Household :=
  {filing := if x.jointSpouseBorn.isSome then .mfj else .single,
   head := formAge x.headBorn,spouse := x.jointSpouseBorn.map formAge}
def stateIncome (x : CAReview) :=
  {x.income with
    eligibleHeadFosterHistory := verifiedFoster x.headBorn x.headFoster,
    eligibleSpouseFosterHistory := x.jointSpouseBorn.any (fun d => verifiedFoster d x.jointFoster)}

def reviewedCA (x : CAReview) : Except String Refundables :=
  if outsideCA x then
    .error "Review both ages, identification and placements, 3514 investment and earnings amounts, eligibility and proration"
  else if barredCA x then .ok {}
  else match applyBudget enacted2025 (refundables (householdCA x) x.agi (stateIncome x) x.shareBp) with
    | none => .error "Review annual Budget Act"
    | some result => .ok result

def fosterCouple (agreement : Bool) (earn : Int) : CAReview :=
  ⟨⟨2000,7,20⟩,some ⟨2004,1,15⟩,.timely .itin,some workId,
   some ⟨.countyWelfareOrProbation true,.approvedRelative11450,13,false,true⟩,
   some ⟨.tribeOrganizationOrConsortium true agreement,.afdcFCIncludingTribal11402,14,true,false⟩,
   {earned := earn,investments := 0,daysInCalifornia := 365,qualifyingChildren := 2,childUnderSix := true},
   earn,10000,clear,true⟩

set_option maxRecDepth 100000 in
theorem two_fosters_one_young :
    (reviewedCA (fosterCouple true 14000)).toOption.map (fun r => (r.young,r.foster)) = some (1189,2378) ∧
    (reviewedCA (fosterCouple false 14000)).toOption.map (fun r => (r.young,r.foster)) = some (1189,1189) ∧
    (reviewedCA (fosterCouple true 0)).toOption.map (fun r => (r.young,r.foster)) = some (1189,0) := by decide +kernel
end TaxLaw.FilingCredit
