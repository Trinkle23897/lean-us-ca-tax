import TaxLaw.BusinessCarrySequence

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CarryDecision where
  | dollars (amount : Nat)
  | fractionalDollars (numerator denominator : Nat)
  | count (n : Nat)
  | instruction (text : String)
  | review (question : String)
  | history (applied : List Allocation) (unabsorbed : Nat) (laterTargets : List Nat)
  deriving Repr, ToJson, DecidableEq

def carryRows (x : CarryHistory) : List (List (Norm CarryDecision)) :=
  let v := x.vintage
  let ok := verifiedHistory x
  let ordinary := ok && (v.pool == .ordinary || v.pool == .secondBio40)
  let oil := ok && v.pool == .marginal45I
  let listed := ok && v.pool == .applicable6417
  let used := accountedYears x
  let before := x.assessed.filter (·.year < v.year)
  let after := x.assessed.filter (·.year > v.year)
  let count := fun (b : Bool) n => [clause b False (CarryDecision.count n)]
  let text := fun (b : Bool) t => [clause b False (CarryDecision.instruction t)]
  let amount := fun (b : Bool) n => [clause b False (CarryDecision.dollars n)]
  [[clause ok False (.dollars (unusedCurrent v)),
    clause (¬ok) False (.review "Require uninterrupted chronological capacity records and an independently identified §38 component.")],
   count ordinary (v.year-earliest v),
   [clause ok False (.count (lastCarryYear v-v.year)),
    clause (ok ∧ v.pool = .secondBio40) False (.instruction "Section 40(b)(6)(J) and (e)(2) shorten the ordinary twenty-year limit.")],
   [clause ok False (.history used (unabsorbed x) (remainingYears x))],
   count ok ((availableYears v).headD (v.year+1)),
   amount ok (unabsorbed x),
   text oil "Special marginal well credit overrides the first-allowance restriction.",
   text oil "Compute separately.",
   count oil 5,
   text oil "Earliest eligible year first.",
   count oil 25,
   count oil 24,
   text listed "Applicable §6417(b) credit overrides the first-allowance restriction.",
   text listed "Compute separately.",
   count listed 3,
   text listed "Earliest eligible year first.",
   count listed 23,
   count listed 22,
   amount ok (before.map (targetRoom v.year)).sum,
   amount ok (before.map (fun t => t.olderForwards+t.targetCurrent)).sum,
   amount ok (before.map Target.olderCarrybacks).sum,
   amount ok (after.map (targetRoom v.year)).sum,
   [clause ok (¬ordinary) (.count v.firstAllowanceYear)]]

structure FinalCredit where
  history : CarryHistory
  /-- The qualifying subsection specified in §196(c) must have produced
      this lot. Split differently treated §46 portions into separate lots. -/
  sectionNumber : String
  specifiedSubsection : Bool
  reducedBasis50c : Bool
  rehabilitation : Bool
  reducedResearchElection : Bool
  endedOrDiedIn : Option Nat
  properPortionIfEnded : Option Nat
  deriving Repr, ToJson, FromJson

def finalAccount (f : FinalCredit) : Improvement.Expired :=
  let v := f.history.vintage
  let remaining := unabsorbed f.history
  let early := f.endedOrDiedIn.any (· ≤ lastCarryYear v)
  ⟨f.sectionNumber,f.reducedBasis50c,f.rehabilitation,f.reducedResearchElection,
   v.year,lastCarryYear v,f.endedOrDiedIn,
   if early then f.properPortionIfEnded.getD 0 else remaining⟩

def knownFinal (f : FinalCredit) :=
  let h := f.history
  let d := finalAccount f
  let stopped := f.endedOrDiedIn.getD d.lastPossibleYear
  let early := f.endedOrDiedIn.any (· ≤ d.lastPossibleYear)
  verifiedHistory h && h.vintage.year ≤ stopped &&
    ((f.sectionNumber == "40") == (h.vintage.pool == .secondBio40)) &&
    (!early || f.properPortionIfEnded.any (· ≤ unabsorbed h)) &&
    h.assessed.all (·.year ≤ stopped) && (remainingYears h).all (· > stopped)

def qualifyingFinal (f : FinalCredit) :=
  f.specifiedSubsection && Improvement.within (finalAccount f)
def dueIn2025 (f : FinalCredit) :=
  knownFinal f && qualifyingFinal f && Improvement.deductibleYear (finalAccount f) == 2025
def finalHalves (f : FinalCredit) :=
  if dueIn2025 f then
    (if f.sectionNumber == "46" && !f.rehabilitation then 1 else 2) *
      (finalAccount f).finallyUnavailablePortion
  else 0

theorem expired_before_deduction (f : FinalCredit) (now : dueIn2025 f)
    (continuing : f.endedOrDiedIn = none) :
    f.history.vintage.year + 21 = 2025 := by
  simp [dueIn2025,Improvement.deductibleYear,finalAccount,continuing] at now
  unfold lastCarryYear at now
  split at now <;> omega

def finalRows (f : FinalCredit) : List (List (Norm CarryDecision)) :=
  let d := finalAccount f
  let ok := dueIn2025 f
  let endEarly := f.endedOrDiedIn.any (· ≤ d.lastPossibleYear)
  let eligible := qualifyingFinal f
  let line := fun (n : String) =>
    [clause (f.sectionNumber = n) (¬eligible) (CarryDecision.instruction ("Qualified §" ++ n ++ " portion."))]
  let sum := CarryDecision.fractionalDollars (finalHalves f) 2
  [[clause ok endEarly sum,
    clause (eligible ∧ Improvement.deductibleYear d = 2025 ∧ ¬knownFinal f)
      False (.review "Complete the use history and establish any proper portion at death or cessation.")],
   [clause (ok ∧ endEarly) False sum],
   [clause eligible False (.count (Improvement.deductibleYear d))],
   line "46", line "51", line "40", line "41", line "43", line "1396", line "45A",
   line "45B", line "45D", line "45E", line "40A", line "45H", line "45L", line "45R",
   [clause (ok ∧ f.sectionNumber = "46") f.rehabilitation sum]]

def endedInvestment (rehab : Bool) : FinalCredit :=
  let h := CarryHistory.mk ⟨.ordinary,2004,2024,3000,0,1800⟩
    [⟨2023,0,0,0,0⟩,⟨2025,500,200,500,0⟩] true
  ⟨h,"46",true,true,rehab,false,some 2025,some 900⟩

theorem proper_portion_after_carry :
    finalHalves (endedInvestment true) = 1800 ∧ finalHalves (endedInvestment false) = 900 ∧
    finalHalves {(endedInvestment false) with properPortionIfEnded := some 901} = 0 ∧
    finalHalves {(endedInvestment true) with reducedBasis50c := false} = 0 := by decide +kernel

inductive UnusedBusiness where
  | businessVintage (facts : CarryHistory)
  | terminalDeduction (facts : FinalCredit)
  deriving Repr, ToJson, FromJson
def carryPlan : UnusedBusiness → Plan CarryDecision
  | .businessVintage x => ⟨"US:39",carryRows x⟩
  | .terminalDeduction f => ⟨"US:196",finalRows f⟩
abbrev creditVintageRule := readPlan carryPlan
theorem creditVintage_cases (k : String) (x : UnusedBusiness) (v : Judgments CarryDecision) :
    resolve (creditVintageRule k) x = some v ↔ permits (creditVintageRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
