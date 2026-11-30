import TaxLaw.ParagraphJudgments
import TaxLaw.JointReturns
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (NRAElection)

structure RecordFailure where
  noNecessaryRecords : Bool
  refusedNecessaryAccess : Bool
  failedToSupplyNecessaryInformation : Bool
  secretaryTerminatedFor : Option Nat
  deriving Repr, ToJson, FromJson

def recordGrounds (e : RecordFailure) :=
  e.noNecessaryRecords || e.refusedNecessaryAccess || e.failedToSupplyNecessaryInformation

structure MixedElection where
  yearElected : Nat
  bothElectedProperly : Bool
  nraAndCitizenOrResidentSpouseAtThatClose : Bool
  eitherPriorGEnded : Bool
  citizenOrResidentDuringMeasuredYear : Bool
  firstYearStillOpenOnRevocation : Option Nat
  deathYear : Option Nat
  entitledUSSurvivorLastSection2Year : Option Nat
  yearOfSeparationDecree : Option Nat
  records : RecordFailure
  deriving Repr, ToJson, FromJson

def deathEndsElection (q : MixedElection) :=
  q.deathYear.map (fun y => max y (q.entitledUSSurvivorLastSection2Year.getD y) + 1)

def secretaryEndsElection (r : RecordFailure) :=
  if recordGrounds r then r.secretaryTerminatedFor else none

-- Keys are the first taxable year to which the election no longer applies.
def terminations (q : MixedElection) :=
  [q.firstYearStillOpenOnRevocation,deathEndsElection q,q.yearOfSeparationDecree,
    secretaryEndsElection q.records].filterMap id

def madeG (y : Nat) (q : MixedElection) :=
  0 < q.yearElected && q.yearElected ≤ y && q.bothElectedProperly &&
    q.nraAndCitizenOrResidentSpouseAtThatClose && !q.eitherPriorGEnded
def hasEnded (y : Nat) (q : MixedElection) := (terminations q).any (fun d => d≤y)
def anyResidentDuring (y : Nat) (q : MixedElection) :=
  y==q.yearElected || q.citizenOrResidentDuringMeasuredYear

def effectiveG (y : Nat) (q : MixedElection) :=
  madeG y q && !hasEnded y q && anyResidentDuring y q

theorem mixed_year_iff (y : Nat) (q : MixedElection) :
    effectiveG y q ↔ madeG y q ∧ (∀ d ∈ terminations q, y<d) ∧
     (y=q.yearElected ∨ q.citizenOrResidentDuringMeasuredYear) := by
  simp [effectiveG,anyResidentDuring,hasEnded,and_assoc,List.any_eq_false]

theorem ending_lasts (y z : Nat) (q : MixedElection)
   (terminated : hasEnded y q) (later : y≤z) : effectiveG z q=false := by
  simp only [hasEnded,List.any_eq_true,decide_eq_true_eq] at terminated
  obtain ⟨d,inside,passed⟩ := terminated
  have hit : hasEnded z q := List.any_eq_true.mpr ⟨d,inside,by simp; omega⟩
  simp [effectiveG,hit]

structure ResidentTransition where
  nraAtStartResidentAtClose : Bool
  marriedToCitizenOrResidentAtClose : Bool
  bothElectedInTimeAndMannerPrescribed : Bool
  eitherSpousePreviouslyUsedH : Bool
  deriving Repr, ToJson, FromJson

def effectiveH (t : ResidentTransition) :=
  Returns.fullResident (.h t.nraAtStartResidentAtClose t.marriedToCitizenOrResidentAtClose
    t.bothElectedInTimeAndMannerPrescribed t.eitherSpousePreviouslyUsedH)

inductive JointEffect where
 | rule (direction : String)
 | designatedDate (purpose : String) (dateStamp : Nat)
 | electionEndYear (year : Nat)
 | recalculatedTotalIncome (aggregateIncome : Int) (jointAndSeveral : Bool)
 | carriedPaymentCents (amount : Int)
 | amountShownForAccuracyPenaltyCents (amount : Nat)
 | exemptionPlusAdditionalAgeAmountDollars (amount : Nat)
 | replacesAdditionCentsFraction (numerator denominator : Nat)
 deriving Repr, ToJson, DecidableEq

abbrev JointRows := List (List (Norm JointEffect))

def direction (c e : Prop) [Decidable c] [Decidable e] (text : String) : Norm JointEffect :=
  clause c e (.rule text)

def noMixed : MixedElection :=
  ⟨0,false,false,false,false,none,none,none,none,⟨false,false,false,none⟩⟩
def noTransition : ResidentTransition := ⟨false,false,false,false⟩

-- §6013(g) and (h). Suspension is assessed for one year. A termination
-- is effective until the end of the timeline, including remarriage.
def electionRows (year : Nat) (q : MixedElection) (t : ResidentTransition) : JointRows :=
  let made := madeG year q
  let ended := hasEnded year q
  let suspension := !anyResidentDuring year q
  let active := effectiveG year q
  let r := q.records
  let h := effectiveH t
  let stop := fun d : Option Nat => clause (made ∧ d.isSome) False
      (JointEffect.electionEndYear (d.getD 0))
  [[direction made (ended ∨ suspension) "Treat the electing nonresident as a U.S. resident."],
   [direction active False "Apply chapter 1 residency for the whole taxable year."],
   [direction active False "Apply chapter 24 residency to wages paid in the year."],
   [direction made False "Both spouses made the mixed-status election at a qualifying year-end."],
   [direction made (ended ∨ suspension) "Election applies to its original and subsequent years.",
    direction (made ∧ suspension) ended "Suspend this year. Reassess residency in subsequent years."],
   [stop ((terminations q).min?)],
   [stop q.firstYearStillOpenOnRevocation],
   [stop (deathEndsElection q)],
   [stop q.yearOfSeparationDecree],
   [stop (secretaryEndsElection r)],
   [direction (made ∧ recordGrounds r) False "Secretary may terminate the election for any taxable year."],
   [direction (made ∧ r.noNecessaryRecords) False "Recordkeeping failure is a ground."],
   [direction (made ∧ r.refusedNecessaryAccess) False "Denial of access is a ground."],
   [direction (made ∧ r.failedToSupplyNecessaryInformation) False "Missing information is a ground."],
   [direction made False "Tests cover records, access and information reasonably needed for either chapter 1 liability."],
   [direction ((made ∧ ended) ∨ q.eitherPriorGEnded) False "No later subsection (g) election for either spouse."],
   [direction h False "The subsection (h) one-year transition applies."],
   [direction t.nraAtStartResidentAtClose False "Taxpayer changed from nonresident to resident during the year."],
   [direction t.marriedToCitizenOrResidentAtClose False "Spouse is a citizen or resident at closing."],
   [direction t.bothElectedInTimeAndMannerPrescribed False "Both properly elected transition-year treatment."],
   [direction h False "Treat as resident throughout the year for chapter 1 and for wages paid under chapter 24."],
   [direction (h ∨ t.eitherSpousePreviouslyUsedH) False "Neither individual can use subsection (h) in a later year."]]

def mixedExample (residentNow : Bool) : MixedElection :=
  {noMixed with
    yearElected:=2022
    bothElectedProperly:=true
    nraAndCitizenOrResidentSpouseAtThatClose:=true
    citizenOrResidentDuringMeasuredYear:=residentNow}

theorem can_resume_after_suspension :
   effectiveG 2024 (mixedExample false)=false ∧ effectiveG 2025 (mixedExample true)=true ∧
   effectiveG 2025 {(mixedExample true) with yearOfSeparationDecree:=some 2024}=false ∧
   effectiveG 2025 {(mixedExample true) with
       deathYear:=some 2023
       entitledUSSurvivorLastSection2Year:=some 2025}=true := by decide +kernel
end TaxLaw.CodeConstructionLaw
