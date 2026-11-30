import TaxLaw.Dividends
import TaxLaw.IndividualEstimateLaw

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

/-- Days include days lawfully treated as residence, including relevant
    temporary absences. Federal §152 and §151 facts are assessed for each
    person separately. An absent parent's own home has a separate cost. -/
structure HouseholdPerson where
  sonDaughterOrStep : Bool
  child152f : Bool
  child152cIgnoringRelease : Bool
  married : Bool
  dependentBar152b2or3 : Bool
  deduction151 : Bool
  deduction151ButForCustodyRelease : Bool
  dependentAfterSurvivorExceptions : Bool
  onlyByHouseholdMembership : Bool
  onlyByMultipleSupport : Bool
  sharedPrincipalDays : Nat
  ownParentHomeForYear : Option Kin.Cost
  deriving Repr, ToJson, FromJson

inductive SpouseDeath where
  | none
  | established (year : Nat)
  /-- Supply a year only after verifying that qualifying missing status
      continued through the statutory determination or anniversary. -/
  | combat (determinationYear terminationYear : Option Nat) (vietnam : Bool)
  deriving Repr, ToJson, FromJson

def deathOrMissing : SpouseDeath → Option (Sum Nat Taxable.Missing)
  | .none => none
  | .established y => some (.inl y)
  | .combat a b v => some (.inr ⟨a,b,v⟩)
def effectiveDeath (s : SpouseDeath) :=
  (deathOrMissing s).bind (Sum.elim some Taxable.missingYear)
-- The special combat date applies only to §2(a)(1)(A).
def actualDeathThisYear : SpouseDeath → Bool
  | .established y => y == 2025
  | _ => false
def relevantYear (n : Nat) := 0<n && n≤2025
def deathFactsKnown : SpouseDeath → Bool
  | .none => true
  | .established y => relevantYear y
  | .combat a b v =>
    a.all relevantYear && b.all relevantYear && (effectiveDeath (.combat a b v)).any relevantYear

structure FilingEvidence where
  death : SpouseDeath
  joint6013AvailableInDeathYearDisregardingA3 : Bool
  everRemarriedSinceDeath : Bool
  /-- Current marriage includes an undissolved marriage at a 2025 death. -/
  marriedAtCloseOrDeath : Bool
  divorceOrSeparateMaintenanceDecree : Bool
  filesSeparate : Bool
  spouseAbsentThroughoutLastSixMonths : Bool
  spouseNonresidentAlien : Bool
  filerNonresidentAlien : Bool
  home : Kin.Cost
  persons : List HouseholdPerson
  verifiedCalendarYearAndDependencyFacts : Bool
  deriving Repr, ToJson, FromJson

def atOwnHome (p : HouseholdPerson) := decide (183 ≤ p.sharedPrincipalDays)
def survivesWith (p : HouseholdPerson) :=
  p.sonDaughterOrStep && p.sharedPrincipalDays == 365 && p.dependentAfterSurvivorExceptions
def separationChild (p : HouseholdPerson) :=
  p.child152f && atOwnHome p && (p.deduction151 || p.deduction151ButForCustodyRelease)
def exceptionDependent (p : HouseholdPerson) :=
  p.onlyByHouseholdMembership || p.onlyByMultipleSupport

def eligibleHeads (home : Kin.Cost) (p : HouseholdPerson) : List Taxable.HeadCandidate :=
  let main := Taxable.HeadCandidate.mk home (atOwnHome p) false p.child152cIgnoringRelease
    (p.married && p.dependentBar152b2or3) p.deduction151 (exceptionDependent p)
  let parent := p.ownParentHomeForYear.map (fun c =>
    Taxable.HeadCandidate.mk c false true false false p.deduction151 (exceptionDependent p))
  main :: parent.toList

def matchStatus (x : FilingEvidence) : Definitions.Status :=
  ⟨x.marriedAtCloseOrDeath,x.divorceOrSeparateMaintenanceDecree,x.filesSeparate,
    x.persons.any (fun p => p.child152f && atOwnHome p),x.persons.any separationChild,
    x.home.total,x.home.paid,x.spouseAbsentThroughoutLastSixMonths⟩

def identifiedFiler (x : FilingEvidence) : Taxable.Filer :=
  let widow := (deathOrMissing x.death).map (fun s =>
    Taxable.Widow.mk s x.everRemarriedSinceDeath x.joint6013AvailableInDeathYearDisregardingA3
      x.home (x.persons.any survivesWith))
  ⟨matchStatus x,widow,x.spouseNonresidentAlien,x.filerNonresidentAlien,
    x.persons.flatMap (eligibleHeads x.home)⟩

def statusesFor (x : FilingEvidence) := Taxable.tests (identifiedFiler x)
def goodCost (c : Kin.Cost) := decide (c.paid ≤ c.total)
def filingKnown (x : FilingEvidence) :=
  x.verifiedCalendarYearAndDependencyFacts && goodCost x.home && deathFactsKnown x.death &&
    (!(effectiveDeath x.death).any (· < 2025) || !x.marriedAtCloseOrDeath || x.everRemarriedSinceDeath) &&
    x.persons.all fun p => p.sharedPrincipalDays ≤ 365 && p.ownParentHomeForYear.all goodCost &&
      !(p.deduction151 && p.dependentBar152b2or3) &&
      !(p.deduction151 && p.deduction151ButForCustodyRelease) &&
      (!p.sonDaughterOrStep || p.child152f)

theorem qualified_statuses_exclusive (x : FilingEvidence) (qss : (statusesFor x).surviving) :
    (statusesFor x).householdHead = false := Taxable.exclusive _ qss

def statusProgram (x : FilingEvidence) : Plan Effect :=
  let ok := filingKnown x
  let m := matchStatus x
  let married := Definitions.marriedA m
  let apart := Definitions.apartB m
  let death := actualDeathThisYear x.death
  ⟨"US:7703",[
    missingEstimate (!ok) "Confirm marital status, dependent tests and household costs." ++
      taxLine (ok && married) "Married under subsection (a).",
    taxLine (ok && death) "Measure the marriage at death." ++
      taxUnless ok death "Measure marital status at year end.",
    taxLine (ok && x.divorceOrSeparateMaintenanceDecree) "Treat the individual as unmarried.",
    taxLine (ok && apart) "Apply the exception only where the provision refers to subsection (b).",
    taxLine (ok && married && x.filesSeparate && x.persons.any separationChild)
      "The separate filer has the qualifying child's principal home for over half the year.",
    taxLine (ok && Kin.maintains x.home) "The filer furnished over half the household cost.",
    taxLine (ok && x.spouseAbsentThroughoutLastSixMonths) "Spouse absent from the household for the entire last six months.",
    taxLine (ok && apart) "Consider unmarried under subsection (b)."]⟩

def widowRows (x : FilingEvidence) : List EstimateLine :=
  let ok := filingKnown x
  let s := statusesFor x
  let died := effectiveDeath x.death
  let combat := (deathOrMissing x.death).bind fun c =>
    match c with | .inr m => some m | _ => none
  let determination := combat.bind Taxable.Missing.determination37USC556or5USC5566
  let anniversary := (combat.bind Taxable.Missing.terminationUnder112).map (·+2)
  let denied := x.everRemarriedSinceDeath || !x.joint6013AvailableInDeathYearDisregardingA3
  let within := died.any fun year => year==2023 || year==2024
  [taxLine (ok && s.surviving) "Use §1(a) surviving-spouse treatment." ++
      missingEstimate (!ok) "Confirm all dependency, home and marital facts for 2025.",
   taxLine (ok && within) "The death falls within the two preceding tax years.",
   taxLine (ok && x.persons.any survivesWith) "An eligible son, daughter or stepchild has this home for the year.",
   taxLine (ok && Kin.maintains x.home) "Over half the household cost furnished.",
   taxUnless (ok && within && x.persons.any survivesWith && Kin.maintains x.home) denied "The limitations permit survival status.",
   taxLine (ok && x.everRemarriedSinceDeath) "Any intervening remarriage bars this status.",
   taxLine (ok && within && !x.joint6013AvailableInDeathYearDisregardingA3) "Ineligible for a joint return for the year of death.",
   [clause (ok && combat.isSome) False (.count (died.getD 0))],
   [clause (ok && determination.isSome) False (.count (determination.getD 0))],
   [clause (ok && anniversary.isSome) (combat.any Taxable.Missing.vietnam) (.count (anniversary.getD 0))]]

def headRows (x : FilingEvidence) : List EstimateLine :=
  let ok := filingKnown x
  let s := statusesFor x
  let any := fun test : HouseholdPerson → Bool => ok && x.persons.any test
  let child := fun p : HouseholdPerson => atOwnHome p && p.child152cIgnoringRelease
  let couple := fun p : HouseholdPerson => child p && p.married
  [taxLine (ok && s.householdHead) "Use the head-of-household status.",
   taxLine (any (fun p => atOwnHome p) && Kin.maintains x.home) "Shared principal home for over half the year.",
   taxLine (any (fun p => child p && !(p.married && p.dependentBar152b2or3))) "Child qualifies disregarding §152(e).",
   taxLine (any couple) "Check the married child's dependency bars.",
   taxLine (any (fun p => couple p && p.dependentBar152b2or3)) "That married child cannot support this status.",
   taxLine (any (fun p => atOwnHome p && p.deduction151 && !exceptionDependent p)) "A qualifying dependent shares the taxpayer's home.",
   taxLine (any (fun p => p.ownParentHomeForYear.any Kin.maintains && p.deduction151 && !exceptionDependent p))
     "An eligible parent may live in a separate household maintained by the filer.",
   taxLine (ok && (Kin.maintains x.home || x.persons.any (fun p => p.ownParentHomeForYear.any Kin.maintains)))
     "More than half of the relevant home cost furnished.",
   taxLine (ok && (s.unmarriedForPartI || x.spouseNonresidentAlien)) "Consider unmarried for the household-head test.",
   taxLine (ok && x.divorceOrSeparateMaintenanceDecree) "Divorce or separate maintenance decree.",
   taxLine (ok && x.spouseNonresidentAlien) "Spouse was a nonresident alien for some of the year.",
   taxUnless (ok && actualDeathThisYear x.death && x.marriedAtCloseOrDeath) x.spouseNonresidentAlien
     "Treat as married at the close of this year under §2(b)(2)(C).",
   taxUnless (ok && !s.surviving) x.filerNonresidentAlien "Apply the qualifying-person limitations.",
   taxLine (ok && x.filerNonresidentAlien) "Nonresident alien status during the year precludes household head.",
   taxLine (any exceptionDependent) "Disregard this person for the household-head test.",
   taxLine (any (·.onlyByHouseholdMembership)) "Dependency solely by §152(d)(2)(H) is insufficient.",
   taxLine (any (·.onlyByMultipleSupport)) "Dependency solely by a multiple-support agreement is insufficient.",
   taxLine (ok && Definitions.apartB (matchStatus x)) "Treat as unmarried for Part I.",
   taxLine (ok && s.alienNeeds871or877For1and55) "Apply §§1 and 55 only to the extent provided in §871 or §877.",
   taxLine true "Determine taxable income under §63."]

def youngChild : HouseholdPerson :=
  ⟨true,true,true,false,false,true,false,true,false,false,365,none⟩
def recentlyWidowed (paid : Nat) : FilingEvidence :=
  ⟨.established 2024,true,false,false,false,false,false,false,false,
   ⟨12000,paid⟩,[youngChild],true⟩
def separatedParent (days : Nat) : FilingEvidence :=
  {(recentlyWidowed 7000) with
    death := .none, marriedAtCloseOrDeath := true, filesSeparate := true,
    spouseAbsentThroughoutLastSixMonths := true,
    persons := [{youngChild with sharedPrincipalDays:=days,deduction151:=false,deduction151ButForCustodyRelease:=true}]}

theorem release_and_days :
    (statusesFor (separatedParent 183)).householdHead ∧
    !(statusesFor (separatedParent 182)).householdHead ∧
    !Definitions.apartB (matchStatus (separatedParent 182)) := by decide +kernel
end TaxLaw.IncomeDeductionsLaw
