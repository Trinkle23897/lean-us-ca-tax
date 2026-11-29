import TaxLaw.SourceReading

/-! IRC §§2611–13 and 2651–52. Generations are signed offsets:
    positive means younger. Each event covers one separable
    portion of property. Do not pool different transferors. -/
namespace TaxLaw.GST
open Lean SourceReading

inductive Family where
  | transferorEverMarried
  -- Common grandparent of the transferor or a spouse/former spouse.
  -- A qualifying blood, half-blood or legally adopted relative, or
  -- a person ever married to that relative. Distance to the spouse
  -- or transferor is ordinarily two.
  | familyOrTheirSpouse (distanceToReference distanceToRelative : Nat)
  deriving Repr, ToJson, FromJson

def kin : Family → Int
  | .transferorEverMarried => 0
  | .familyOrTheirSpouse ref relative => (relative:Int)-ref

-- Elapsed calendar months rounded UP, zero for a person born
-- earlier. Time intervals start at the transferor's birth.
def ageLevel (months : Nat) := (months+149)/300

theorem age_boundary (n : Nat) :
    (ageLevel n = 0 ↔ n ≤ 150) ∧ (ageLevel n = 1 ↔ 150 < n ∧ n ≤ 450) ∧
    (2 ≤ ageLevel n ↔ 450 < n) ∧ ageLevel (n+300) = ageLevel n+1 := by
  unfold ageLevel; omega

structure Death where
  descendsFromReferenceParent : Bool
  relevantParentDeadAtFirstTaxableTransfer : Bool
  descendsFromTransferorOrCurrentOrFormerSpouse : Bool
  transferorHasLivingLinealDescendant : Bool
  youngestEligibleLivingAncestor : Option Int
  -- Distance from the individual whose parent died. Zero for that
  -- individual. Its descendants are moved by the same offset.
  descendantSteps : Nat
  deriving Repr, ToJson, FromJson

def shift (d : Death) :=
  d.descendsFromReferenceParent && d.relevantParentDeadAtFirstTaxableTransfer &&
    (d.descendsFromTransferorOrCurrentOrFormerSpouse || !d.transferorHasLivingLinealDescendant)

def moved (d : Death) := 1 + max 0 (d.youngestEligibleLivingAncestor.getD 0) + (d.descendantSteps:Int)

structure Link where
  family : Family
  deathAdjustment : Option Death
  deriving Repr, ToJson, FromJson

def adjusted (l : Link) : Int :=
  ((l.deathAdjustment.filter shift).map moved).getD (kin l.family)

structure Individual where
  links : List Link
  monthsAfterTransferorRoundedUp : Nat
  overrideByRegulation : Option Int
  deriving Repr, ToJson, FromJson

def youngest (xs : List Int) : Int :=
  match xs with | [] => 0 | x::ys => ys.foldl max x

def generation (x : Individual) : Int :=
  if x.links.isEmpty then ageLevel x.monthsAfterTransferorRoundedUp
  else x.overrideByRegulation.getD (youngest (x.links.map adjusted))

theorem collateral_bar (l : Family) (d : Death)
    (living : d.transferorHasLivingLinealDescendant) (side : d.descendsFromTransferorOrCurrentOrFormerSpouse = false) :
    adjusted ⟨l,some d⟩ = kin l := by simp [adjusted,shift,living,side,Option.filter]

inductive Assignment where
  | person (p : Individual)
  | governmentOrSpecified511
  | entity (beneficialIndividuals : List Individual) (directSkipToTrustTest : Bool)

def levels : Assignment → Option (List Int)
  | .person p => some [generation p]
  | .governmentOrSpecified511 => some [0]
  | .entity xs directTest => if directTest then none else some (xs.map generation)

def assignments : Article "US:2651" := ⟨direct (fun _ => true) levels⟩

structure Executor where
  executorOrAdministrator : Bool
  anyAppointedQualifiedActingInUS : Bool
  actualOrConstructivePossession : Bool
  deriving Repr, ToJson, FromJson

def administers (x : Executor) :=
  if x.anyAppointedQualifiedActingInUS then x.executorOrAdministrator else x.actualOrConstructivePossession

def executor : Article "US:2203" :=
  ⟨checked (fun _ => true) (·.anyAppointedQualifiedActingInUS) (·.actualOrConstructivePossession)
     (·.executorOrAdministrator) administers (fun _ _ => rfl)⟩
def estatePayment : Article "US:2002" := ⟨direct administers (fun _ => true)⟩

-- Look only at current interests; highly restrictive support or
-- tax-avoidance interests do not create a non-skip beneficiary.
structure Interest where
  presentRight : Bool
  permissibleCurrentRecipient : Bool
  under2055a : Bool
  cratOrCrutOrPooledFund : Bool
  primarilyPostponesOrAvoidsGST : Bool
  restsOnlyOnDiscretionaryOrUGMASupport : Bool
  deriving Repr, ToJson, FromJson

def holds (i : Interest) :=
  (i.presentRight || (i.permissibleCurrentRecipient && !i.under2055a) ||
    (i.under2055a && i.cratOrCrutOrPooledFund)) && !i.primarilyPostponesOrAvoidsGST &&
    !i.restsOnlyOnDiscretionaryOrUGMASupport

theorem disregarded_interest (x : Interest)
    (avoid : x.primarilyPostponesOrAvoidsGST ∨ x.restsOnlyOnDiscretionaryOrUGMASupport) :
    holds x = false := by unfold holds; grind

inductive Origin where | chapter11 | chapter12
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Source where | decedent | donor | bothSpousesHalf
  deriving DecidableEq

inductive Definition where
  | transferor (origin : Origin) (split2513 specifiedMaritalQTIPDeduction reverseElection : Bool)
  | arrangement (trust estate substantiallySimilar possessor : Bool)
  | executor (x : Executor)
  | beneficiary (i : Interest)

inductive Meaning where
  | transferorAndWhetherIgnoreQTIPForEntireTrust (person : Source) (mayElect disregard : Bool)
  | isTrustAndWhetherPossessorDeemedTrustee (trust deemedTrustee : Bool)
  | qualifies (yes : Bool)

def define : Definition → Meaning
  | .transferor o split deduction reverse =>
    let person := if o = .chapter11 then .decedent else if split then .bothSpousesHalf else .donor
    .transferorAndWhetherIgnoreQTIPForEntireTrust person deduction (deduction && reverse)
  | .arrangement trust estate similar holder =>
    .isTrustAndWhetherPossessorDeemedTrustee (trust || (!estate && similar))
      (!trust && !estate && similar && holder)
  | .executor e => .qualifies (administers e)
  | .beneficiary i => .qualifies (holds i)

def otherDefinitions : Article "US:2652" := ⟨direct (fun _ => true) define⟩

inductive Person where
  | natural (relativeToTransferor : Int)
  | trust (skipStatusOfEachInterest : List Bool) (futureMayReachNonSkip : Bool)
  | other
  deriving Repr, ToJson, FromJson

def skip : Person → Bool
  | .natural n => n ≥ 2
  | .trust [] may => !may
  | .trust (a::as) _ => a && as.all id
  | .other => false

theorem empty_trust (future : Bool) :
    skip (.trust [] future) = true ↔ future = false := by simp [skip]

theorem present_trust (b : Bool) (h : Bool) (xs : List Bool) :
    skip (.trust (h::xs) b) = true ↔ ∀ k ∈ h::xs, k = true := by simp [skip]

def skipPerson : Article "US:2613" := ⟨direct (fun _ => true) (fun p => (skip p,!skip p))⟩

inductive Event where
  | distribution | termination | directTrust | directOther
  deriving Repr, DecidableEq, ToJson, FromJson

def isDirect (e : Event) := e == .directOther || e == .directTrust

structure Occasion where
  enteredChapter11or12 : Bool
  sourceTrust : Bool
  skipRecipientWithoutConduitForTrust : Person
  terminatesInterest : Bool
  immediateNonSkipInterest : Bool
  possibleLaterSkipIncludingTermination : Bool
  linealDeathAndThisPortionDistributedForSkipPersons : Bool
  distributedFromTrust : Bool
  recipientForDistribution : Person
  deriving Repr, ToJson, FromJson

def terminated (x : Occasion) :=
  x.sourceTrust && x.terminatesInterest && !x.enteredChapter11or12 &&
    (x.linealDeathAndThisPortionDistributedForSkipPersons ||
      (!x.immediateNonSkipInterest && x.possibleLaterSkipIncludingTermination))

def distribution (x : Occasion) := x.sourceTrust && x.distributedFromTrust && skip x.recipientForDistribution

def event (x : Occasion) : Option Event :=
  if x.enteredChapter11or12 && skip x.skipRecipientWithoutConduitForTrust then
    some (if x.sourceTrust then .directTrust else .directOther)
  else if terminated x then some .termination
  else if distribution x then some .distribution else none

theorem distribution_last (x : Occasion) :
    event x = some .distribution ↔ distribution x ∧ terminated x = false ∧
      (x.enteredChapter11or12 = false ∨ skip x.skipRecipientWithoutConduitForTrust = false) := by
  unfold event; grind

-- Regulation §26.2612-1(b)(1) qualifies §2612(a)(1).
-- Future-payment possibilities are determined after remoteness tests.
def kinds : Article "US:2612" := ⟨direct (fun _ => true) event⟩

structure Transfer where
  event : Option Event
  hypothetical2503e : Bool
  taxedBefore : Bool
  earlierLevel : Int
  nowLevel : Int
  avoidsAnyGST : Bool

def exception (x : Transfer) :=
  x.hypothetical2503e || (x.taxedBefore && x.earlierLevel ≥ x.nowLevel && !x.avoidsAnyGST)

def determined (x : Transfer) := if exception x then none else x.event

theorem prior_exception (x : Transfer) (eventExists : x.event.isSome)
    (notDirectTuition : x.hypothetical2503e = false) :
    determined x = none ↔ x.taxedBefore ∧ x.earlierLevel ≥ x.nowLevel ∧ x.avoidsAnyGST = false := by
  unfold determined exception; grind

def gst : Article "US:2611" :=
  ⟨checked (fun s => s.event.isSome) exception (·.event) (fun _ => none) determined (fun _ _ => rfl)⟩
def imposed : Article "US:2601" := ⟨direct (fun s => (determined s).isSome) (fun _ => true)⟩

def grandchild (orphan : Bool) : Individual :=
  ⟨[⟨.familyOrTheirSpouse 2 4,some ⟨true,orphan,true,true,none,0⟩⟩],600,none⟩

theorem predeceased_parent :
    skip (.natural (generation (grandchild false))) = true ∧
      skip (.natural (generation (grandchild true))) = false := by decide +kernel

end TaxLaw.GST
