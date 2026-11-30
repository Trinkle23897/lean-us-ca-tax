import TaxLaw.GSTFlow
import TaxLaw.MarketEntries

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LevelRule where
  | individual | indirectIndividuals | government | charity511a | trust511b
  deriving Repr, DecidableEq, ToJson, FromJson

structure FamilyRelationship where
  link : GST.Link
  spousesGrandparent : Bool := false
  byAdoption : Bool := false
  byHalfBlood : Bool := false
  marriedRelative : Bool := false
  deriving Repr, ToJson, FromJson

def roundedBirthGap (a b : Date) :=
  let months := b.year*12+b.month-(a.year*12+a.month)
  months + if (ISO.afterMonths a months).stamp<b.stamp then 1 else 0

structure BeneficiaryLevel where
  category : LevelRule
  fromBirth : Date
  recipientBirth : Date
  relatives : List FamilyRelationship := []
  authorizedLevel : Option Int := none
  personsBehindEntity : List GST.Individual := []
  directSkipToTrustTest : Bool := false
  deriving Repr, ToJson, FromJson

def kinInput (x : BeneficiaryLevel) : GST.Individual :=
  ⟨x.relatives.map (·.link),roundedBirthGap x.fromBirth x.recipientBirth,x.authorizedLevel⟩

def generationPlacement (x : BeneficiaryLevel) : Option (List Int) := do
  match x.category with
  | .government | .charity511a | .trust511b => GST.levels .governmentOrSpecified511
  | .indirectIndividuals => GST.levels (.entity x.personsBehindEntity x.directSkipToTrustTest)
  | .individual =>
    guard (!x.relatives.isEmpty || (x.fromBirth.valid && x.recipientBirth.valid && x.authorizedLevel.isNone))
    GST.levels (.person (kinInput x))

def marriedTransferor (v : FamilyRelationship) :=
  match v.link.family with | .transferorEverMarried => true | _ => false

def memberLevels (x : BeneficiaryLevel) : TradeRows :=
  let levels := generationPlacement x
  let person := x.category == .individual && levels.isSome
  let family := x.relatives
  let n := GST.generation (kinInput x)
  let months := roundedBirthGap x.fromBirth x.recipientBirth
  let age := person && family.isEmpty
  let seen := fun f => person && family.any f
  let deaths := family.filterMap (fun v => v.link.deathAdjustment)
  let moved := person && deaths.any GST.shift
  let special := x.category != .individual && x.category != .indirectIndividuals
  [[valueIf person n],[valueIf (seen (fun p => !p.spousesGrandparent && !marriedTransferor p)) n],
   [valueIf (seen (·.spousesGrandparent)) n],[countIf person family.length],
   [valueIf (seen (·.byAdoption)) n],[valueIf (seen (·.byHalfBlood)) n],
   [valueIf (seen marriedTransferor) 0],[valueIf (seen (·.marriedRelative)) n],
   [countIf age months],[valueIf (age && months≤150) n],
   [valueIf (age && months>150 && months≤450) n],[valueIf (age && months>450) n],
   [traceIf moved "Deceased-parent adjustment"],
   [traceIf (deaths.any (·.descendsFromReferenceParent)) "Qualifying ancestral line"],
   [traceIf (deaths.any (·.relevantParentDeadAtFirstTaxableTransfer)) "Parent deceased at first taxable transfer"],
   [valueIf moved n],[traceIf (deaths.any (fun v =>
      !v.descendsFromTransferorOrCurrentOrFormerSpouse && v.transferorHasLivingLinealDescendant))
      "No collateral adjustment with living lineal descendant"],
   [valueIf (person && family.length>1) n],
   traceIf (x.category == .indirectIndividuals && x.directSkipToTrustTest) "Use trust test in §2613" ::
      (levels.getD []).map (valueIf (x.category == .indirectIndividuals)),
   [traceIf special "Transferor generation"],[valueIf (x.category == .charity511a) 0],
   [valueIf (x.category == .trust511b) 0],[valueIf (x.category == .government) 0],[valueIf special 0]]

inductive RemainderForm where
  | other | annuity | unitrust | pooled
  deriving Repr, DecidableEq, ToJson, FromJson

structure TrustOrigin where
  subjectEstateTax : Bool
  split2513 : Bool
  qualifiedMaritalDeduction : Bool
  electedReverseQTIP : Bool
  legalTrust : Bool
  estate : Bool
  equivalentArrangement : Bool
  actualOrConstructiveHolder : Bool
  benefit : GST.Interest
  charitableForm : RemainderForm
  supportOnlyUGMA : Bool
  executor : GST.Executor
  deriving Repr, ToJson, FromJson

def trustBenefit (x : TrustOrigin) :=
  {x.benefit with
    cratOrCrutOrPooledFund := x.charitableForm != RemainderForm.other,
    restsOnlyOnDiscretionaryOrUGMASupport := x.supportOnlyUGMA || x.benefit.restsOnlyOnDiscretionaryOrUGMASupport}

def transferParties (x : TrustOrigin) : TradeRows :=
  let deceased := x.subjectEstateTax
  let split := !deceased && x.split2513
  let q := x.qualifiedMaritalDeduction
  let similar := !x.legalTrust && !x.estate && x.equivalentArrangement
  let i := trustBenefit x
  let holder := GST.holds i
  let charity := holder && i.under2055a && i.cratOrCrutOrPooledFund
  let name := if deceased then "Decedent" else if split then "Donor and spouse" else "Donor"
  [[traceIf true name],[traceIf true "Subject to prior GST shift under §2653"],
   [traceIf deceased name],[traceIf (!deceased) name],[traceIf true "Attributed property treated as transferred"],
   [ratioIf split 1 2],[traceIf q "Qualifying marital trust deduction"],
   [traceIf (q && deceased) "§2056(b)(7)"],[traceIf (q && !deceased) "§2523(f)"],
   [traceIf (q && x.electedReverseQTIP) "Disregard marital election for entire trust for GST"],
   [traceIf (x.legalTrust || similar) "Trust"],[traceIf (similar && x.actualOrConstructiveHolder) "Deemed trustee"],
   [traceIf similar "Substantially equivalent arrangement"],
   [traceIf holder "Interest in property"],[traceIf (holder && i.presentRight) "Present right"],
   [traceIf (holder && !i.under2055a && i.permissibleCurrentRecipient) "Permissible current recipient"],
   [traceIf charity "Charitable holder"],[traceIf (charity && x.charitableForm == .annuity) "CRAT"],
   [traceIf (charity && x.charitableForm == .unitrust) "CRUT"],
   [traceIf (charity && x.charitableForm == .pooled) "Pooled income"],
   [traceIf i.primarilyPostponesOrAvoidsGST "Disregard avoidance interest"],
   [traceIf i.restsOnlyOnDiscretionaryOrUGMASupport "Support relief alone creates no interest"],
   [traceIf (i.restsOnlyOnDiscretionaryOrUGMASupport && !x.supportOnlyUGMA) "Discretionary support"],
   [traceIf x.supportOnlyUGMA "State gifts to minors law"],
   [traceIf (GST.administers x.executor) "Executor under §2203"]]

inductive RecipientClass where
  | individual (assignment : BeneficiaryLevel)
  | trust (interests : List (GST.Interest × GST.Person)) (nonSkipMayEverReceive : Bool)
  | other
  deriving Repr, ToJson, FromJson

def identifyRecipient : RecipientClass → Option GST.Person
  | .individual x => do
    guard (x.category == .individual)
    let [n] ← generationPlacement x | none
    return .natural n
  | .trust benefits later =>
    some (.trust ((benefits.filter (fun i => GST.holds i.1)).map (fun i => GST.skip i.2)) later)
  | .other => some .other

def skipPersonRows (r : RecipientClass) : TradeRows :=
  let v := identifyRecipient r
  let skip := v.any GST.skip
  let (person,trust,held) := match v with
    | some (.natural n) => (some n,false,false)
    | some (.trust xs _) => (none,true,!xs.isEmpty)
    | _ => (none,false,false)
  [[traceIf skip "Skip person",checkIf v.isNone "Verify generation assignment"],
   [valueIf (skip && person.isSome) (person.getD 0)],[traceIf (trust && skip) "Skip trust"],
   [traceIf (skip && held) "Every current interest held by skip persons"],
   [traceIf (trust && !held && skip) "No interests or later non-skip distributions"],
   [traceIf (trust && !held) "No current holder"],
   [traceIf (trust && !held && skip) "No future non-skip distributions including termination"],
   [traceIf (v.isSome && !skip) "Non-skip person"]]

def unrelatedBirthday (day : Nat) : BeneficiaryLevel :=
  {category := .individual,fromBirth := ⟨1970,1,1⟩,recipientBirth := ⟨2007,7,day⟩}

def reverseMaritalTrust : TrustOrigin :=
  ⟨true,false,true,true,true,false,false,false,⟨true,true,false,false,false,false⟩,
    .other,false,⟨true,true,false⟩⟩

def trustWithMinor : RecipientClass :=
  .trust [(reverseMaritalTrust.benefit,.natural 2),(⟨false,false,false,false,false,true⟩,.natural 1)] true

theorem age_limit_includes_anniversary :
    generationPlacement (unrelatedBirthday 1) = some [1] ∧
    generationPlacement (unrelatedBirthday 2) = some [2] := by decide +kernel

theorem trust_needs_current_interest :
    (identifyRecipient trustWithMinor).map GST.skip = some true ∧
    (identifyRecipient (.trust [] true)).map GST.skip = some false :=
  by decide +kernel

inductive GenerationalQuestions where
  | placement (facts : BeneficiaryLevel)
  | party (facts : TrustOrigin)
  | skipPerson (facts : RecipientClass)
  deriving Repr, ToJson, FromJson

def beneficiaryInterestsPlan : GenerationalQuestions → Plan TradeEffect
  | .placement x => ⟨"US:2651",memberLevels x⟩
  | .party x => ⟨"US:2652",transferParties x⟩
  | .skipPerson x => ⟨"US:2613",skipPersonRows x⟩

abbrev beneficiaryInterestsRule := readPlan beneficiaryInterestsPlan
theorem beneficiaryInterests_cases (k : String) (x : GenerationalQuestions) (v : Judgments TradeEffect) :
    resolve (beneficiaryInterestsRule k) x = some v ↔ permits (beneficiaryInterestsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
