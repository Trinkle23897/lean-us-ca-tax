import TaxLaw.CompanyBusinessTests
import TaxLaw.WoodCut

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
inductive ResourceOwnership where
  | operatingOilGasGeo | operatingOther | nonOperating
  deriving Repr, DecidableEq, ToJson, FromJson
inductive Pooling where
  | none | compulsory | voluntary
  deriving Repr, DecidableEq, ToJson, FromJson
structure MineralPair where
  ownership : ResourceOwnership
  sameTract : Bool := false
  adjacent : Bool := false
  sameMineralKind : Bool := true
  pooling : Pooling := .none
  sameDepositOrLogicalJointProduction : Bool := false
  allContiguousOrClose : Bool := false
  noOtherCombinationOnTract : Bool := true
  bindingSeparation : Bool := false
  discoveredAfterElection : Bool := false
  existingCombinationIncludesFirst : Bool := false
  electionToCombine : Option Bool := none
  electionFiled : Option Date := none
  correctExtendedReturnDue : Option Date := none
  unit : Bool := false
  allInterestsOfAffectedMines : Bool := false
  bindingMineAggregation : Bool := false
  additionalInterestInSameAggregatedMine : Bool := false
  splitDepositBetweenMines : Bool := false
  expendituresOnBothMines : Bool := false
  secretaryChangesOrApprovesPriorAggregation : Bool := false
  nonAvoidanceAndPermission : Bool := false
  -- A pair of interests or parcels resulting from a §614(c)(2)
  -- allocation. Facts certify unit-wide conditions and elections.
  singleKindOfOwnershipEachInterestAndAllOtherTermsVerified : Bool
  deriving Repr, ToJson, FromJson
def combinesByPooling (x : MineralPair) :=
  x.ownership == .operatingOilGasGeo &&
    (x.pooling == .compulsory || (x.pooling == .voluntary && x.sameDepositOrLogicalJointProduction && x.allContiguousOrClose))
def timelyMineralElection (x : MineralPair) :=
  x.electionFiled.any (fun d => d.valid && x.correctExtendedReturnDue.any (fun due => due.valid && d.stamp ≤ due.stamp))
def linkedMinerals (x : MineralPair) : Option Bool := do
  guard x.singleKindOfOwnershipEachInterestAndAllOtherTermsVerified
  if combinesByPooling x then return true
  guard (x.electionToCombine.isNone || timelyMineralElection x)
  match x.ownership with
  | .operatingOilGasGeo =>
    guard (x.noOtherCombinationOnTract && !x.splitDepositBetweenMines)
    let useDefault := if x.discoveredAfterElection then x.existingCombinationIncludesFirst else !x.bindingSeparation
    let joining := x.electionToCombine.getD useDefault
    return Extraction.combine (.oilGasGeo x.sameTract (!joining || (x.bindingSeparation && !x.discoveredAfterElection)) true)
  | .operatingOther =>
    if x.splitDepositBetweenMines then
      guard (x.sameTract && x.expendituresOnBothMines && timelyMineralElection x &&
        (!x.bindingMineAggregation || x.secretaryChangesOrApprovesPriorAggregation))
    let prior := x.bindingMineAggregation && !x.secretaryChangesOrApprovesPriorAggregation
    let chosen := prior || x.additionalInterestInSameAggregatedMine || x.electionToCombine == some true
    guard (!chosen || (x.unit && x.allInterestsOfAffectedMines))
    return Extraction.combine (.other x.unit x.allInterestsOfAffectedMines chosen)
  | .nonOperating =>
    return Extraction.combine (.passive (x.sameTract || x.adjacent) x.sameMineralKind x.nonAvoidanceAndPermission)
def groupingRows (x : MineralPair) : List Finding :=
  let q := linkedMinerals x
  let ok := q.isSome
  let together := q.getD false
  let pool := combinesByPooling x
  let gas := x.ownership == .operatingOilGasGeo
  let dry := x.ownership == .operatingOther
  let voluntary := gas && x.pooling == .voluntary
  let elect := timelyMineralElection x
  let count := fun b => countIf (ok && b) (if together then 1 else 2)
  let note := fun b => instructionIf (ok && b)
  [count true ++ reviewIf (!ok) "Verify tract, deposit and each interest, election timing, binding choices and complete coverage.",
   note gas "Oil, gas or geothermal operating interests.",
   count (gas && !pool),
   count (gas && !pool && x.sameTract),
   count (gas && !pool && !x.sameTract),
   count (gas && !pool && x.sameTract && (x.bindingSeparation || x.electionToCombine.isSome)),
   count (gas && !pool && x.discoveredAfterElection && !x.existingCombinationIncludesFirst),
   count (gas && !pool && x.discoveredAfterElection && x.existingCombinationIncludesFirst),
   note pool "Unit plan effective during participation.",
   count pool,
   note pool "Suspend ordinary mandatory combination and separate elections.",
   count voluntary,
   note (voluntary && x.sameDepositOrLogicalJointProduction) "Joint development of the deposits is logical.",
   note (voluntary && x.allContiguousOrClose) "All tracts contiguous or close.",
   optionalDate (if gas && !pool then x.correctExtendedReturnDue else none),
   note (gas && !pool && (elect || x.bindingSeparation)) "Election binds subsequent years.",
   count (dry && x.unit),
   count (dry && together),
   count (dry && !together),
   note (dry && together) "Include all existing and later interests in each elected mine regardless of tract boundaries.",
   count (dry && x.splitDepositBetweenMines),
   optionalDate (if dry then x.correctExtendedReturnDue else none),
   note (dry && elect && x.electionToCombine.isSome) "Time aggregation from first development or operation expenditure.",
   note (dry && elect && x.splitDepositBetweenMines) "Time split from the first year of expenditures on multiple mines.",
   note (dry && (elect || x.bindingMineAggregation)) "Binding unless changed with consent.",
   note (gas || dry) "Production costs enter the §613 income limitation.",
   count (x.ownership == .nonOperating) ++ note (x.ownership == .nonOperating && together) "All same-kind interests under binding permission.",
   note (x.ownership == .nonOperating) "Nonoperating interests."]
def mineElection (elected : Bool) : MineralPair :=
  {ownership := .operatingOther,unit := true,allInterestsOfAffectedMines := true,
   electionToCombine := if elected then some true else none,
   electionFiled := some ⟨2026,4,15⟩,correctExtendedReturnDue := some ⟨2026,4,15⟩,
   singleKindOfOwnershipEachInterestAndAllOtherTermsVerified := true}
def joinedField (mode : Pooling) : MineralPair :=
  {ownership := .operatingOilGasGeo,pooling := mode,allContiguousOrClose := true,
   singleKindOfOwnershipEachInterestAndAllOtherTermsVerified := true}
theorem compelled_and_voluntary_fields :
    linkedMinerals (joinedField .compulsory) = some true ∧
    linkedMinerals (joinedField .voluntary) = some false ∧
    linkedMinerals {joinedField .voluntary with sameDepositOrLogicalJointProduction := true} = some true ∧
    linkedMinerals {mineElection true with electionFiled := some ⟨2026,4,16⟩} = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
