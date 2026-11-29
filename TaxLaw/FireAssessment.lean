import TaxLaw.TransferParcel
namespace TaxLaw.Conditional
open Lean
open Replacement California

inductive Acquisition where
  | originalPersonsTakeTitle
  | originalEntityTakesTitle
  | originalOwnersMixedTakeTitle
  | otherOwnersTakeTitle
  | entityInterestOnly
  deriving DecidableEq, Repr, FromJson, ToJson

def obtainsTitle (m : Acquisition) :=
  m != .otherOwnersTakeTitle && m != .entityInterestOnly

structure SameCounty where
  suffered : Date
  acquiredOrCompleted : Date
  claim : Date
  specialDisaster : Event
  governorDeclared : Bool
  land : Loss
  improvements : Loss
  route : Acquisition
  portionsOfOneReplacement : List Lot
  originalAdjustedBase : Nat
  originalCashAtTransfer : Nat
  originalOwnersCountyAssessmentNoOtherReliefConfirmed : Bool
  deriving Repr, FromJson, ToJson

def localFile (x : SameCounty) : Disaster :=
  ⟨x.suffered,x.acquiredOrCompleted,x.claim,x.specialDisaster,
   damage x.governorDeclared x.land x.improvements,obtainsTitle x.route,
   true,false,false,false,false,x.originalAdjustedBase,
   matchingValue x.portionsOfOneReplacement,otherValue x.portionsOfOneReplacement⟩

theorem title_required (x : SameCounty) :
    (sameEligible (localFile x) → obtainsTitle x.route ∧ x.governorDeclared ∧
      ISO.within x.suffered (12*sameYears x.suffered x.specialDisaster) x.acquiredOrCompleted ∧
      matchingValue x.portionsOfOneReplacement > 0) ∧
    sameEligible (localFile {x with route := .originalEntityTakesTitle}) =
      sameEligible (localFile {x with route := .originalPersonsTakeTitle}) ∧
    (estimate (localFile {x with route := .entityInterestOnly})).grant = false := by
  simp [estimate,otherEligible,sameEligible,localFile,obtainsTitle,background,Realty.victim,
    damage,years]
  grind

structure Original where
  retainedBaseDollars : Nat
  reassessAtCashDollars : Nat
  later70cReconstructionExcluded : Bool
  deriving Repr, ToJson

structure TransferResult where
  years : Nat
  fullCashBefore : Nat
  qualifiedDisasterDamage : Bool
  section69Grant : Bool
  protectedMarketCents : Nat
  changeInOwnershipMarketCents : Option Nat
  originalIfGranted : Option Original
  replacement : Option Quote
  entityOwnershipRequiresSeparate64Analysis : Bool
  deriving Repr, ToJson

def assessment (x : SameCounty) : TransferResult :=
  let d := localFile x
  let q := estimate d
  let f := prior d
  let e := x.route == .entityInterestOnly
  let ok := q.grant
  let original := if ok then some ⟨x.originalAdjustedBase,x.originalCashAtTransfer,true⟩ else none
  let newValue := if ok then newlyValuedCents x.portionsOfOneReplacement f
    else 100*(d.comparableValue+d.dissimilarValue)
  ⟨q.windowYears,f,Realty.victim d.damage,ok, if ok then similarCents x.portionsOfOneReplacement f else 0,
    if e then none else some newValue, original, if e then none else some q,e⟩

theorem entity_alone (x : SameCounty) (e : x.route = .entityInterestOnly) :
    (assessment x).section69Grant = false ∧ (assessment x).originalIfGranted = none ∧
    (assessment x).replacement = none ∧ (assessment x).changeInOwnershipMarketCents = none := by
  have no : (estimate (localFile x)).grant = false := by
    simp [estimate,sameEligible,otherEligible,background,localFile,obtainsTitle,e]
  simp [assessment,no,e]

theorem relief_effects (x : SameCounty) (ok : (assessment x).section69Grant) :
    let d := localFile x
    let a := assessment x
    a.originalIfGranted = some ⟨x.originalAdjustedBase,x.originalCashAtTransfer,true⟩ ∧
    a.replacement = some (estimate d) ∧
    a.protectedMarketCents + a.changeInOwnershipMarketCents.getD 0 =
      100*(x.portionsOfOneReplacement.map Lot.value).sum := by
  have h : x.route ≠ .entityInterestOnly := by
    intro e; have i := (entity_alone x e).1; simp [i] at ok
  change (estimate (localFile x)).grant = true at ok
  simp [assessment,h,ok,(allocation x.portionsOfOneReplacement (prior (localFile x))).2]

def afterFire (x : SameCounty) : Except String TransferResult := do
  if !x.originalOwnersCountyAssessmentNoOtherReliefConfirmed ||
     20030701 > x.suffered.stamp || x.originalAdjustedBase == 0 ||
     x.portionsOfOneReplacement.any (·.value == 0) ||
     [x.land,x.improvements].any (fun z => z.physical+z.distinctValueLostFromDisasterAccess > z.fullCashBefore) then
    throw "Verify same county, claim, replacement title, disjoint physical and access losses, assessor's allocations and other relief"
  let _ ← rebuild (localFile x)
  return assessment x

def halfSite (permanent : Bool) (extra := 0) (companyShares := false) : SameCounty :=
  ⟨⟨2025,1,8⟩,⟨2025,9,15⟩,⟨2025,10,10⟩,.ordinary,true,
   ⟨400000,0,0,false⟩,⟨600000,300000,1,permanent⟩,
   if companyShares then .entityInterestOnly else .originalEntityTakesTitle,
   [⟨600000,true,.similarGovernmentRestrictions⟩,
    ⟨600000+extra,true,.similarGovernmentRestrictions⟩,
    ⟨80000,false,.similarGovernmentRestrictions⟩],300000,610000,true⟩

def bargain : SameCounty :=
  { halfSite true with portionsOfOneReplacement := [⟨280000,true,.similarGovernmentRestrictions⟩] }
end TaxLaw.Conditional
