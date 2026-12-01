import TaxLaw.ReviewEvidence
import TaxLaw.CorporateSharePaths
import TaxLaw.AttachedAssets

namespace TaxLaw.ReportingEvidence
open Lean CodeConstructionLaw ReviewEvidence
open CorporateEarningsLaw (ShareEdge shareLink edgeFraction318 validEdge318)

structure Step where
  edge : ShareEdge
  intoUSPerson : Bool
  deriving Repr, ToJson, FromJson

/-- §6038A(c)(5) modifies two different directions in §318(a).
    All other edges, including the §318(a)(3)(C) 50% threshold,
    use the ordinary rule. -/
def stepShare (fromUS : Bool) (s : Step) : Nat × Nat :=
  let k := shareLink s.edge
  if Payout.direction k == .toEntity && !fromUS && s.intoUSPerson then (0,1)
  else match k with
    | .fromCorporation u total => if 10*u ≥ total then (u,total) else (0,1)
    | _ => edgeFraction318 .ordinary s.edge

def attributed (fromUS : Bool) (prior : Payout.Mode) : List Step → Nat × Nat
  | [] => if fromUS then (0,1) else (1,1)
  | s::tail =>
    let next := Payout.direction (shareLink s.edge)
    if Payout.canContinue prior next then
      let a := stepShare fromUS s
      let b := attributed s.intoUSPerson next tail
      (a.1*b.1,a.2*b.2)
    else (0,1)

theorem opposite_directions (u d : Nat) :
    stepShare true ⟨.via (.fromCorporation u d),false⟩ =
       (if 10*u ≥ d then (u,d) else (0,1)) ∧
    stepShare false ⟨.via (.toCorporation u d),true⟩ = (0,1) := ⟨rfl,rfl⟩

/-- One date and one foreign person. Partition outstanding shares into
    disjoint lots. Overlapping paths within one lot must be nested. -/
structure Lot where
  id : Nat
  votes : Nat
  value : Nat
  legalHolderIsUS : Bool
  pathsToThisPerson : List (List Step)
  deriving Repr, ToJson, FromJson

structure Ownership where
  domesticCorporation : Bool
  allClassesDisjointLotsAndNestedPathsVerified : Bool
  lots : List Lot
  deriving Repr, ToJson, FromJson

def ownershipFraction (lots : List Lot) (weight : Lot → Nat) : Rat :=
  let owned := lots.foldl (fun (a : Rat) lot =>
    let share := lot.pathsToThisPerson.foldl (fun (best : Rat) path =>
      let (n,d) := attributed lot.legalHolderIsUS .direct path
      max best ((n : Rat)/d)) 0
    a + share * weight lot) 0
  let total := (lots.map weight).sum
  if total = 0 then 0 else owned / total

def ownership (x : Ownership) : List (Norm Effect) :=
  let ids := x.lots.map (·.id)
  let ok := x.allClassesDisjointLotsAndNestedPathsVerified && !ids.isEmpty &&
    ids.eraseDups.length == ids.length && x.lots.all fun l =>
      l.value > 0 && l.pathsToThisPerson.all (fun p => p.all (validEdge318 ·.edge))
  let v := ownershipFraction x.lots Lot.votes
  let n := ownershipFraction x.lots Lot.value
  [clause (!ok) False (.missing "Verified outstanding classes, intermediate ownership and nonduplicated paths."),
   clause ok False (.ratio v.num v.den),
   clause ok False (.ratio n.num n.den),
   clause ok False (.finding "Domestic corporation meets the §6038A(a) ownership test on this date"
     (x.domesticCorporation && (4*v ≥ 1 || 4*n ≥ 1)))]

def quarter : Ownership :=
  ⟨true,true,[⟨1,100,100,true,[[⟨.via (.fromCorporation 25 100),false⟩]]⟩]⟩

theorem attribution_boundaries :
    attributed true .direct [⟨.via (.fromCorporation 10 100), false⟩] = (10,100) ∧
    attributed true .direct [⟨.via (.fromCorporation 9 100), false⟩] = (0,1) ∧
    attributed true .direct [⟨.via (.toCorporation 10 100), false⟩] = (0,1) ∧
    ownershipFraction quarter.lots Lot.value = 1/4 := by decide +kernel

inductive OtherFiling where
  | none
  | timelySameYear3520
  | timelySameYear8621
  | timelySameYear5471Or8865
  | joint5471Or8865 (requiredNotification : Bool)
  | grantorTrust (timely3520 timely3520AOrSubstitute : Bool)
  deriving Repr, ToJson, FromJson

def duplicates : OtherFiling → Bool
  | .none => false
  | .joint5471Or8865 notified => notified
  | .grantorTrust owner trust => owner && trust
  | _ => true

/-- Totals at the prescribed valuation dates. For a domestic entity the
    aggregate covers any required common-owner group. Apply the separate
    instructions on joint ownership and all other asset exclusions first. -/
structure AssetTotals where
  endDollars : Nat
  peakDollars : Nat
  deriving Repr, ToJson, FromJson

structure Assets where
  specifiedAndReturnRequired : Bool
  domesticEntity : Bool
  marriedJoint : Bool
  qualifiesAbroad : Bool
  allAssets : AssetTotals
  withoutThisAsset : AssetTotals
  otherFilingForThisAsset : OtherFiling
  formsAndCountsListedInPartIV : Bool
  deriving Repr, ToJson, FromJson

def assetThreshold (x : Assets) : Bool :=
  let t := if x.domesticEntity && duplicates x.otherFilingForThisAsset
    then x.withoutThisAsset else x.allAssets
  Preparers.hasAssets ⟨x.specifiedAndReturnRequired,!x.domesticEntity && x.marriedJoint,
    !x.domesticEntity && x.qualifiesAbroad,t.endDollars,t.peakDollars⟩

def assets (x : Assets) : List (Norm Effect) :=
  let a := x.allAssets
  let b := x.withoutThisAsset
  let ok := b.endDollars ≤ a.endDollars && b.peakDollars ≤ a.peakDollars &&
    b.endDollars ≤ b.peakDollars && a.endDollars ≤ a.peakDollars
  let duplicate := duplicates x.otherFilingForThisAsset
  let due := ok && assetThreshold x
  [clause (!ok) False (.conflict "Inconsistent aggregate values."),
   clause ok False (.finding "Form 8938 threshold exceeded" (assetThreshold x)),
   clause due duplicate (.duty "Report the asset in detail."),
   clause (due && duplicate) False (.duty "Identify the other forms and counts in Part IV."),
   clause (due && duplicate) False (.finding "Part IV identification completed" x.formsAndCountsListedInPartIV)]

def joint : Assets :=
  ⟨true,false,true,false,⟨100000,150001⟩,⟨40000,75000⟩,.timelySameYear5471Or8865,true⟩

theorem entity_and_individual_threshold :
    assetThreshold joint ∧ !assetThreshold {joint with domesticEntity := true} ∧
    assetThreshold {joint with domesticEntity := true, otherFilingForThisAsset := .grantorTrust true false} ∧
    !duplicates (.joint5471Or8865 false) := by decide +kernel

end TaxLaw.ReportingEvidence
