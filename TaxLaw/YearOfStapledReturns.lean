import TaxLaw.LinkedGroupReading

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CompanyGroupLaw (Membership GoodsTrade toMember)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure StapledTrades where
  companies : JoinedEntities
  controls : MembershipProof
  domestic : GoodsTrade
  foreign : GoodsTrade
  -- Both subject to CA franchise tax throughout the year.
  -- Worldwide basis, no §1504(d) election, other group,
  -- intercompany items, branch or minimum tax adjustments, FTC
  -- or other differences. For §1563, no excluded or overlapping
  -- blocks. Each deducts its current state tax.
  regularSeparateReturnsAndWorldwideAmountsVerified : Bool
  deriving Repr, FromJson, ToJson
structure StapledReturns where
  status : Result269B
  satisfiesParentPercentageBy1563Attribution : Bool
  membership : Membership
  first : Elections.MemberTax
  second : Elections.MemberTax
  federal : Nat
  california : Int
  deriving Repr, DecidableEq, ToJson
def domesticAndDeemedReturns (x : StapledTrades) : Option StapledReturns := do
  let j := x.companies
  let status ← linkedStatus j
  guard (x.regularSeparateReturnsAndWorldwideAmountsVerified && j.others.isEmpty && j.first.kind == .domestic &&
    status.deemedDomestic && !status.deemedReorganizationF && status.foreignExclusion1504 &&
    !x.controls.multipleGroups && x.controls.gap.isNone &&
    (x.domestic.receipts++x.foreign.receipts).all (·.2.sellerTaxableHere))
  let ca ← decideMembership j x.controls
  let a ← toMember x.domestic x.foreign
  let b ← toMember x.foreign x.domestic
  let first := Elections.memberTaxes ca.includedOnThisReport a
  let second := Elections.memberTaxes ca.includedOnThisReport b
  let majority := status.attributeStock1563 &&
    (testedPair j).any (fun m => Elections.controlledShares (attributedByStaple m))
  return ⟨status,majority,ca,first,second,first.taxIfSeparate+second.taxIfSeparate,first.stateTax+second.stateTax⟩
def linkedTaxRule (key : String) (q : StapledTrades) : Option (Resolution StapledReturns) :=
  if ["US:269B","US:11","25105"].contains key then
    (domesticAndDeemedReturns q).map fun v => .onlyWhen true v v else none
theorem linkedTax_cases (k : String) (q : StapledTrades) (r : StapledReturns) :
    resolve (linkedTaxRule k) q = some r ↔ permits (linkedTaxRule k) q r :=
  prescribed_effect _ _ _

def operatingStaple (votes : Nat) : StapledTrades :=
  let p := CompanyGroupLaw.groupExample false true true
  ⟨linkedOwners 8000 votes,noOtherGroup,p.parent,{p.subsidiary with profitBeforeStateTax := 50000},true⟩
def taxesOnLinkedVotes (votes : Nat) :=
  (domesticAndDeemedReturns (operatingStaple votes)).map fun p =>
    ((p.satisfiesParentPercentageBy1563Attribution,p.status.foreignExclusion1504,p.membership.includedOnThisReport),
     (p.first.stateBase,p.second.stateBase,p.california,p.federal))
set_option maxRecDepth 100000 in
theorem combined_sales_change_both_liabilities :
    taxesOnLinkedVotes 5000 = some ((true,true,false),(173333,25000,17533,48818)) ∧
    taxesOnLinkedVotes 5001 = some ((true,true,true),(125000,31250,13813,49600)) :=
  by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
