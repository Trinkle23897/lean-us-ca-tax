import TaxLaw.SeparatedChild
namespace TaxLaw.OrdinaryBase
open Lean
open Kin
-- A paired 2025 worked return. The parents are divorced without
-- remarriage, each has wages of $24,000. The four-year-old
-- has no income, one parent each night, and no other claimants.
-- Decrees predating the child are not assumed to cover this child.
structure DecreeYear where
  nightsWithCustodian : Nat
  custodianPaid : Nat
  noncustodianPaid : Nat
  unrelatedSupport : Nat
  document : Option ReleaseDocument
  allOther2025FactsAsInCasesDaughter : Bool
  anyRequiredRevocationCopyAttached : Bool
  deriving Repr,ToJson,FromJson

def parents2025 (x : DecreeYear) : TwoParents :=
  ⟨.decree,⟨x.custodianPaid,false,0⟩,⟨x.noncustodianPaid,false,0⟩,
   x.unrelatedSupport,365,false⟩
def release2025 (x : DecreeYear) :=
  transfers152 (parents2025 x) ((x.document.map CustodyBasis.current).getD .noRelease)
def childOf (x : DecreeYear) (receiving : Bool) : Candidate :=
  let n := if receiving then 365-x.nightsWithCustodian else x.nightsWithCustodian
  let paid := if receiving then x.noncustodianPaid else x.custodianPaid
  let parents := x.noncustodianPaid+x.custodianPaid
  {Cases.daughter with
    providedByFiler := paid, totalSupport := parents+x.unrelatedSupport,
    livedTogetherUS := n, livedTogetherCA := n, qualifyingChildOfOther := receiving,
    release := if release2025 x then some ⟨receiving,true,parents,365,true⟩ else none}

theorem custody_benefits (x : DecreeYear) (n : 183 ≤ x.nightsWithCustodian) :
    let left := assess 19900801 (childOf x false) true
    let right := assess 19900801 (childOf x true) true
    left.dependent = !release2025 x ∧ right.dependent = release2025 x ∧
    left.usEarnedChild ∧ left.caEarnedChild ∧ left.care ∧
    !right.usEarnedChild ∧ !right.caEarnedChild ∧ !right.care := by
  have h : ¬183 ≤ 365-x.nightsWithCustodian := by omega
  cases v : release2025 x <;> simp [assess,childOf,Cases.daughter,shared,childLink,ageTest,
    California.Date.stamp,Kin.age,n,h,relative,Identification.works32,Identification.accepted3514,v]

structure DecreeResult where
  transferred : Bool
  both213 : Bool
  custodyReturn : Personal.Output
  otherReturn : Personal.Output
  net : Int
  deriving Repr,ToJson

def divorcePair (x : DecreeYear) : Except String DecreeResult := do
  if !x.allOther2025FactsAsInCasesDaughter || x.nightsWithCustodian < 183 ||
      x.nightsWithCustodian > 365 || !common152e (parents2025 x) then
    throw "Requires two divorced CA residents with documented support majority, child and home facts"
  if x.document.any (fun d => match d.writing with
      | .decreePages _ _ => true
      | _ => (signed8332 d && !d.attachedThisYear) ||
             (d.revocationCovers2025AndReasonableWrittenNoticeYear.any (· < 2025) &&
                !x.anyRequiredRevocationCopyAttached)) then
    throw "Resolve the dates and release or revocation attachments before allocating the child"
  let l ← Personal.calculate (Cases.derived .hoh (Cases.familyFacts (childOf x false)))
  let r ← Personal.calculate (Cases.derived .single (Cases.familyFacts (childOf x true)))
  if overlap (l.events.kin.getD []) (r.events.kin.getD []) then
    throw "Two claims for the same child and the same benefit"
  return ⟨release2025 x,bothMedical213 (parents2025 x),l,r,l.netTax+r.netTax⟩

def revokeYear (y : Nat) : DecreeYear :=
  ⟨230,6000,4000,0,some ⟨.form8332OrSinglePurposeEquivalent,true,true,some y⟩,true,true⟩
end TaxLaw.OrdinaryBase
