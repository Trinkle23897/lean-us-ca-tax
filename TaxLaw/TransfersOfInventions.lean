import TaxLaw.WhatTheAssetIs
import TaxLaw.TransferRights
namespace TaxLaw.AssetCharacterLaw
open Lean
open Markets (Fraction Transfer License LicenseEffect Retained Termination)
deriving instance Repr, FromJson, ToJson for Retained, License, Termination
deriving instance DecidableEq, Repr, ToJson for LicenseEffect

/-- Use these fractions only where §§267(b) or 707(b) ordinarily
    say 'more than 50 percent'. Apply modified attribution first. -/
structure Relation where
 spouseAncestorOrDescendant : Bool
 otherIndependent267bOr707b : Bool
 fractions : List Fraction
 deriving Repr,FromJson,ToJson
def related (q : Relation) :=
 q.spouseAncestorOrDescendant || q.otherIndependent267bOr707b ||
    q.fractions.any (fun a=>4*a.owned≥a.total)
structure Patent where
 individual : Bool
 maker : Bool
 paidBeforeReduction : Bool
 employer : Bool
 toMaker : Relation
 toAcquirer : Relation
 allRightsOrUndividedPiece : Bool
 giftInheritanceOrDevise : Bool
 periodicOrContingentPayments : Bool
 deriving Repr,FromJson,ToJson

def provedFractions (q : Patent) :=
 q.toMaker.fractions.all Fraction.valid && q.toAcquirer.fractions.all Fraction.valid
def patent (q : Patent) :=
 if provedFractions q then some (Assets.longPatent
   ⟨q.individual,q.maker,q.paidBeforeReduction,q.employer||related q.toMaker,
      q.allRightsOrUndividedPiece,q.giftInheritanceOrDevise,related q.toAcquirer⟩) else none

theorem who_holds (q : Patent) (v : Bool) :
 patent q=some v ↔ provedFractions q ∧ (v=true ↔
   q.individual ∧ (q.maker ∨ q.paidBeforeReduction ∧ ¬q.employer ∧ ¬related q.toMaker) ∧
   q.allRightsOrUndividedPiece ∧ ¬q.giftInheritanceOrDevise ∧ ¬related q.toAcquirer) := by
 cases v <;>simp [patent,Assets.longPatent,Assets.holderSale] <;>grind
theorem payment_independent (x : Patent) (t : Bool) :
 patent {x with periodicOrContingentPayments:=t}=patent x:=rfl
def owns (n : Nat) : Patent :=
 ⟨true,true,false,false,⟨false,false,[]⟩,⟨false,false,[⟨n,1000⟩]⟩,true,false,true⟩

def byValue (p : Transfer × Int) :=
 if p.1.linksAfterAttribution.all Markets.validated then
    some (if Markets.converts p.1 then p.2.toNat else 0) else none
theorem ordinary_transfer (q : Transfer × Int) (v : Nat) :
 byValue q=some v ↔ (∀ a∈q.1.linksAfterAttribution,Markets.validated a) ∧
     v=(if q.1.directOrIndirectSaleOrExchange && (q.1.depreciableToBuyer||q.1.patentApplication) &&
          q.1.linksAfterAttribution.any Markets.connected then q.2.toNat else 0) := by
 simp [byValue,Markets.converts];grind
def application (n : Nat) : Transfer × Int :=
 (⟨true,false,true,[.corporation ⟨n,1000⟩]⟩,32000)

structure AlienFirm where
 qualifyingRightsSoldByUSPersonToForeignCorporation : Bool
 gainOtherwiseCapitalOr1231 : Nat
 votesAfter958 : Fraction
 deriving Repr,FromJson,ToJson
def byVote (q : AlienFirm) :=
 if !q.votesAfter958.valid then none
 else some (if q.qualifyingRightsSoldByUSPersonToForeignCorporation && q.votesAfter958.majority
      then q.gainOtherwiseCapitalOr1231 else 0)
theorem voting_power (q : AlienFirm) (v : Nat) :
 byVote q=some v ↔ q.votesAfter958.valid ∧
    v=(if q.qualifyingRightsSoldByUSPersonToForeignCorporation ∧
        2*q.votesAfter958.owned>q.votesAfter958.total then q.gainOtherwiseCapitalOr1231 else 0) := by
 by_cases a:q.votesAfter958.valid=true <;>simp [byVote,Fraction.majority,a] <;>grind

def cancellation (x : Termination × Nat) := if Markets.exchangeProceeds x.1 then x.2 else 0
theorem qualifies_as_exchange (x : Termination × Nat) (v : Nat) :
 some (cancellation x)=some v ↔
   match x.1 with
   | .lessee => v=x.2
   | .goodsDistributor b => v=if b then x.2 else 0
   | .other => v=0 := by
 cases h:x.1 <;>simp [cancellation,Markets.exchangeProceeds,h,eq_comm]

def license (x : License) :=
 if x.franchiseTrademarkOrTradeName && x.transferIncludingRenewal then some (Markets.licenseEffect x) else none
theorem what_is_retained (x : License) (v : LicenseEffect) :
 license x=some v ↔ x.franchiseTrademarkOrTradeName ∧ x.transferIncludingRenewal ∧
   (v.capitalAssetTreatmentBarred=true ↔ x.retained≠[] ∨ x.contingentOnProductivityUseOrDisposition) ∧
   v.deductible162=(if x.contingentOnProductivityUseOrDisposition ∧
     x.annualIncludingOptionsAndExpectedRenewals ∧ x.similarAmountOrFixedFormula then x.paymentThisYear else 0) ∧
   v.toCapitalAccount+v.deductible162=x.paymentThisYear := by
 cases v;simp [license,Markets.licenseEffect,and_assoc];grind

def franchise : License := ⟨true,true,[.quality],true,true,true,4000⟩
end TaxLaw.AssetCharacterLaw
