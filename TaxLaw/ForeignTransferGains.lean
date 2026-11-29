import TaxLaw.FiveYearsAfterASettlorTransfers
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Foreign)

/-- Reg. §1.684-3. Death alone is insufficient. The stock and
    unrelated-sale exceptions apply to trusts only. All fields
    relate to the portion valued here, including outbound moves. -/
structure Exceptions684 where
  charitable501c3Ignoring508a : Bool
  deathWith1014Basis : Bool
  marketTransferToUnrelatedTrust : Bool
  domesticCompanyStockWithin1032 : Bool
  excludedDistributionOnEntityInterest : Bool
  deriving Repr, ToJson, FromJson

def special684 (isTrust : Bool) (s : Exceptions684) :=
  s.deathWith1014Basis || (isTrust && (s.charitable501c3Ignoring508a ||
    s.marketTransferToUnrelatedTrust || s.domesticCompanyStockWithin1032 ||
    s.excludedDistributionOnEntityInterest))

structure Outgoing where
  portion : Foreign
  otherRegulations : Exceptions684
  domesticTrustMigratesInstead : Bool
  deriving Repr, ToJson, FromJson

def exempt684 (x : Outgoing) :=
  x.portion.independent684RegulatoryException || special684 x.portion.trustNotEstate x.otherRegulations

structure OffshoreGain where
  deemedImmediatelyBeforeMove : Bool
  treatAsSale : Bool
  federalRecognized : Nat
  californiaUnder684 : Nat
  deriving DecidableEq, Repr, ToJson

/-- The migration fiction of §684(c) does not by itself establish
    ownership under §679. Use that separate determination (including
    §679(a)(5) where applicable) in the original portion. -/
def Sale684 (x : Outgoing) :=
  let q := x.portion
  (q.treatedUSTransferToForeign ∨ x.domesticTrustMigratesInstead) ∧ ¬exempt684 x ∧
   (¬q.trustNotEstate ∨ (¬q.deemedOwnerOtherGrounds ∧ ¬OwnForeign q))

def recognized684 (x : Outgoing) : Option OffshoreGain :=
  let q := x.portion
  if !q.entirePortionAndExceptionsVerified || (x.domesticTrustMigratesInstead && !q.trustNotEstate)
    then none
  else
    let sale := (q.treatedUSTransferToForeign || x.domesticTrustMigratesInstead) && !exempt684 x &&
        !(q.trustNotEstate && (q.deemedOwnerOtherGrounds || TrustIncome.transferor q))
    some ⟨x.domesticTrustMigratesInstead, sale, if sale then q.propertyValue-q.propertyCost else 0, 0⟩

theorem no_684_gain_in_california (x : Outgoing) (v : OffshoreGain) :
  recognized684 x = some v ↔ x.portion.entirePortionAndExceptionsVerified ∧
   (x.domesticTrustMigratesInstead → x.portion.trustNotEstate) ∧
   v.deemedImmediatelyBeforeMove=x.domesticTrustMigratesInstead ∧
   (v.treatAsSale ↔ Sale684 x) ∧ v.californiaUnder684=0 ∧
   (v.treatAsSale → v.federalRecognized=x.portion.propertyValue-x.portion.propertyCost) ∧
   (¬v.treatAsSale → v.federalRecognized=0) := by
   cases v
   simp [recognized684,Sale684,←when_owned];grind

theorem actual_transfer_gain (p : Foreign) (s : Exceptions684) (v : OffshoreGain)
    (ok : recognized684 ⟨p,s,false⟩ = some v) :
    v.federalRecognized =
      TrustIncome.outboundGain {p with independent684RegulatoryException := exempt684 ⟨p,s,false⟩} := by
  have h := (no_684_gain_in_california ..).mp ok
  simp [Sale684,←when_owned,TrustIncome.outboundGain,TrustIncome.transferor,TrustIncome.usBeneficiary] at *
  grind

def foreignGain (noUS : Bool) : Outgoing := ⟨offshore noUS,⟨false,false,false,false,false⟩,false⟩

theorem ownership_blocks_sale :
  recognized684 (foreignGain false) = some ⟨false,false,0,0⟩ ∧
  recognized684 (foreignGain true) = some ⟨false,true,600,0⟩ := by decide +kernel
end TaxLaw.FiduciaryLaw
