import TaxLaw.LifeTax
namespace TaxLaw.Insurers
open Lean SourceReading

-- §814(a)–(g). The stock company option in (h) is a different election.
structure BorderBranch where
  domesticMutualLife : Bool
  lifeHealthRisksOnContiguousResidents : Bool
  principalPlaceInSameCountry : Bool
  wouldBeSeparateDomesticMutualLife : Bool
  returnWithExtensionTimelyElectedOrContinuing : Bool
  consentedRevocation : Bool
  firstEffectiveYear : Bool
  branchAssetsInitialFMV : Nat
  adjustedBasis : Nat
  transferredExceptReimbursement : Nat
  cumulativeDecreaseOfTentativeLICTI : Nat
  previouslyAddedTransfers : Nat
  allocableBranchForeignTaxes : Nat
def electedBranch (x : BorderBranch) :=
  x.domesticMutualLife && x.lifeHealthRisksOnContiguousResidents && x.principalPlaceInSameCountry &&
    x.wouldBeSeparateDomesticMutualLife && x.returnWithExtensionTimelyElectedOrContinuing && !x.consentedRevocation
def saleGain (x : BorderBranch) := if x.firstEffectiveYear then x.branchAssetsInitialFMV-x.adjustedBasis else 0
def branchTransfer (x : BorderBranch) :=
  min x.transferredExceptReimbursement (x.cumulativeDecreaseOfTentativeLICTI-x.previouslyAddedTransfers)
def branchElection : Article "US:814" :=
  ⟨direct electedBranch (fun x => (saleGain x, branchTransfer x, x.allocableBranchForeignTaxes,
    "separately account and exclude; recognize deemed gain and capped transfers; account for reimbursements as from another person. Disallow credit and deduction of branch foreign income taxes."))⟩

def companyCredit (p : FederalClass) (allowedUnder901AfterExclusions limit904 : Nat) :=
  if p == .outside then none else some (if p == .life then "801(b)" else "832(a)",
    min allowedUnder901AfterExclusions limit904)
def insuranceFTC : Article "US:841" :=
  ⟨direct (fun p : FederalClass × Nat × Nat => p.1 != .outside)
    (fun p => companyCredit p.1 p.2.1 p.2.2)⟩

structure YieldFacts where
  life : Bool
  insuranceLiabilitiesUSOpen : Nat
  insuranceLiabilitiesUSClose : Nat
  allAssetsOpen : Nat
  allAssetsClose : Nat
  worldNetInvestment : Nat
  actualConnectedIncome : Nat
  worldwideElectionCurrentOrContinuing : Bool
  revocationConsented : Bool
  qualifiedForeignCarrierWithAllBasesChecked : Bool
  deriving Repr, ToJson, FromJson
def worldYield (x : YieldFacts) :=
  x.worldwideElectionCurrentOrContinuing && !x.revocationConsented
def assetsPerThousand (x : YieldFacts) := if x.life then 1282 else 2024
def assetsN (x : YieldFacts) :=
  (x.insuranceLiabilitiesUSOpen+x.insuranceLiabilitiesUSClose)*assetsPerThousand x
def yieldRate (x : YieldFacts) :=
  if worldYield x then (2*x.worldNetInvestment,x.allAssetsOpen+x.allAssetsClose)
  else (if x.life then 21 else 22,1000)
def minimumInvestment (x : YieldFacts) :=
  let r := yieldRate x
  (assetsN x*r.1+10*r.2)/(20*r.2)
structure ForeignReturn where
  worldwide : Bool
  requiredAssetsCents : Nat
  statutoryFloorCents : Nat
  beforeOtherAdjustmentsCents : Nat
  increaseCents : Nat
  deriving Repr, DecidableEq, ToJson
def connected (x : YieldFacts) : ForeignReturn :=
  let m := minimumInvestment x
  let a := 100*x.actualConnectedIncome
  ⟨worldYield x,(assetsN x+10)/20,m,max a m,m-a⟩
def verifiedYield (x : YieldFacts) :=
  x.qualifiedForeignCarrierWithAllBasesChecked && (yieldRate x).2 > 0
def imposedMinimum : Article "US:842" := ⟨direct verifiedYield connected⟩
def foreignTax (x : YieldFacts) : Except String ForeignReturn :=
  if verifiedYield x then .ok (connected x) else .error "Check positive worldwide assets, applicable 2025 valuation bases, §842 classification and elections."
def yieldDemo (life worldwide : Bool) : YieldFacts :=
  ⟨life,4000000,6000000,48000000,52000000,500000,150000,worldwide,false,true⟩

theorem foreign_income_floor (p : YieldFacts) :
    (connected p).beforeOtherAdjustmentsCents ≥ minimumInvestment p ∧
    (connected p).increaseCents + 100*p.actualConnectedIncome = (connected p).beforeOtherAdjustmentsCents := by
  simp only [connected]; omega

end TaxLaw.Insurers
