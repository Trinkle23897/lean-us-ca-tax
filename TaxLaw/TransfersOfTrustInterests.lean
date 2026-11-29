import TaxLaw.GrantorAndHolderReturns
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Foreign)

/-- §683 triggers recognition of a computed gain. The amount
    is supplied net of basis and any adjustments; §351 investment
    company status and §642(c)(5) status are independent. -/
structure Exchange where
  propertyForInterestInOtherTrustAssets : Bool
  investmentCompanyIfCorporate : Bool
  pooledIncomeFund : Bool
  realized : Int
  deriving Repr, ToJson, FromJson

def trustExchange (p : Exchange) :=
   if p.propertyForInterestInOtherTrustAssets && p.investmentCompanyIfCorporate &&
      !p.pooledIncomeFund then p.realized.toNat else 0

theorem pooled_fund_exception (x : Exchange) (n : Nat) :
    some (trustExchange x)=some n ↔
      (x.propertyForInterestInOtherTrustAssets ∧ x.investmentCompanyIfCorporate ∧ ¬x.pooledIncomeFund ∧
        x.realized>0 ∧ (n:Int)=x.realized) ∨
      ((¬x.propertyForInterestInOtherTrustAssets ∨ ¬x.investmentCompanyIfCorporate ∨ x.pooledIncomeFund ∨
         x.realized≤0) ∧ n=0) := by
  simp [trustExchange];grind

/-- One property portion. In Foreign, the §679(b) flag must
    mean that the lack of a US beneficiary was the sole obstacle
    to ownership for the immediately preceding year. -/
def OwnForeign (q : Foreign) :=
  q.treatedUSTransferToForeign ∧ q.trustNotEstate ∧ ¬q.excludedCompensationTrust ∧
  ¬q.transferAtDeath ∧ ¬q.fullConsiderationAfterNoteRestrictions ∧
    (q.discretionSideArrangementIndirectOrBorrowedUse ∨ q.unrebuttedAdministrativeFinding ∨
      ¬q.noUSUseOrAccumulationOrTerminationBenefit)

theorem when_owned (q : Foreign) : TrustIncome.transferor q ↔ OwnForeign q := by
  simp [TrustIncome.transferor,TrustIncome.usBeneficiary,OwnForeign,and_assoc];grind

def byTransfer (q : Foreign) : Option (Bool × Nat) :=
  if q.entirePortionAndExceptionsVerified then some (TrustIncome.transferor q,TrustIncome.catchUp q)
  else none

theorem beneficiary_changed (q : Foreign) (v : Bool × Nat) :
    byTransfer q=some v ↔ q.entirePortionAndExceptionsVerified ∧ (v.1 ↔ OwnForeign q) ∧
     (v.1 ∧ q.usBeneficiaryNewThisYear → v.2=q.attributablePriorUNI) ∧
     (¬v.1 ∨ ¬q.usBeneficiaryNewThisYear → v.2=0) := by
  cases v
  simp [byTransfer,TrustIncome.catchUp,←when_owned];grind

def offshore (noUS : Bool) : Foreign :=
  ⟨true,true,400,1000,false,false,false,noUS,false,false,!noUS,500,false,false,true⟩
end TaxLaw.FiduciaryLaw
