import TaxLaw.ShareReductionTests
import TaxLaw.RedemptionSpecial

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Distinguish a share attribution path (fractions multiply) from
-- §304(c)(1) control through corporate tiers (each tier must pass).
structure ControlRoutes where
  immediate : ShareRegister
  tiers : List (List ShareRegister) := []
  deriving Repr, FromJson, ToJson
def stake304 (r : ShareRegister) := shareStake r .control304 .allValue
def controlsThrough (chain : List ShareRegister) :=
  !chain.isEmpty && chain.all (fun r => Payout.control304 (stake304 r))
def readyRoutes (x : ControlRoutes) :=
  validShareRegister x.immediate && x.tiers.all
    (fun chain => !chain.isEmpty && chain.all validShareRegister)
-- If control is deemed, use the last controlling stake as a
-- witness. It is not the transferor's direct percentage.
def controllingStake (x : ControlRoutes) : DRD.Stake :=
  let via := (x.tiers.find? controlsThrough).bind (·.getLast?)
  stake304 (via.getD x.immediate)
-- Reg. §1.304-5(b). Measure issuer control before and buyer
-- control after. For (c)(2)(B) include the appropriate stock-only
-- transferors who retain or acquire a proprietary buyer interest.
structure PurchaserControl where
  issuerOverBuyer : ControlRoutes
  transferorsOverIssuer : ControlRoutes
  transferorsOverBuyerIncludingSharesReceived : ControlRoutes
  multipleTransferors : Bool
  propertyForSharesAndSellerGroupVerified : Bool
  deriving Repr, FromJson, ToJson
def relatedParties (p : PurchaserControl) : Sections.Chain :=
  ⟨controllingStake p.issuerOverBuyer,controllingStake p.transferorsOverIssuer,
    controllingStake p.transferorsOverBuyerIncludingSharesReceived,p.propertyForSharesAndSellerGroupVerified⟩
def ready304Parties (p : PurchaserControl) :=
  p.propertyForSharesAndSellerGroupVerified &&
    [p.issuerOverBuyer,p.transferorsOverIssuer,p.transferorsOverBuyerIncludingSharesReceived].all readyRoutes

deriving instance Repr, ToJson, FromJson for Sections.Borrowed
structure FormedBankParent where
  bankControlAcquired : Date
  transferredControlUnderPlanToBHCOnFormation : Bool
  incidentDistribution : Bool
  recipients : ControlRoutes
  individual : ShareRegister
  deriving Repr, FromJson, ToJson
structure Price304 where
  cashAndOtherProperty : Nat
  securities : Nat := 0
  debts : List Sections.Borrowed := []
  bank : Option FormedBankParent := none
  deriving Repr, FromJson, ToJson
def subjectLoans (p : Price304) := (p.debts.map Sections.countedDebt).sum
def relatedPriceValid (d : Date) (p : Price304) :=
  p.debts.all (fun l => l.assumed || l.encumbersShares) &&
  p.bank.all (fun b => b.bankControlAcquired.valid && b.bankControlAcquired.stamp ≤ d.stamp &&
    (ISO.afterMonths b.bankControlAcquired 24).valid && readyRoutes b.recipients &&
    validShareRegister b.individual)
def bankCriteria (d : Date) (p : Price304) (b : FormedBankParent) : Sections.BankHolding :=
  ⟨b.transferredControlUnderPlanToBHCOnFormation && ISO.within b.bankControlAcquired 24 d,
   b.incidentDistribution && p.cashAndOtherProperty+p.securities+subjectLoans p > 0,
   controllingStake b.recipients,(stake304 b.individual).valueBP⟩
def carvedSecurities (d : Date) (p : Price304) :=
  if p.bank.any (fun b => Sections.minority (bankCriteria d p b)) then p.securities else 0
def subject304 (d : Date) (p : Price304) :=
  p.cashAndOtherProperty+subjectLoans p+(p.securities-carvedSecurities d p)
theorem securities_taken_once (d : Date) (p : Price304) :
    subject304 d p + carvedSecurities d p = p.cashAndOtherProperty+subjectLoans p+p.securities := by
  unfold subject304 carvedSecurities
  split <;> omega

def unheldRegisters : ShareRegister := ⟨[commonBlock 1 100 100 []],true,true⟩
def heldRegisters : ShareRegister := ⟨[commonBlock 1 100 100 [[]]],true,true⟩
def dualControl (issuer : Bool) : PurchaserControl :=
  let direct := {immediate := heldRegisters : ControlRoutes}
  let empty := {immediate := unheldRegisters : ControlRoutes}
  let third := {empty with tiers := [[heldRegisters,heldRegisters]]}
  ⟨if issuer then direct else empty,direct,if issuer then third else direct,false,true⟩
theorem indirect_control_and_subsidiary_priority :
    controlsThrough [simpleOwners 5000 4500,simpleOwners 4800 5000] ∧
    !controlsThrough [simpleOwners 5000 4500,simpleOwners 4800 4999] ∧
    Sections.whoRedeems (relatedParties (dualControl true)) = some .issuer ∧
    Sections.whoRedeems (relatedParties (dualControl false)) = some .acquirer := by decide +kernel

def formedBank (valueBP : Nat) : Price304 :=
  let b : FormedBankParent := ⟨⟨2023,7,1⟩,true,true,
    {immediate := simpleOwners 4500 4500},simpleOwners 1000 valueBP⟩
  ⟨350000,100000,[⟨true,true,false,true,true,true,false,40000⟩],some b⟩
theorem bank_time_and_minority :
    subject304 familyExitDate (formedBank 999) = 350000 ∧
    subject304 familyExitDate (formedBank 1000) = 450000 ∧
    subject304 ⟨2025,7,2⟩ (formedBank 999) = 450000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
