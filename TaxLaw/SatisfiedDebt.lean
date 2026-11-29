import TaxLaw.DebtorLevel
namespace TaxLaw.ExclusionLaw
open Lean
-- §108(e). The appropriate §1273/§1274 branch, control,
-- adjusted basis, cash adjustment, and actual consideration
-- are independently established. Partnership attribution is
-- to the partners just before discharge, not to the new owner.
inductive InstrumentPaid
 | cash (amount : Nat)
 | corporateShareholderCapital (adjustedBasis : Nat)
 | corporateShares (fairValue : Nat)
 | partnershipCapitalOrProfits (fairValue : Nat)
 | newInstrument1273or1274 (issuePrice : Nat)
 | newInstrument1273b4 (statedRedemption treatedInterest : Nat)
 deriving Repr, ToJson, FromJson, DecidableEq

structure Acquittance where
  deemedPaid : Nat
  ineligible118 : Bool
  allocateToPartnersJustBefore : Bool
  deriving Repr, ToJson, DecidableEq
def paidByLaw : InstrumentPaid → Option Acquittance
 | .cash n | .corporateShares n | .newInstrument1273or1274 n => some ⟨n,false,false⟩
 | .corporateShareholderCapital n => some ⟨n,true,false⟩
 | .partnershipCapitalOrProfits n => some ⟨n,false,true⟩
 | .newInstrument1273b4 n i => if i≤n then some ⟨n-i,false,false⟩ else none
def Consideration (x : InstrumentPaid) (v : Acquittance) : Prop :=
 (v.ineligible118 ↔ x=.corporateShareholderCapital v.deemedPaid) ∧
 (v.allocateToPartnersJustBefore ↔ x=.partnershipCapitalOrProfits v.deemedPaid) ∧
 match x with
 | .newInstrument1273b4 n i => v.deemedPaid+i=n
 | .cash n | .corporateShares n | .corporateShareholderCapital n
 | .newInstrument1273or1274 n | .partnershipCapitalOrProfits n => v.deemedPaid=n
theorem satisfy (x : InstrumentPaid) (v : Acquittance) :
 paidByLaw x=some v ↔ Consideration x v := by
 cases v; cases x <;> simp [Consideration,paidByLaw] <;> grind

structure DischargedValue where
  paid : InstrumentPaid
  principal : Nat
  unamortizedPremium : Nat
  unamortizedDiscount : Nat
  noOverridingRegulationOrOtherAdjustment : Bool
  deriving Repr,ToJson,FromJson

-- Positive income before §108 exclusions. Any COD which is
-- ultimately included adds zero to the §856(c)(2),(3) tests.
def canceledValue (x : DischargedValue) :=
 if x.noOverridingRegulationOrOtherAdjustment &&
    x.unamortizedDiscount≤x.principal+x.unamortizedPremium then
  (paidByLaw x.paid).map fun a =>
   (x.principal+x.unamortizedPremium-x.unamortizedDiscount-a.deemedPaid, 0)
 else none
theorem net_instrument (x : DischargedValue) (v : Nat × Nat) :
 canceledValue x=some v ↔ x.noOverridingRegulationOrOtherAdjustment ∧
  x.unamortizedDiscount≤x.principal+x.unamortizedPremium ∧ ∃ a, Consideration x.paid a ∧
  v.2=0 ∧ v.1=x.principal+x.unamortizedPremium-(a.deemedPaid+x.unamortizedDiscount) := by
 cases v;cases h : paidByLaw x.paid <;> simp [canceledValue,← satisfy,h];grind

structure Creditor where
 claimSatisfiedWithStockOfDebtorSuccessorOr368Controller : Bool
 stockOrDerivedBasisProperty : Bool
 partnershipAnalogRequiresRegulatoryInquiry : Bool
 allowedBadDebt166aOrB : Nat
 allowedOrdinaryExchangeLoss : Nat
 includedOnExchange : Nat
 applicableCashBasisAdjustment : Int
 exchangeOfStock354a355a356a : Bool
 deriving Repr,ToJson,FromJson
structure RecaptureProperty where
 deemed1245 : Bool
 depreciationAllowed : Nat
 rule1245b3 : Bool
 deriving Repr,ToJson,DecidableEq
def creditorTreatment (x : Creditor) : Option RecaptureProperty :=
 if x.partnershipAnalogRequiresRegulatoryInquiry then none else
 if x.claimSatisfiedWithStockOfDebtorSuccessorOr368Controller && x.stockOrDerivedBasisProperty then
  let debit:= (x.allowedBadDebt166aOrB:Int)+x.allowedOrdinaryExchangeLoss+x.applicableCashBasisAdjustment
  some ⟨true,(debit-x.includedOnExchange).toNat,x.exchangeOfStock354a355a356a⟩
 else some ⟨false,0,false⟩
theorem stock_recapture (x : Creditor) (v : RecaptureProperty) :
 creditorTreatment x=some v ↔ ¬x.partnershipAnalogRequiresRegulatoryInquiry ∧
 (v.deemed1245 ↔ x.claimSatisfiedWithStockOfDebtorSuccessorOr368Controller ∧ x.stockOrDerivedBasisProperty) ∧
 (v.rule1245b3 ↔ v.deemed1245 ∧ x.exchangeOfStock354a355a356a) ∧
 (if v.deemed1245 then
   (v.depreciationAllowed:Int)=max 0 ((x.allowedBadDebt166aOrB:Int)+x.allowedOrdinaryExchangeLoss-
       x.includedOnExchange+x.applicableCashBasisAdjustment)
 else v.depreciationAllowed=0) := by
 cases v
 simp [creditorTreatment]; grind
def writeOff : Creditor := ⟨true,true,false,2300,300,400,0,true⟩
end TaxLaw.ExclusionLaw
