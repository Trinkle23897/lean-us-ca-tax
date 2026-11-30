import TaxLaw.CompanyBusinessTests
import TaxLaw.ForeignCompany

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
namespace PublicParty
deriving instance Repr, ToJson, FromJson for NonDomestic.Entity
end PublicParty

inductive PublicHolder where
  | government | internationalOrganization | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive PublicInvestment where
  | domesticSecurity | financialPolicyInstrument | depositInterest | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure ForeignPublicReceipt where
  recipient : PublicHolder
  instrument : PublicInvestment
  ownedUSInvestmentOrBankDeposit : Bool
  fromUS : Bool
  amount : Nat
  commercialIncome : Bool := false
  receivesOrPays : List NonDomestic.Entity := []
  disposedInterestIn : Option NonDomestic.Entity := none
  equivalentTreatyTreatment : Bool := false
  yearStarts : Date := ⟨2025,1,1⟩
  openYearAndRelatedPartiesApplyTD10042Consistently : Bool := false
  holderCommercialStatusAttributionAndInstrumentVerifiedUnderApplicableRules : Bool
  deriving Repr, ToJson, FromJson

def allPublicParties (x : ForeignPublicReceipt) :=
  x.receivesOrPays ++ x.disposedInterestIn.toList
def publicReady (x : ForeignPublicReceipt) :=
  x.yearStarts.valid2025 && x.holderCommercialStatusAttributionAndInstrumentVerifiedUnderApplicableRules &&
    (allPublicParties x).all (fun p => p.governmentMaxVoteOrValueBP ≤ 10000 &&
      (!p.commercialUnitedStates || p.commercialAnyCountry))
def usesFinal892 (x : ForeignPublicReceipt) :=
  x.yearStarts.stamp ≥ 20251215 || x.openYearAndRelatedPartiesApplyTD10042Consistently
def publicExemption (x : ForeignPublicReceipt) : Option Nat := do
  guard (publicReady x)
  let kind := x.ownedUSInvestmentOrBankDeposit && x.instrument != .other
  let source : NonDomestic.Sovereign :=
    match x.recipient with
    | .government => .foreignGovernment kind x.commercialIncome (allPublicParties x)
    | .internationalOrganization =>
      .internationalOrganization (x.fromUS || (kind && x.instrument != .financialPolicyInstrument))
    | .other => .other
  return if NonDomestic.exempt source then x.amount else 0
def publicInvestmentRows (x : ForeignPublicReceipt) : List Finding :=
  let state := x.recipient == .government
  let covered := state && x.ownedUSInvestmentOrBankDeposit
  let entities := allPublicParties x
  let disqualifies := x.commercialIncome || entities.any NonDomestic.controlled
  let note := fun b => instructionIf (publicReady x && b)
  let receipt := fun b => amountIf (publicReady x && b) x.amount
  [receipt state ++ reviewIf (!publicReady x) "Verify the government, commercial and control tests under the applicable version of the regulations.",
   receipt (covered && (x.instrument == .domesticSecurity || x.instrument == .financialPolicyInstrument)),
   receipt (covered && x.instrument == .domesticSecurity),
   receipt (covered && x.instrument == .financialPolicyInstrument),
   receipt (covered && x.instrument == .depositInterest),
   amountIf (publicReady x && state) ((publicExemption x).getD 0),
   note (state && disqualifies) "Commercial exclusion from the government exemption.",
   receipt (state && x.commercialIncome),
   receipt (state && x.receivesOrPays.any NonDomestic.controlled),
   receipt (state && x.disposedInterestIn.any NonDomestic.controlled),
   countIf (publicReady x && state) (entities.filter NonDomestic.controlled).length,
   note (state && entities.any (·.governmentMaxVoteOrValueBP ≥ 5000)) "At least half by direct or indirect vote or value.",
   note (state && entities.any (·.otherInterestGivingEffectiveControl)) "Other interest confers effective control.",
   note (state && entities.any (fun p => p.centralBankOfIssue && !p.commercialUnitedStates)) "Issuing bank outside the U.S. commercial activity test.",
   note state "Corporate resident of its country." ++
     note (state && x.equivalentTreatyTreatment) "Same treatment for treaty obligations.",
   amountIf (publicReady x && x.recipient == .internationalOrganization) ((publicExemption x).getD 0),
   note state (if usesFinal892 x then "Apply the December 2025 final rules." else "Apply the earlier regulations for this year.")]
def publicCaliforniaRows (x : ForeignPublicReceipt) : List Finding :=
  [optionalAmount (publicExemption x) ++ reviewIf (!publicReady x) "Confirm independent California conformity and qualifying source."]
def publicPayment (vote : Nat) (bank tradingUS : Bool) : ForeignPublicReceipt :=
  {recipient := .government, instrument := .domesticSecurity, ownedUSInvestmentOrBankDeposit := true,
   fromUS := true, amount := 50000, receivesOrPays := [⟨true,tradingUS,bank,vote,false⟩],
   holderCommercialStatusAttributionAndInstrumentVerifiedUnderApplicableRules := true}
theorem issuing_bank_and_half_control :
    publicExemption (publicPayment 4999 false false) = some 50000 ∧
    publicExemption (publicPayment 5000 false false) = some 0 ∧
    publicExemption (publicPayment 5000 true false) = some 50000 ∧
    publicExemption (publicPayment 5000 true true) = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
