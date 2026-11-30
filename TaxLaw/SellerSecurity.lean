import TaxLaw.TrustRestraint
import TaxLaw.QuarterlyAdvanceAndCredit
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants
deriving instance Repr, FromJson, ToJson for Assurance

inductive Collateral where
  | estimate (q : Assurance) (supplierOrWholesalerSubjectToFuelPrepayment : Bool)
  | liquidation (necessaryToRecoverUnderSection : Bool) (authorizedNotice : Service)
      (auction : Bool) (usOrCABearerBondMarketPrice : Option Nat) (proceeds owed : Nat)
  | appliedOnClosing (heldInTrustUnder6701 : Bool) (closed : Date) (subsequentlyApplied : Date) (cents : Nat)
  deriving Repr, FromJson, ToJson

inductive BondDuty where
  | inapplicable
  | mayAdjustTo (ceilingCents : Nat) (heldInTrust releaseAfterCompliance additionalTo7486 : Bool)
  | mustRelease
  | publicSale (applied returnToDepositor : Nat)
  | permittedPrivateBondSale (applied returnToDepositor : Nat)
  | depositPaidOn (date : Date) (cents : Nat)
  deriving Repr, ToJson, DecidableEq

def ceiling (fuel : Bool) (q : Assurance) :=
  if fuel then min (3*q.estimatedPeriodCents) 50000000 else (limits q).2.1

def bondLaw (k : String) : ProcedureRule Collateral BondDuty
  | .estimate q eligible => do
    let fuel := k=="6480.7"
    guard (fuel || k=="6701")
    let release := !fuel && q.allTimelyForThreeYears
    let required := q.determinedNecessary && (!fuel || eligible)
    guard (!fuel || !required || q.monthly)
    return ⟨release || required,release,.inapplicable,
         .mayAdjustTo (ceiling fuel q) (!fuel && q.heldInTrustKind) (!fuel) fuel,.mustRelease⟩
  | .liquidation needed how auction market soldFor debt => do
    let fuel := k=="6480.7"
    guard (fuel || k=="6701")
    let servedAt := if fuel then personalOrMail how else served how
    let openSale := auction || (fuel && market.any (· ≤ soldFor))
    let paid := min soldFor debt
    let returnAmount := soldFor-debt
    return ⟨needed && servedAt.any (·.valid) && openSale,!auction,.inapplicable,
       .publicSale paid returnAmount,.permittedPrivateBondSale paid returnAmount⟩
  | .appliedOnClosing held closeDay appliedAt amount => do
    guard (k=="6815" && closeDay.valid && appliedAt.valid && closeDay.stamp≤appliedAt.stamp)
    return .onlyWhen held .inapplicable (.depositPaidOn closeDay amount)

theorem distinct_security_limits (x : Assurance) :
    ceiling false x≤5000000 ∧ ceiling true x≤50000000 :=
  ⟨Nat.min_le_right _ _,Nat.min_le_right _ _⟩

def vehicleBond (comply : Bool) : Collateral :=
  .estimate ⟨true,true,true,true,22000000,comply⟩ true

def treasurySale (bid : Nat) : Collateral :=
  .liquidation true (.uspsSealedPrepaidRecordAddress ⟨2025,2,11⟩) false (some 55000) bid 30000

theorem market_floor :
  resolve (bondLaw "6480.7") (treasurySale 54999)=some .inapplicable ∧
  resolve (bondLaw "6480.7") (treasurySale 55000)=some (.permittedPrivateBondSale 30000 25000) ∧
  resolve (bondLaw "6701") (treasurySale 55000)=some .inapplicable :=
  by decide +kernel

theorem supplier_and_general_bonds (k : String) (x : Collateral) (v : BondDuty) :
    resolve (bondLaw k) x=some v ↔ permits (bondLaw k) x v :=
  prescribed_effect (bondLaw k) x v
end TaxLaw.ReturnsAndCollectionLaw
