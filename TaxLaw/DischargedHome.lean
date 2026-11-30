import TaxLaw.TuitionDischarge
namespace TaxLaw.ExclusionLaw
open Lean
open Cancellation
-- Qualified acquisition debt secured on this main home, including
-- permitted refinancings. Reason excludes services for the lender
-- and reasons unrelated to home value or debtor finances.
structure Discharge where
  terms : Mortgage
  dischargeYear : Nat
  marriedSeparate : Bool
  canceledPrincipal : Nat
  deriving Repr, ToJson, FromJson
structure Foregone where
  amount : Nat
  basisDecrease : Nat
  /-- For positive relief only. Irrespective of reporting the discharge. -/
  protectedFromPenaltiesAndInterestUnder17144_5 : Bool
  deriving Repr,ToJson,DecidableEq

def residenceRelief (ca : Bool) (x : Discharge) : Option Foregone :=
 if x.canceledPrincipal>x.terms.principalBefore ||
   x.terms.acquisitionSecuredBefore>x.terms.principalBefore ||
   (!ca && x.dischargeYear<2021) then none else
 let q := qualified x.terms x.dischargeYear ca x.marriedSeparate x.canceledPrincipal
 let relieved := ca && q>0 && [2007,2009,2013].contains x.dischargeYear
 some ⟨q,min q x.terms.basisRetainedHome,relieved⟩

def LimitsHome (ca : Bool) (x : Discharge) (v : Foregone) : Prop :=
 let secured := (if ca then (if x.marriedSeparate then 400000 else 800000)
                 else if x.marriedSeparate then 375000 else 750000)
 let early := x.dischargeYear < 2009
 let limit := if ca then (if early then (if x.marriedSeparate then 125000 else 250000)
                           else if x.marriedSeparate then 250000 else 500000) else secured
 let nonqualified := max (x.terms.principalBefore - x.terms.acquisitionSecuredBefore)
                         (x.terms.principalBefore - secured)
 let dates := (ca ∧ 2007≤x.dischargeYear ∧ x.dischargeYear≤2013) ∨
              (ca=false ∧ (x.dischargeYear≤2025 ∨ x.terms.sufficientWrittenArrangementBefore2026))
 x.canceledPrincipal≤x.terms.principalBefore ∧ x.terms.acquisitionSecuredBefore≤x.terms.principalBefore ∧
 (ca ∨ 2021≤x.dischargeYear) ∧
 (if dates ∧ x.terms.home121AndFinancialReason ∧ x.terms.electInsolvencyInstead=false
  then v.amount=min (x.canceledPrincipal-nonqualified) limit else v.amount=0) ∧
 v.basisDecrease=min x.terms.basisRetainedHome v.amount ∧
 (v.protectedFromPenaltiesAndInterestUnder17144_5 ↔ ca ∧ v.amount>0 ∧
      (x.dischargeYear=2007 ∨ x.dischargeYear=2009 ∨ x.dischargeYear=2013))

theorem paid_unqualified_first (ca : Bool) (x : Discharge) (v : Foregone) :
 residenceRelief ca x=some v ↔ LimitsHome ca x v := by
 have k (a b c : Nat) : a-min b c=max (a-c) (a-b) := by omega
 cases v; cases ca <;>
  simp [residenceRelief,LimitsHome,qualified,k,Nat.min_comm] <;> grind

def principal (y : Nat) : Discharge :=
 ⟨⟨700000,690000,true,false,false,220000⟩,y,false,50000⟩
theorem final_conforming_year :
 residenceRelief true (principal 2013)=some ⟨40000,40000,true⟩ ∧
 residenceRelief true (principal 2014)=some ⟨0,0,false⟩ ∧
 residenceRelief true (principal 2025)=some ⟨0,0,false⟩ ∧
 residenceRelief false (principal 2025)=some ⟨40000,40000,false⟩ :=
 by decide +kernel
end TaxLaw.ExclusionLaw
