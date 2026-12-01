import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.StateBequests

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace EstateOfficers

inductive Office where
  | executor | administrator
  deriving Repr, ToJson, FromJson

structure Officer where
  appointedAs : Office
  qualified : Bool
  actingInCalifornia : Bool
  actingElsewhereInUS : Bool
  deriving Repr, ToJson, FromJson

inductive Possession where
  | actual | constructive
  deriving Repr, ToJson, FromJson

structure Possessed where
  kind : Possession
  includedInGrossEstate : Bool
  valueCents : Nat
  deriving Repr, ToJson, FromJson

inductive ProbateDuty where
  | none | apportionedShareOnly | chargedWithPayingEstateTax
  deriving Repr, ToJson, FromJson, DecidableEq

structure Record where
  ownAppointment : Option Officer
  othersAppointed : List Officer
  decedentPropertyInPossession : List Possessed
  probate20100To20125 : ProbateDuty
  totalAssetsSubjectToControlCents : Nat
  estateTaxAssessedCents : Nat
  alreadyPaidOrSatisfiedCents : Nat
  deriving Repr, ToJson, FromJson

def acts (federal : Bool) (o : Officer) :=
  o.qualified && (o.actingInCalifornia || (federal && o.actingElsewhereInUS))

def Qualified (f : Bool) (o : Officer) :=
  (o.actingInCalifornia ∨ (o.actingElsewhereInUS ∧ f)) ∧ o.qualified

theorem geographic_authority (f : Bool) (o : Officer) : acts f o ↔ Qualified f o := by
  simp [acts,Qualified,and_comm]

def named (f : Bool) (x : Record) := x.ownAppointment.any (acts f)
def other (f : Bool) (x : Record) := x.othersAppointed.any (acts f)
def hasProperty (f : Bool) (x : Record) :=
  x.decedentPropertyInPossession.any (fun a => f || a.includedInGrossEstate)

def Named (f : Bool) (x : Record) :=
  ∃ o, x.ownAppointment = some o ∧ Qualified f o

theorem current_office (f : Bool) (x : Record) : named f x ↔ Named f x := by
  cases h : x.ownAppointment <;> simp [named,Named,h,geographic_authority]

def represents (f : Bool) (x : Record) :=
  Legacy.representative (named f x || other f x) (named f x) (hasProperty f x)

def Executor (f : Bool) (x : Record) :=
  Named f x ∨
  ((∀ o ∈ x.othersAppointed, ¬Qualified f o) ∧
     ∃ a ∈ x.decedentPropertyInPossession, f ∨ a.includedInGrossEstate)

theorem fallback_requires_vacancy (f : Bool) (x : Record) : represents f x ↔ Executor f x := by
  have vacancy : ¬other f x ↔ ∀ o ∈ x.othersAppointed, ¬Qualified f o := by
    rw [other,List.any_eq_true]
    simp only [geographic_authority,not_exists,not_and]
  have possession : hasProperty f x ↔ ∃ a ∈ x.decedentPropertyInPossession, f ∨ a.includedInGrossEstate := by
    simp [hasProperty,List.any_eq_true]
  simp only [represents,Executor,Legacy.representative,←current_office,←vacancy,←possession]
  cases named f x <;> cases other f x <;> simp

def payOfficer (f : Bool) (x : Record) :=
  !f && x.probate20100To20125 == .chargedWithPayingEstateTax

def Responsible (f : Bool) (x : Record) :=
  Executor f x ∨ (¬f ∧ x.probate20100To20125 = .chargedWithPayingEstateTax)

structure Responsibility where
  representativeUnder2203Or13403 : Bool
  representativeUnderCalifornia1138_24c : Bool
  outstandingEstateTaxCents : Nat
  payableByThisPersonNowCents : Nat
  dutyContinuesUntilPaymentUnder13530 : Bool
  deriving Repr, ToJson, DecidableEq

def liability (f : Bool) (x : Record) : Responsibility :=
  let b := x.estateTaxAssessedCents - x.alreadyPaidOrSatisfiedCents
  let who := represents f x || payOfficer f x
  let amount := if !who then 0 else if !f then min b x.totalAssetsSubjectToControlCents
    else if named f x then b else min b (x.decedentPropertyInPossession.map Possessed.valueCents).sum
  ⟨represents f x,payOfficer f x,b,amount,!f && who && b > 0⟩

def Duty (f : Bool) (x : Record) (v : Responsibility) :=
  (v.representativeUnder2203Or13403 ↔ Executor f x) ∧
  (v.representativeUnderCalifornia1138_24c ↔ ¬f ∧ x.probate20100To20125 = .chargedWithPayingEstateTax) ∧
  v.outstandingEstateTaxCents + min x.alreadyPaidOrSatisfiedCents x.estateTaxAssessedCents = x.estateTaxAssessedCents ∧
  (¬Responsible f x → v.payableByThisPersonNowCents = 0) ∧
  (Responsible f x → (¬f → v.payableByThisPersonNowCents = min x.totalAssetsSubjectToControlCents v.outstandingEstateTaxCents) ∧
    (f → (Named f x → v.payableByThisPersonNowCents = v.outstandingEstateTaxCents) ∧
     (¬Named f x → v.payableByThisPersonNowCents =
        min (x.decedentPropertyInPossession.map Possessed.valueCents).sum v.outstandingEstateTaxCents))) ∧
  (v.dutyContinuesUntilPaymentUnder13530 ↔
     ¬f ∧ Responsible f x ∧ x.alreadyPaidOrSatisfiedCents < x.estateTaxAssessedCents)

theorem entire_or_limited (f : Bool) (x : Record) (v : Responsibility) :
    some (liability f x) = some v ↔ Duty f x v := by
  cases v
  simp only [liability,Duty,Responsible,payOfficer,←fallback_requires_vacancy,←current_office]
  cases represents f x <;> cases named f x <;> cases f <;> simp <;> grind

def localTrustee : Record :=
  ⟨none,[⟨.administrator,true,false,true⟩],[⟨.constructive,true,3500000⟩],.none,2500000,8000000,2000000⟩

def representative (f : Bool) := established "" (entire_or_limited f) localTrustee

theorem state_and_federal_appointments :
    (liability true localTrustee).payableByThisPersonNowCents = 0 ∧
    liability false localTrustee = ⟨true,false,6000000,2500000,true⟩ ∧
    (liability true {localTrustee with othersAppointed := []}).payableByThisPersonNowCents = 3500000 ∧
    (liability true {localTrustee with ownAppointment := some ⟨.executor,true,true,false⟩}).payableByThisPersonNowCents =
      6000000 := by decide +kernel

theorem apportionment_is_distinct_from_charge_to_pay :
    let q := {localTrustee with
      othersAppointed := [⟨.executor,true,true,false⟩]
      totalAssetsSubjectToControlCents := 10000
      estateTaxAssessedCents := 50000
      alreadyPaidOrSatisfiedCents := 0 }
    liability false {q with probate20100To20125 := .apportionedShareOnly} =
      ⟨false,false,50000,0,false⟩ ∧
    liability false {q with probate20100To20125 := .chargedWithPayingEstateTax} =
      ⟨false,true,50000,10000,true⟩ := by decide +kernel

end EstateOfficers
end TaxLaw.CheckCorporate
