import TaxLaw.HomePayroll
namespace TaxLaw.Payroll
open Lean SourceReading

inductive PensionKind where
  | periodic (wouldWithholdAsWagesCents : Nat)
  | nonperiodic | rolloverToParticipant | directRollover
  deriving DecidableEq, Repr, ToJson, FromJson
structure Payment where
  kind : PensionKind
  cashAndOtherProperty : Nat
  employerSecurities : Nat
  cashOnlyForFractionalShares : Bool
  excludedFromGross : Nat
  nonRothIRA : Bool
  designatedSourceNotWagesChapter3TreatyOr404k : Bool
  electionsAllowedByDestination : Bool
  rightTIN : Bool
  electionPercent : Option Nat
  administratorResponsiblePlan : Bool
  payorDirected : Bool
  informationFurnished : Bool
  deriving Repr, ToJson, FromJson
structure PensionHeld where
  subjectTo3405 : Nat
  uncappedCents : Nat
  legallyAvailableCents : Nat
  withheldCents : Nat
  administratorLiable : Bool
  deriving Repr, ToJson
def designated (p : Payment) :=
  if !p.designatedSourceNotWagesChapter3TreatyOr404k then 0
  else p.cashAndOtherProperty+p.employerSecurities-(if p.nonRothIRA then 0 else p.excludedFromGross)
def usable (p : Payment) :=
  if p.employerSecurities > 0 && p.cashOnlyForFractionalShares && p.cashAndOtherProperty ≤ 200
  then 0 else 100*p.cashAndOtherProperty
def validPercent (p : Payment) (n : Nat) :=
  n ≤ 100 && p.rightTIN && match p.kind with
    | .directRollover => false
    | .periodic _ => n == 0 && p.electionsAllowedByDestination
    | .nonperiodic => p.electionsAllowedByDestination || n ≥ 10
    | .rolloverToParticipant => n ≥ 20
def completePay (p : Payment) :=
  p.excludedFromGross ≤ p.cashAndOtherProperty+p.employerSecurities &&
  !(p.electionPercent.any (fun n => !validPercent p n)) &&
  (p.kind != .rolloverToParticipant || designated p ≥ 200) &&
  (!p.nonRothIRA || (p.kind != .rolloverToParticipant && p.kind != .directRollover))
def withholding (p : Payment) : PensionHeld :=
  let gross := designated p
  let nominal := if gross == 0 then 0 else match p.kind with
    | .directRollover => 0
    | .rolloverToParticipant => gross*p.electionPercent.getD 20
    | .nonperiodic => gross*p.electionPercent.getD 10
    | .periodic n => if p.electionPercent == some 0 then 0 else n
  ⟨gross,nominal,usable p,min nominal (usable p),
    min nominal (usable p) > 0 && p.administratorResponsiblePlan && !(p.payorDirected && p.informationFurnished)⟩
def planWithheld : Article "US:3405" := ⟨direct completePay withholding⟩
def retirementPayment (p : Payment) : Except String PensionHeld :=
  if completePay p then .ok (withholding p)
  else .error "Check distribution type, $200 small rollover exception, TIN, election, taxable amount, W-4P or W-4R rules and overseas delivery."
def rolloverPayment (directPayment : Bool) : Payment :=
  ⟨if directPayment then .directRollover else .rolloverToParticipant,
    50000,0,false,0,false,true,true,true,none,true,false,false⟩
def paidStock (cash : Nat) : Payment :=
  {rolloverPayment false with
    employerSecurities := 10000,cashAndOtherProperty := cash,cashOnlyForFractionalShares := true}
theorem distribution_capped (x : Payment) :
    (withholding x).withheldCents ≤ 100*x.cashAndOtherProperty := by
  have h : usable x ≤ 100*x.cashAndOtherProperty := by unfold usable; split <;> omega
  exact Nat.le_trans (Nat.min_le_right _ _) h
theorem fractional_securities :
    (withholding (paidStock 200)).withheldCents = 0 ∧
    (withholding (paidStock 201)).withheldCents = 20100 := by decide +kernel
end TaxLaw.Payroll
