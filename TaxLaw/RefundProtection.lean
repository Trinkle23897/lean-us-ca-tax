import TaxLaw.EarnedOtherYears
import TaxLaw.Procedure
namespace TaxLaw.FilingCredit
open Lean
open California (Date)

inductive CreditCA where | earned | young | foster
  deriving Repr, FromJson, ToJson, DecidableEq

-- §§17052(f), 17052.1(e), 17052.2(f). Apply a jointly allowed
-- total once. When used sequentially, "liability" and "other"
-- always mean balances not consumed by an earlier credit.
structure Distribution where
  usedForNetTax : Nat
  otherOffset : Nat
  refundFromTaxReliefAndRefundAccount : Nat
  deriving Repr, DecidableEq, ToJson

def distribute (credit liability other : Nat) : Distribution :=
  ⟨min credit liability, min (credit-liability) other, credit-liability-other⟩

theorem offset_order (credit liability other : Nat) :
    let r := distribute credit liability other
    r.usedForNetTax + r.otherOffset + r.refundFromTaxReliefAndRefundAccount = credit ∧
      (0 < r.otherOffset → r.usedForNetTax = liability) ∧
      (0 < r.refundFromTaxReliefAndRefundAccount ↔ liability+other < credit) ∧
      (0 < r.refundFromTaxReliefAndRefundAccount → r.otherOffset = other) := by
  dsimp [distribute]; omega

-- §32(l) and the longer exclusion under §6409. A negative result
-- means that THESE provisions supply no exclusion at that date.
inductive Program where
  | housing1937 | titleVHousing1949 | hud1965Section101
  | nationalHousing221d3or235or236 | foodNutrition2008 | unlisted
  deriving Repr, FromJson, ToJson, DecidableEq

structure RefundFacts where
  madeToIndividualUnderTitle26 : Bool
  isRefund32ToIndividualOrSpouse : Bool
  assistanceIsFederalOrPartlyFederallyFunded : Bool
  program : Program
  received : Date
  asOf : Date
  deriving Repr, ToJson, FromJson

def monthIndex (d : Date) := 12*d.year + d.month
def firstTwoMonths (r : Date) (d : Date) :=
  d.stamp ≥ r.stamp && monthIndex d ≤ monthIndex r+1
def twelveMonths (r : Date) (d : Date) :=
  d.stamp ≥ r.stamp && d.stamp < (Procedure.months r 12).stamp

structure Protection where
  excludeFromIncome : Bool
  excludeFromResources : Bool
  deriving DecidableEq, ToJson, Repr

def title26 (x : RefundFacts) : Protection :=
  let s := x.isRefund32ToIndividualOrSpouse && x.program != .unlisted
  let g := x.madeToIndividualUnderTitle26 && x.assistanceIsFederalOrPartlyFederallyFunded
  ⟨s || g,(s && firstTwoMonths x.received x.asOf) || (g && twelveMonths x.received x.asOf)⟩

theorem both_periods (x : RefundFacts) :
    (title26 x).excludeFromResources = true ↔
      (x.isRefund32ToIndividualOrSpouse ∧ x.program ≠ .unlisted ∧ firstTwoMonths x.received x.asOf) ∨
      (x.madeToIndividualUnderTitle26 ∧ x.assistanceIsFederalOrPartlyFederallyFunded ∧
        twelveMonths x.received x.asOf) := by simp [title26,and_assoc]

/-- A WIC division 9 program uses the result that the SAME program
    would reach for a federal earned refund. An additional FYTC rule
    for other state/local programs is expressly approval-dependent. -/
structure StateProgram where
  welfareDivision9 : Bool
  otherStateOrLocal : Bool
  federalConflict : Bool
  allNecessaryFederalWaiversGranted : Bool
  deriving ToJson, Repr, FromJson

def caProtection (credit : CreditCA) (p : StateProgram) (r today : Date)
    (federalEarnedTreatment : Protection) : Option Protection :=
  if p.welfareDivision9 then some federalEarnedTreatment
  else if credit == .foster && p.otherStateOrLocal && !p.federalConflict &&
      p.allNecessaryFederalWaiversGranted then some ⟨true,twelveMonths r today⟩
  else none

theorem welfare_reference (c : CreditCA) (s : StateProgram) (r d : Date) (u : Protection)
    (h : s.welfareDivision9) : caProtection c s r d u = some u := by simp [caProtection,h]

theorem foster_extension (c : CreditCA) (s : StateProgram) (r d : Date) (u : Protection)
    (h : s.welfareDivision9 = false) :
    caProtection c s r d u = some ⟨true,twelveMonths r d⟩ ↔
      c = .foster ∧ s.otherStateOrLocal ∧ ¬s.federalConflict ∧ s.allNecessaryFederalWaiversGranted := by
  simp [caProtection,h,and_assoc]

structure CreditRefund where
  credit : CreditCA
  allowed : Nat
  taxDue : Nat
  otherDue : Nat
  sameProgramForEquivalentFederalEIC : RefundFacts
  stateProgram : StateProgram
  deriving Repr, FromJson, ToJson

structure Disposition where
  allocated : Distribution
  federalRefundInThisProgram : Protection
  protectionForActualCARefund : Option Protection
  deriving Repr, ToJson, DecidableEq

def disposition (x : CreditRefund) : Except String Disposition := do
  let f := x.sameProgramForEquivalentFederalEIC
  if !f.madeToIndividualUnderTitle26 || !f.isRefund32ToIndividualOrSpouse ||
      !f.received.valid || !f.asOf.valid || f.asOf.stamp < f.received.stamp then
    throw "Verify the assistance program, hypothetical federal EIC refund and actual dates"
  let a := distribute x.allowed x.taxDue x.otherDue
  let u := title26 f
  let protection := if a.refundFromTaxReliefAndRefundAccount == 0 then none
    else caProtection x.credit x.stateProgram f.received f.asOf u
  return ⟨a,u,protection⟩

def excludedRefund (day : Nat) (approval : Bool) : CreditRefund :=
  ⟨.foster,1189,58,30,⟨true,true,false,.unlisted,⟨2026,4,8⟩,⟨2027,4,day⟩⟩,⟨false,true,false,approval⟩⟩

theorem approval_and_expiry :
    ((disposition (excludedRefund 7 true)).toOption.map (·.protectionForActualCARefund)) = some (some ⟨true,true⟩) ∧
    ((disposition (excludedRefund 8 true)).toOption.map (·.protectionForActualCARefund)) = some (some ⟨true,false⟩) ∧
    ((disposition (excludedRefund 7 false)).toOption.map (·.protectionForActualCARefund)) = some none := by decide +kernel
end TaxLaw.FilingCredit
