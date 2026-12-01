import TaxLaw.CheckAlternatives
import TaxLaw.StraddlingRates

namespace TaxLaw.CheckFederalJulyClaims
open Lean StatutoryCheck
open California (Date)

structure Claim where
  original : Date
  deemedFiled : Date
  claimed : Date
  action : Date
  deriving Repr, ToJson, FromJson

structure Review where
  barredCreditOrRefund : Bool
  assessmentWindowStarts : Nat
  minimumYears : Nat
  extendsImproperWageDeductionWindowOnAssessment : Bool
  deriving DecidableEq, Repr, ToJson

def dates (x : Claim) :=
  x.action.valid && x.action.year == 2025 && x.original.valid &&
    x.deemedFiled.valid && x.claimed.valid && x.claimed.stamp ≤ x.action.stamp

def retention (x : Claim) : Outcome Review :=
  let base := max x.original.stamp x.deemedFiled.stamp
  if !dates x then .needs "2025 action and filing dates"
  else if x.action.stamp > 20250704 then
    .special ⟨decide (x.claimed.stamp > 20240131), max base x.claimed.stamp,6,true⟩
  else .ordinary ⟨false,base,5,false⟩

def retentionLaw (x : Claim) (y : Outcome Review) :=
  if dates x then
    if x.action.stamp ≤ 20250704 then y = .ordinary ⟨false,max x.deemedFiled.stamp x.original.stamp,5,false⟩
    else y = .special ⟨decide (¬x.claimed.stamp ≤ 20240131),
      max x.claimed.stamp (max x.deemedFiled.stamp x.original.stamp),6,true⟩
  else y = .needs "2025 action and filing dates"

theorem retention_agrees (x : Claim) (y : Outcome Review) :
    retention x = y ↔ retentionLaw x y := by
  simp [retention,retentionLaw,Nat.max_comm]; grind

def filing : Claim := ⟨⟨2021,11,1⟩,⟨2022,4,15⟩,⟨2024,2,1⟩,⟨2025,7,5⟩⟩
def erc := rule retentionLaw retention retention_agrees filing

structure Refund where
  claimed : Date
  incomeElseEmployment : Bool
  requestedDollars : Nat
  allowableDollars : Nat
  otherPartIIPenaltyDollars : Nat
  section6662b6DollarsAfterOverlap : Nat
  reasonableCauseDollarsAfterOverlapAnd6662b6 : Nat
  deriving Repr, ToJson, FromJson

def portion (x : Refund) := x.requestedDollars - x.allowableDollars
def accounted (x : Refund) := x.otherPartIIPenaltyDollars + x.section6662b6DollarsAfterOverlap +
  x.reasonableCauseDollarsAfterOverlapAnd6662b6

def erroneous (x : Refund) : Outcome (Nat × Nat) :=
  if !x.claimed.valid || x.claimed.year != 2025 then .needs "2025 claim date"
  else if !x.incomeElseEmployment && x.claimed.stamp ≤ 20250704 then .outside
  else if accounted x > portion x then .needs "Disjoint amounts of excess"
  else
    let v := portion x - x.otherPartIIPenaltyDollars - x.reasonableCauseDollarsAfterOverlapAnd6662b6
    .ordinary (v,20*v)

def refundLaw (x : Refund) (y : Outcome (Nat × Nat)) :=
  if x.claimed.valid ∧ x.claimed.year = 2025 then
    if x.incomeElseEmployment ∨ x.claimed.stamp ≥ 20250705 then
      if accounted x ≤ portion x then
        let v := x.section6662b6DollarsAfterOverlap + (portion x - accounted x)
        y = .ordinary (v,v*20)
      else y = .needs "Disjoint amounts of excess"
    else y = .outside
  else y = .needs "2025 claim date"

theorem refund_agrees (x : Refund) (y : Outcome (Nat × Nat)) : erroneous x = y ↔ refundLaw x y := by
  simp [erroneous,refundLaw,accounted]; grind

def unmerited := rule refundLaw erroneous refund_agrees ⟨⟨2025,7,5⟩,false,1500,500,200,120,680⟩

theorem new_claim_cutoff :
    retention filing = .special ⟨true,20240201,6,true⟩ ∧
    retention {filing with claimed := ⟨2024,1,31⟩} = .special ⟨false,20240131,6,true⟩ ∧
    retention {filing with action := ⟨2025,7,4⟩} = .ordinary ⟨false,20220415,5,false⟩ ∧
    erroneous ⟨⟨2025,7,5⟩,false,1500,500,200,120,680⟩ = .ordinary (120,2400) := by decide +kernel

inductive Benefit
  | stateOnly | federalCivilian | exService | extended | temporaryFederal
  | federalWeeklyIncrease | secretaryDesignated
  deriving Repr, ToJson, FromJson, DecidableEq

structure Week where
  begins : Date
  program : Benefit
  baseWages : Nat
  ineligibleAmountsPaid : Nat
  deriving Repr, ToJson, FromJson

structure Restrictions where
  federalPaymentAndAdministrationBarred : Bool
  requireCertificationAndAvailableVerification : Bool
  amountRequiredRepaid : Nat
  deriving Repr, ToJson, DecidableEq

def benefits (x : Week) : Outcome Restrictions :=
  if !x.begins.valid || x.begins.year != 2025 then .needs "Week in 2025"
  else if x.program == .stateOnly || x.begins.stamp < 20250704 then .outside
  else .ordinary ⟨decide (1000000 ≤ x.baseWages), true, x.ineligibleAmountsPaid⟩

def benefitsLaw (x : Week) (y : Outcome Restrictions) :=
  if x.begins.valid ∧ x.begins.year = 2025 then
    if x.begins.stamp > 20250703 ∧ x.program ≠ .stateOnly then
      if x.baseWages < 1000000 then y = .ordinary ⟨false,true,x.ineligibleAmountsPaid⟩
      else y = .ordinary ⟨true,true,x.ineligibleAmountsPaid⟩
    else y = .outside
  else y = .needs "Week in 2025"

theorem benefits_agree (x : Week) (y : Outcome Restrictions) : benefits x = y ↔ benefitsLaw x y := by
  by_cases w : 1000000 ≤ x.baseWages <;> simp [benefits,benefitsLaw,w] <;> grind

def unemployment := rule benefitsLaw benefits benefits_agree ⟨⟨2025,7,6⟩,.extended,1000000,360⟩

end TaxLaw.CheckFederalJulyClaims
