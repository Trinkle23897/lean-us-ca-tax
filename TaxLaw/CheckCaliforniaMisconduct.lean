import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Findings connected to one part of the deficiency, or to the failure
    to file. Intent to evade this tax also evades the law imposing it. -/
structure Fault where
  negligentOrNeglectful : Bool
  intentionalDisregardOfPartOrAuthorizedRules : Bool
  fraud : Bool
  intentToDefraud : Bool
  intentToEvadeTax : Bool
  otherIntentToEvadePartOrRules : Bool
  deriving Repr, ToJson, FromJson

inductive DeficiencyPenalty where
  | careless | fraudulent | fraudulentTax | proposed12423 | proposed12422 | insurerFraud
  deriving Repr, DecidableEq

def culpable (k : DeficiencyPenalty) (f : Fault) : Bool :=
  match k with
  | .careless => f.negligentOrNeglectful || f.intentionalDisregardOfPartOrAuthorizedRules
  | .fraudulent => f.fraud || f.intentToEvadeTax || f.otherIntentToEvadePartOrRules
  | .fraudulentTax => f.fraud || f.intentToEvadeTax
  | .proposed12423 => true
  | .proposed12422 => !f.intentToDefraud && !f.fraud &&
      (f.negligentOrNeglectful || f.intentionalDisregardOfPartOrAuthorizedRules)
  | .insurerFraud => f.fraud

def faultRequired (k : DeficiencyPenalty) (f : Fault) : Prop :=
  match k with
  | .careless => f.intentionalDisregardOfPartOrAuthorizedRules ∨ f.negligentOrNeglectful
  | .fraudulent => f.otherIntentToEvadePartOrRules ∨ f.intentToEvadeTax ∨ f.fraud
  | .fraudulentTax => f.intentToEvadeTax ∨ f.fraud
  | .proposed12423 => True
  | .proposed12422 => (f.intentionalDisregardOfPartOrAuthorizedRules ∨ f.negligentOrNeglectful) ∧
      ¬(f.fraud ∨ f.intentToDefraud)
  | .insurerFraud => f.fraud

theorem fault_agrees (k : DeficiencyPenalty) (f : Fault) :
    culpable k f = true ↔ faultRequired k f := by cases k <;> simp [culpable,faultRequired] <;> grind

structure DeficiencyNotice where
  account : Account
  determinationOrAssessmentMade : Bool
  commissionerProposalSection : Option Nat
  deficiencyComponentsCents : List (Nat × Fault)
  firstSalesAudit : Bool
  evidenceExcludesGoodFaithReasonableReportingBelief : Bool
  deriving Repr, ToJson, FromJson

structure PenaltyAmount where
  /-- The exact statutory amount before currency rounding or separate relief. -/
  hundredthsOfCent : Nat
  expresslyCumulative : Bool
  regulation1703GenerallyOmitOnFirstAudit : Bool
  deriving Repr, DecidableEq, ToJson

def misconductRun (p : Account) (k : DeficiencyPenalty) (x : DeficiencyNotice) : Outcome PenaltyAmount :=
  let proposal := (k != .proposed12422 || x.commissionerProposalSection == some 12422) &&
    (k != .proposed12423 || x.commissionerProposalSection == some 12423)
  let fault := k == .proposed12423 || x.deficiencyComponentsCents.any (fun (n,f) => n > 0 && culpable k f)
  let base := (x.deficiencyComponentsCents.map Prod.fst).sum
  let ten := k == .careless || k == .proposed12423 || k == .proposed12422
  ordinaryWhen (x.account == p && x.determinationOrAssessmentMade && proposal && fault)
    ⟨if ten then 10*base else 25*base, k == .insurerFraud,
      p == .sales && k == .careless && x.firstSalesAudit && !x.evidenceExcludesGoodFaithReasonableReportingBelief⟩

def misconductLaw (p : Account) (k : DeficiencyPenalty) (x : DeficiencyNotice) : Outcome PenaltyAmount → Prop :=
  effectLaw (x.determinationOrAssessmentMade ∧ p = x.account ∧
    (k = .proposed12422 → x.commissionerProposalSection = some 12422) ∧
    (k = .proposed12423 → x.commissionerProposalSection = some 12423) ∧
    (k ≠ .proposed12423 → ∃ t ∈ x.deficiencyComponentsCents, faultRequired k t.2 ∧ t.1 ≠ 0)) fun a =>
    (if k ∈ [DeficiencyPenalty.fraudulent,.fraudulentTax,.insurerFraud] then
      4*a.hundredthsOfCent = 100*(x.deficiencyComponentsCents.map Prod.fst).sum
    else 10*a.hundredthsOfCent = 100*(x.deficiencyComponentsCents.map Prod.fst).sum) ∧
    (a.expresslyCumulative ↔ k = .insurerFraud) ∧
    (a.regulation1703GenerallyOmitOnFirstAudit ↔ ¬x.evidenceExcludesGoodFaithReasonableReportingBelief ∧
       x.firstSalesAudit ∧ k = .careless ∧ p = .sales)

theorem misconduct_agrees (p : Account) (k : DeficiencyPenalty) (x : DeficiencyNotice) (y : Outcome PenaltyAmount) :
    misconductRun p k x = y ↔ misconductLaw p k x y := by
  apply effect_agrees
  · simp [List.any_eq_true,fault_agrees]; grind
  · rintro ⟨a,b,c⟩
    rw [PenaltyAmount.mk.injEq,bool_equivalence _ b,bool_equivalence _ c]
    cases k <;> simp <;> grind

def noFault : Fault := ⟨false,false,false,false,false,false⟩

def deficiencyExample (p : Account) (k : DeficiencyPenalty) : DeficiencyNotice :=
  let proposal := if k == .proposed12423 then some 12423 else if p == .insurance then some 12422 else none
  let fault := if k == .careless || k == .proposed12422 then {noFault with negligentOrNeglectful := true}
    else {noFault with fraud := true, intentToDefraud := true}
  ⟨p,true,proposal,[(1,fault),(9999,noFault)],false,false⟩

def misconduct (p : Account) (k : DeficiencyPenalty) : Rule :=
  rule (misconductLaw p k) (misconductRun p k) (misconduct_agrees p k) (deficiencyExample p k)

inductive OmissionParty where
  | supplier | user | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FilingStatus where
  | filed | notRequired | failed | neglectedOrRefused
  deriving Repr, DecidableEq, ToJson, FromJson

structure OmittedFiling where
  account : Account
  party : OmissionParty
  requiredReturnOrReport : FilingStatus
  cause : Fault
  assessedTaxOrFeeCents : Nat
  otherNonPenaltyAmountRequiredCents : Nat
  deriving Repr, ToJson, FromJson

structure NonfilingAddition where
  additionalHundredthsOfCent : Nat
  cumulativeWithBasePenaltyUnderRTC : Nat
  deriving Repr, DecidableEq, ToJson

def nonfilingRun (p : Account) (n : Nat) (x : OmittedFiling) : Outcome NonfilingAddition :=
  let fuel := p == .motorFuel || p == .diesel
  let omitted := x.requiredReturnOrReport == .neglectedOrRefused || (!fuel && x.requiredReturnOrReport == .failed)
  let party := (p != .motorFuel || x.party == .supplier) && (p != .useFuel || x.party == .user)
  let kind := if fuel || p == .cigarettes || p == .useFuel then .fraudulentTax else DeficiencyPenalty.fraudulent
  let base := x.assessedTaxOrFeeCents + (if fuel then 0 else x.otherNonPenaltyAmountRequiredCents)
  ordinaryWhen (p == x.account && omitted && party && culpable kind x.cause) ⟨25*base,n⟩

def nonfilingLaw (p : Account) (n : Nat) (x : OmittedFiling) : Outcome NonfilingAddition → Prop :=
  let supplierFuel := p = .diesel ∨ p = .motorFuel
  effectLaw (x.account = p ∧ (p = .useFuel → x.party = .user) ∧ (p = .motorFuel → x.party = .supplier) ∧
    (x.requiredReturnOrReport = .neglectedOrRefused ∨ (x.requiredReturnOrReport = .failed ∧ ¬supplierFuel)) ∧
    (x.cause.fraud ∨ x.cause.intentToEvadeTax ∨
      (x.cause.otherIntentToEvadePartOrRules ∧ ¬supplierFuel ∧ p ≠ .useFuel ∧ p ≠ .cigarettes))) fun a =>
    a.cumulativeWithBasePenaltyUnderRTC = n ∧
    4*a.additionalHundredthsOfCent = (if supplierFuel then 100*x.assessedTaxOrFeeCents
      else 100*(x.assessedTaxOrFeeCents+x.otherNonPenaltyAmountRequiredCents))

theorem nonfiling_agrees (p : Account) (n : Nat) (x : OmittedFiling) (y : Outcome NonfilingAddition) :
    nonfilingRun p n x = y ↔ nonfilingLaw p n x y := by
  apply effect_agrees
  · simp [culpable]; grind
  · rintro ⟨a,b⟩; simp; grind

def nonfiling (p : Account) (n : Nat) : Rule :=
  let party := if p == .motorFuel then .supplier else if p == .useFuel then .user else OmissionParty.other
  rule (nonfilingLaw p n) (nonfilingRun p n) (nonfiling_agrees p n)
    ⟨p,party,.neglectedOrRefused,{noFault with fraud := true, intentToDefraud := true},10001,0⟩

theorem one_cent_can_trigger_whole_base :
    misconductRun .insurance .insurerFraud (deficiencyExample .insurance .insurerFraud) =
      .ordinary ⟨250000,true,false⟩ ∧
    misconductRun .sales .careless {deficiencyExample .sales .careless with firstSalesAudit := true} =
      .ordinary ⟨100000,false,true⟩ ∧
    misconductRun .insurance .proposed12422 (deficiencyExample .insurance .proposed12423) = .outside ∧
    nonfilingRun .diesel 60301 ⟨.diesel,.other,.neglectedOrRefused,{noFault with intentToEvadeTax := true},99,99⟩ =
      .ordinary ⟨2475,60301⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
