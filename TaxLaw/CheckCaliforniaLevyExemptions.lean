import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

structure LevyExemption where
  debtAccount : Account
  rtcPart : String
  ccpPart : Nat
  ccpTitle : Nat
  ccpDivision : Nat
  ccpChapter : Nat
  enforcingByLevy : Bool
  /-- CPI readings use the same scale and base. -/
  indexUsedAtPreviousAdjustment : Nat
  currentCaliforniaCPI : Nat
  deriving Repr, ToJson, FromJson

structure CPIAdjustment where
  mustAdjust : Bool
  proportionalFactorIfTriggered : Nat × Nat
  deriving Repr, DecidableEq, ToJson

def exemptionRun (p : Account) (x : LevyExemption) : Outcome CPIAdjustment :=
  let code := x.ccpPart == 2 && x.ccpTitle == 9 && x.ccpDivision == 2 && x.ccpChapter == 4
  let debt := p == x.debtAccount && (p != .income || x.rtcPart == "10" || x.rtcPart == "11")
  let old := x.indexUsedAtPreviousAdjustment
  let now := x.currentCaliforniaCPI
  let change := 100*now > 105*old
  recordWhen (code && debt && x.enforcingByLevy) (old > 0 && now > 0)
    "California CPI at the previous adjustment and currently"
    ⟨change,if change then (now,old) else (1,1)⟩

def exemptionLaw (p : Account) (x : LevyExemption) : Outcome CPIAdjustment → Prop :=
  let basis := x.indexUsedAtPreviousAdjustment
  let current := x.currentCaliforniaCPI
  recordLaw (x.enforcingByLevy ∧ x.debtAccount = p ∧ (p = .income → x.rtcPart ∈ ["10","11"]) ∧
    x.ccpChapter = 4 ∧ x.ccpDivision = 2 ∧ x.ccpTitle = 9 ∧ x.ccpPart = 2)
    (basis ≠ 0 ∧ current ≠ 0) "California CPI at the previous adjustment and currently" fun r =>
      (r.mustAdjust ↔ 20*(current-basis) > basis) ∧
      (r.mustAdjust → r.proportionalFactorIfTriggered = (current,basis)) ∧
      (¬r.mustAdjust → r.proportionalFactorIfTriggered = (1,1))

theorem levyExemption_agrees (p : Account) (x : LevyExemption) (y : Outcome CPIAdjustment) :
    exemptionRun p x = y ↔ exemptionLaw p x y := by
  apply record_agrees
  · simp; grind
  · simp; omega
  · rintro ⟨a,r⟩
    rw [CPIAdjustment.mk.injEq,bool_equivalence _ a]
    simp; grind

def exemptionIndex (p : Account) : Rule :=
  rule (exemptionLaw p) (exemptionRun p) (levyExemption_agrees p)
    ⟨p,if p == .income then "10" else "",2,9,2,4,true,300000,315001⟩

theorem strict_five_percent :
    exemptionRun .income ⟨.income,"10",2,9,2,4,true,300000,315000⟩ = .ordinary ⟨false,(1,1)⟩ ∧
    exemptionRun .income ⟨.income,"11",2,9,2,4,true,300000,315001⟩ = .ordinary ⟨true,(315001,300000)⟩ ∧
    exemptionRun .income ⟨.income,"10.2",2,9,2,4,true,300000,315001⟩ = .outside := by decide +kernel

structure LevyFindings where
  account : Account
  propertyLevied : Bool
  alreadySold : Bool
  saleProceedsCents : Nat
  agencyFoundJeopardy : Bool
  agencyFoundLevyContraryToLaw : Bool
  installmentAgreementSection : Option String
  agreementDebtID : Nat
  levyDebtID : Nat
  agencyFoundAgreementInCompliance : Bool
  agreementsAllowingThisLevy : List String
  agencyFoundReturnFacilitatesCollection : Bool
  agencyFoundReturnInBestInterestOfState : Bool
  agencyFoundReturnInBestInterestOfTaxpayer : Bool
  deriving Repr, ToJson, FromJson

structure Restitution where
  mustReturnProperty : Bool
  mustReturnSaleProceedsCents : Nat
  subjectToChargesSection : Option String
  deriving Repr, DecidableEq, ToJson

def correctionBasis (agreement : String) (x : LevyFindings) : Bool :=
  x.agencyFoundLevyContraryToLaw ||
    (x.installmentAgreementSection == some agreement && x.agreementDebtID == x.levyDebtID &&
     x.agencyFoundAgreementInCompliance && x.agreementsAllowingThisLevy.isEmpty)

def legallyCompelled (agreement : String) (x : LevyFindings) : Prop :=
  x.agencyFoundLevyContraryToLaw ∨ (x.agreementsAllowingThisLevy = [] ∧
    x.agencyFoundAgreementInCompliance ∧ x.levyDebtID = x.agreementDebtID ∧
    x.installmentAgreementSection = some agreement)

theorem correctionBasis_agrees (agreement : String) (x : LevyFindings) :
    correctionBasis agreement x = true ↔ legallyCompelled agreement x := by
  simp [correctionBasis,legallyCompelled]; grind

def propertyReturnRun (p : Account) (a : String) (bank : Option String) (x : LevyFindings) :
    Outcome Restitution :=
  let correction := correctionBasis a x
  let shouldReturn := correction || x.agencyFoundReturnFacilitatesCollection ||
    (x.agencyFoundReturnInBestInterestOfState && x.agencyFoundReturnInBestInterestOfTaxpayer)
  ordinaryWhen (p == x.account && x.propertyLevied && !x.agencyFoundJeopardy && shouldReturn)
    ⟨!x.alreadySold,if x.alreadySold then x.saleProceedsCents else 0,if correction then bank else none⟩

def propertyReturnLaw (p : Account) (a : String) (bank : Option String) (x : LevyFindings) :
    Outcome Restitution → Prop :=
  effectLaw (x.account = p ∧ ¬x.agencyFoundJeopardy ∧ x.propertyLevied ∧
    ((x.agencyFoundReturnInBestInterestOfTaxpayer ∧ x.agencyFoundReturnInBestInterestOfState) ∨
      legallyCompelled a x ∨ x.agencyFoundReturnFacilitatesCollection)) fun r =>
    (x.alreadySold → ¬r.mustReturnProperty ∧ r.mustReturnSaleProceedsCents = x.saleProceedsCents) ∧
    (¬x.alreadySold → r.mustReturnProperty ∧ r.mustReturnSaleProceedsCents = 0) ∧
    (legallyCompelled a x → r.subjectToChargesSection = bank) ∧
    (¬legallyCompelled a x → r.subjectToChargesSection = none)

theorem propertyReturn_agrees (p : Account) (a : String) (bank : Option String) (x : LevyFindings)
    (y : Outcome Restitution) : propertyReturnRun p a bank x = y ↔ propertyReturnLaw p a bank x y := by
  apply effect_agrees
  · simp [correctionBasis_agrees]; grind
  · rintro ⟨b,n,s⟩
    simp only [Restitution.mk.injEq,← correctionBasis_agrees]
    cases x.alreadySold <;> simp <;> grind

def levyForInstallment (p : Account) (a : String) : LevyFindings :=
  ⟨p,true,true,32000,false,false,some a,2,2,true,[],false,false,false⟩

def returnLevy (p : Account) (a : String) (charges : Option String) : Rule :=
  rule (propertyReturnLaw p a charges) (propertyReturnRun p a charges)
    (propertyReturn_agrees p a charges) (levyForInstallment p a)

theorem agreement_and_other_permission :
    let x := levyForInstallment .sales "6832"
    propertyReturnRun .sales "6832" (some "7096") x = .ordinary ⟨false,32000,some "7096"⟩ ∧
    propertyReturnRun .sales "6832" (some "7096") {x with agreementsAllowingThisLevy := ["another"]} =
      .outside ∧
    propertyReturnRun .sales "6832" (some "7096")
      {x with agreementDebtID := 3, agencyFoundReturnFacilitatesCollection := true} =
        .ordinary ⟨false,32000,none⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
