import TaxLaw.CheckLastDay
import TaxLaw.CheckRetirementCare

namespace TaxLaw.CheckPremiumReports
open Lean StatutoryCheck CheckRetirementCare CheckLastDay California

structure Payments where
  premiumCents : Nat
  otherChargeCents : Nat
  deriving Repr, DecidableEq, FromJson, ToJson

structure Purchaser where
  product : Coverage
  issuedPremiumStatementUnder401a39EFor2025 : Bool
  insuredIsOwner : Bool
  multipleInsured : Bool
  total : Payments
  allocableToThisInsured : Option Payments
  namedIndividualRequestedBeforeYearEnd : Bool
  timelyContactAndAsOfAmountsUnderNoticeA11 : Bool
  returnCalendar : Calendar
  deriving Repr, FromJson, ToJson

inductive Field where
  | issuerNameAndTIN | certified | ownerName | insuredAndRelationship
  | annualPremium | otherRequiredInformation | contactNameAddressPhone | paidPremiumAndCharges
  deriving Repr, DecidableEq, ToJson

inductive Early where
  | noRequest | furnishReturnAndContemporaneousIRSCopy | satisfiedUnderNoticeA11
  deriving Repr, DecidableEq, ToJson

structure Reports where
  secretaryDue : Date
  secretaryFields : List Field
  premiumsReportedCents : Nat
  individualDue : Date
  individualFields : List Field
  aggregateCents : Nat
  furnishToOwner : Bool
  separateCopyToInsured : Bool
  additionalEarlyDuty : Early
  deriving Repr, DecidableEq, ToJson

def individuals (x : Purchaser) : Calendar := {x.returnCalendar with requiredPlace := .other}
def returnDay : Date := ⟨2026,2,1⟩
def statementDay : Date := ⟨2026,1,31⟩
def applicable (x : Purchaser) := certified x.product && x.issuedPremiumStatementUnder401a39EFor2025

def paid (x : Purchaser) : Option Payments :=
  if !x.multipleInsured then some x.total
  else x.allocableToThisInsured.filter
    (fun p => p.premiumCents ≤ x.total.premiumCents && p.otherChargeCents ≤ x.total.otherChargeCents)

def Allocation (x : Purchaser) (p : Payments) : Prop :=
  (¬x.multipleInsured ∧ p = x.total) ∨
  (x.multipleInsured ∧ x.allocableToThisInsured = some p ∧
    p.premiumCents ≤ x.total.premiumCents ∧ p.otherChargeCents ≤ x.total.otherChargeCents)

theorem allocation_iff (x : Purchaser) (p : Payments) : paid x = some p ↔ Allocation x p := by
  cases hm : x.multipleInsured <;> cases h : x.allocableToThisInsured <;>
    simp [paid,Allocation,hm,h,Option.filter] <;> grind

def duties (x : Purchaser) (p : Payments) (r s : Date) : Reports :=
  let early := if !x.namedIndividualRequestedBeforeYearEnd then Early.noRequest
    else if x.timelyContactAndAsOfAmountsUnderNoticeA11 then .satisfiedUnderNoticeA11
    else .furnishReturnAndContemporaneousIRSCopy
  ⟨r,[.issuerNameAndTIN,.certified,.ownerName,.insuredAndRelationship,.annualPremium,
      .otherRequiredInformation],p.premiumCents,
   s,[.contactNameAddressPhone,.paidPremiumAndCharges],p.premiumCents + x.total.otherChargeCents,
   true,!x.insuredIsOwner,early⟩

theorem early_request_preserves_annual_duties (x : Purchaser) (p : Payments) (r s : Date) :
    let d := duties x p r s
    d.secretaryDue = r ∧ d.individualDue = s ∧ d.furnishToOwner ∧
    (d.separateCopyToInsured ↔ ¬x.insuredIsOwner) ∧
    (d.additionalEarlyDuty = .furnishReturnAndContemporaneousIRSCopy ↔
      x.namedIndividualRequestedBeforeYearEnd ∧ ¬x.timelyContactAndAsOfAmountsUnderNoticeA11) := by
  simp [duties]
  grind

def reports (x : Purchaser) : Option Reports := do
  let p ← paid x
  let r ← Returns.following returnDay (closures x.returnCalendar)
  let s ← Returns.following statementDay (closures (individuals x))
  return duties x p r s

def Required (x : Purchaser) (d : Reports) : Prop :=
  ∃ p r s, Allocation x p ∧ First x.returnCalendar returnDay r ∧
    First (individuals x) statementDay s ∧ d = duties x p r s

theorem reporting (x : Purchaser) (d : Reports) : reports x = some d ↔ Required x d := by
  simp [reports,Required,← allocation_iff,← first_iff,Option.bind_eq_some_iff]
  grind

private def incomplete : Outcome Reports :=
  .needs "Check the allocated amounts for this insured and verify the working days."

def run (x : Purchaser) : Outcome Reports :=
  if !applicable x then .outside
  else if !(closures x.returnCalendar).all Date.valid then incomplete
  else match reports x with
    | none => incomplete
    | some d => if x.namedIndividualRequestedBeforeYearEnd then .special d else .ordinary d

def Law (x : Purchaser) (y : Outcome Reports) : Prop :=
  (¬applicable x ∧ y = .outside) ∨ (applicable x ∧
    let valid := (closures x.returnCalendar).all Date.valid
    (((¬valid ∨ ¬∃ d, Required x d) ∧ y = incomplete) ∨
    (valid ∧ ∃ d, Required x d ∧
      ((x.namedIndividualRequestedBeforeYearEnd ∧ y = .special d) ∨
       (¬x.namedIndividualRequestedBeforeYearEnd ∧ y = .ordinary d)))))

theorem agrees (x : Purchaser) (y : Outcome Reports) : run x = y ↔ Law x y := by
  cases h : reports x <;> cases v : (closures x.returnCalendar).all Date.valid <;>
    simp [Law,run,← reporting,h,v] <;> grind

def sample : Purchaser :=
  ⟨⟨.lifeRider101g,true,true,true⟩,true,false,true,⟨470000,4000⟩,some ⟨220000,1500⟩,
    true,false,⟨.federalOfficeOutsideDCWithinDistrict,[],[]⟩⟩

def issuer : Rule := rule Law run agrees sample

theorem both_nominal_dates_fall_on_weekend :
    (reports sample).map (fun d => (d.secretaryDue,d.individualDue,d.aggregateCents)) =
      some (Date.mk 2026 2 2,Date.mk 2026 2 2,224000) := by decide +kernel

/-- Section 6050Z(c) allocates premiums. Section (b)(2) also requires
    the charges paid under the contract or coverage of this individual. -/
theorem statement_includes_contract_charges (x : Purchaser) (d : Reports)
    (ok : reports x = some d) :
    d.aggregateCents = d.premiumsReportedCents + x.total.otherChargeCents := by
  obtain ⟨p, r, s, _, _, _, rfl⟩ := (reporting x d).1 ok
  rfl

end TaxLaw.CheckPremiumReports
