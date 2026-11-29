import TaxLaw.ResidentTrustCredits
namespace TaxLaw.MembersLaw
open Lean
open StateOwner
open California (Date)
open California.Enterprise (llcFee)

def answerFirm (requiredForm : Option Form) (q : Business) :=
  (requiredForm.getD q.kind = q.kind) && (computeCharges q).toOption.isSome

def accountFirm (requiredForm : Option Form) (q : Business) :=
  if answerFirm requiredForm q then some (charged q) else none

def Privilege (q : Business) :=
   (q.registeredAnyDay ∨ q.active ∧ (q.kind = .llc ∨ q.filingRequired)) ∧
    (¬q.active → 15 ≤ civilDay q.ends - civilDay q.starts ∧ ¬q.closing.any finished) ∧
    (q.kind = .llc → ¬q.acceptedFirstYearShortCancellation ∧
      ¬q.service.any (fun a => deployed a (ownIncome q)))

theorem privilege_2025 (q : Business) :
    (limitedTax q = 800 ↔ Privilege q) ∧ (limitedTax q = 0 ↔ ¬Privilege q) := by
  unfold Privilege limitedTax shortInactive closedOut connected California.Enterprise.annualLP_LLC_LLP
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  grind

def FirmCharged (form : Option Form) (q : Business) (v : Charges) :=
  answerFirm form q ∧ v = charged q ∧ (v.annual = 800 ↔ Privilege q) ∧
    (v.annual = 0 ↔ ¬Privilege q) ∧
    v.feeDue = (if q.kind = .llc ∧ v.annual > 0 then llcFee v.totalForFee else 0) ∧
    (∀ p, q.priorFee = some p → p ≤ q.paidTimelyFee → v.estimatedPenalty = 0)

theorem entity_duties (form : Option Form) (q : Business) (v : Charges) :
    accountFirm form q = some v ↔ FirmCharged form q v := by
  by_cases h : answerFirm form q
  · simp only [accountFirm,FirmCharged,h,↓reduceIte,Option.some.injEq,true_and]
    constructor
    · rintro rfl
      refine ⟨rfl,(privilege_2025 q).1,(privilege_2025 q).2,?_,safe q⟩
      by_cases k : q.kind = .llc <;> simp [charged,fee,k]
    · exact fun c => c.1.symm
  · simp [accountFirm,FirmCharged,h]

def feeAfterStudy (x : Nat × Nat × Bool) :=
  if 2001 ≤ x.1 then some (llcFee x.2.1) else none
theorem study_not_controlling (x : Nat × Nat × Bool) (v : Nat) :
    feeAfterStudy x = some v ↔ 2001 ≤ x.1 ∧
      (x.2.1 < 250000 ∧ v=0 ∨ 250000 ≤ x.2.1 ∧ x.2.1 < 500000 ∧ v=900 ∨
       500000 ≤ x.2.1 ∧ x.2.1 < 1000000 ∧ v=2500 ∨
       1000000 ≤ x.2.1 ∧ x.2.1 < 5000000 ∧ v=6000 ∨ 5000000 ≤ x.2.1 ∧ v=11790) := by
  unfold feeAfterStudy llcFee; grind (splits := 18)

/-- No other exemptions here. Earlier text queried for its own terms.
    For early exemption the first year contains the organization or registration. -/
structure NewRegistrant where
  firstTaxableYear : Bool
  firstYearIncludesQualifyingRegistration : Bool
  doingBusiness : Bool
  returnUnderApplicableEntitySectionRequired : Bool
  appropriationDollars : Nat
  yearBegan : Nat
  registrationYear : Nat
  deriving Repr,ToJson,FromJson

def firstPrivilege (current : Bool) (q : NewRegistrant) :=
  if q.firstTaxableYear && q.doingBusiness && q.firstYearIncludesQualifyingRegistration &&
       2021 ≤ q.registrationYear && q.registrationYear < 2024 && q.appropriationDollars > 0 &&
       q.yearBegan ≤ q.registrationYear && q.registrationYear ≤ q.yearBegan+1 then 0
  else if current && q.firstTaxableYear && q.returnUnderApplicableEntitySectionRequired &&
       2027 ≤ q.yearBegan && q.yearBegan < 2030 then 400 else 800

theorem separate_first_years (current : Bool) (q : NewRegistrant) (v : Nat) :
    some (firstPrivilege current q) = some v ↔ (v=800 ∨ v=400 ∨ v=0) ∧
      (v=0 ↔ q.firstTaxableYear ∧ q.doingBusiness ∧ q.firstYearIncludesQualifyingRegistration ∧
        2021 ≤ q.registrationYear ∧ q.registrationYear ≤ 2023 ∧ q.yearBegan ≤ q.registrationYear ∧
        q.registrationYear ≤ q.yearBegan+1 ∧ 1 ≤ q.appropriationDollars) ∧
      (v=400 ↔ current ∧ q.firstTaxableYear ∧ q.returnUnderApplicableEntitySectionRequired ∧
        2027 ≤ q.yearBegan ∧ q.yearBegan ≤ 2029) := by
  simp only [firstPrivilege,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq]
  grind

theorem no_first_year_discount_in_2025 (current : Bool) (q : NewRegistrant) (y : q.yearBegan=2025) :
    firstPrivilege current q=800 := by
  have h := (separate_first_years current q _).mp rfl
  grind

def registering (y : Nat) : NewRegistrant := ⟨true,true,true,true,1,y,y⟩
end TaxLaw.MembersLaw
