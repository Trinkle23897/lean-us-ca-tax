import TaxLaw.ClosingAssetsAndCompensation
import TaxLaw.DisallowedRental
namespace TaxLaw.AnnualTaxLaw
open Lean
open Expense
deriving instance Repr, ToJson, FromJson for Club, Crime, LateReport

def printedStatement :=
  "The expenditures covered by this receipt are nondeductible for state income tax purposes or franchise tax purposes."

def clubServices (c : Club) : Nat × Option String :=
  if c.clubDivision9OtherThan23425 && c.limitsMembershipOrServiceForAncestryOrNonGenetic11135
  then (c.otherwiseDeductible162,if c.coveredAlcoholLicense then some printedStatement else none)
  else (0,none)

theorem statement_on_licensed_receipt (x : Club) (v : Nat × Option String) :
    some (clubServices x)=some v ↔
      Rules.Clauses (x.clubDivision9OtherThan23425 ∧ x.limitsMembershipOrServiceForAncestryOrNonGenetic11135)
        x.coveredAlcoholLicense (0,none) (x.otherwiseDeductible162,none)
        (x.otherwiseDeductible162,some printedStatement) v := by
  simp [clubServices,Rules.Clauses];grind

/-- Open-year test as of 1982-09-14, 1985-01-01 or the effective
    date of ch. 454 (2011), according to the provision relied on.
    In the associated-activity branch the statute does not repeat
    the express reference to COGS. Report only its express denial. -/
def courtResult (facts : Bool × Crime) : Nat :=
  if facts.1 then deniedCrime facts.2 else 0

theorem final_judgment_for_open_year (x : Bool × Crime) (v : Nat) :
    some (courtResult x)=some v ↔
     Rules.Clauses (x.1 ∧ x.2.priorFinalCaliforniaDetermination ∧
                     (x.2.directlyFromSpecifiedIllegalActivities ∨ x.2.directlyPromotesOrConnected))
        x.2.directlyFromSpecifiedIllegalActivities 0 x.2.ordinaryDeductions
        (x.2.ordinaryDeductions+x.2.costOfGoodsSold) v := by
  simp [courtResult,Rules.Clauses,deniedCrime];grind

def lateServices (r : LateReport) : Direction :=
  determine .services ⟨r.pay,.services true r.required13050Or18631 (!reportLate r)⟩

theorem late_authorizes_only (r : LateReport) (v : Direction) :
    some (lateServices r)=some v ↔
      Rules.Clauses (r.required13050Or18631 ∧ r.extendedDue<r.asOf)
         (∃ filed, r.filed=some filed ∧ filed≤r.extendedDue)
         .noDirective (.ftbMayDisallow r.pay) .noDirective v := by
  simp [lateServices,determine,Circumstances.issue,Test,Override,Issue.special,Issue.normal,
    reportLate,Rules.Clauses]
  cases r.filed <;> simp <;> grind

/-- A single otherwise deductible amount. Actual tax, private
    court order and proved restitution have separate tests. -/
inductive Recipient where
  | authority | selfRegulator1256 | regulationCoversSelfRegulatorEssentialToGovernment | privateActor
  deriving DecidableEq, Repr, ToJson, FromJson

structure Settlement where
  amount : Nat
  recipientOrDirector : Recipient
  violationOrInquiry : Bool
  privateSuitCourtOrder : Bool
  taxesDue : Bool
  orderOrAgreementIdentifiesRestitutionOrCompliance : Bool
  purposeIndependentlyEstablished : Bool
  reimbursesInvestigationOrLitigation : Bool
  taxRestitutionWouldBeNondeductibleIfTimely : Bool
  deriving Repr, ToJson, FromJson

def disallowedPayment (s : Settlement) :=
  let government := s.recipientOrDirector != .privateActor && s.violationOrInquiry
  let restitution := s.orderOrAgreementIdentifiesRestitutionOrCompliance &&
    s.purposeIndependentlyEstablished && !s.reimbursesInvestigationOrLitigation &&
      !s.taxRestitutionWouldBeNondeductibleIfTimely
  if !government || restitution || s.taxesDue || s.privateSuitCourtOrder then 0 else s.amount

theorem payment_exceptions (s : Settlement) (v : Nat) :
    some (disallowedPayment s)=some v ↔
      Rules.Clauses (s.violationOrInquiry ∧ s.recipientOrDirector ≠ .privateActor)
         (s.taxesDue ∨ s.privateSuitCourtOrder ∨ (s.purposeIndependentlyEstablished ∧
           s.orderOrAgreementIdentifiesRestitutionOrCompliance ∧
           ¬s.reimbursesInvestigationOrLitigation ∧ ¬s.taxRestitutionWouldBeNondeductibleIfTimely))
         0 s.amount 0 v := by
  simp [disallowedPayment,Rules.Clauses]; grind

def serviceFiled (day : Nat) : LateReport := ⟨true,some day,20261015,20261021,8000⟩
def restitution (proved : Bool) : Settlement := ⟨23000,.authority,true,false,false,true,proved,false,false⟩
def unrestricted : Club := ⟨true,false,true,400⟩
end TaxLaw.AnnualTaxLaw
