import TaxLaw.DaysOfChange
namespace TaxLaw.EnterpriseLaw
open Lean
-- A Form 100 computation with independently supplied Schedule R
-- and 23101(d) ledgers. They need not have the same denominator.
-- The declared first year and industry on the form must agree
-- with the determinations. No silent change to any input field.
structure Firm where
   company : Corp.Corporation2025
   registration : Registration
   kind : Kind
   ledger23101 : List Row
   completeAttributionAndIncomePlacementReviewed : Bool
   separateCalendarYearCNoSpecialFloorNexusOrChapterChange : Bool
   deriving Repr,ToJson,FromJson
def factsOf (f : Firm) : Nexus :=
   let a := f.company.state.activities
   ⟨a.incorporatedHere,a.commerciallyDomiciledHere,a.activeForProfit,
     f.completeAttributionAndIncomePlacementReviewed,f.ledger23101⟩
def calendarRegistration (f : Firm) :=
   let a := f.company.state.activities
   (match f.registration with
      | .first2025 d => (!a.incorporatedHere || d == calendar25.begins)
      | _ => true) &&
    (f.registration != .neither) == (a.incorporatedHere || a.qualifiedHere) &&
    !(a.incorporatedHere && a.qualifiedHere) && a.daysInYear == 365 &&
      !a.noBusinessDuringShortYear
def matchesFirm (f : Firm) (test : FactorOrder) :=
   let u := f.company
   let a := u.state.activities
   f.separateCalendarYearCNoSpecialFloorNexusOrChapterChange &&
   Imposition.ordinaryCorp u.us.liability && calendarRegistration f &&
   initial f.registration == some a.firstTaxableYearAfterSOS &&
   (classify f.kind != .operating) == u.state.bankOrFinancial &&
   (!u.state.bankOrFinancial || (test.doingUnder23101 && u.state.solicitation.isNone))
structure CompanyResult where
   attributed : FactorOrder
   tax : Corp.Both
   deriving Repr,ToJson
def corrected (f : Firm) (p : FactorOrder) (b : Corp.Both) : CompanyResult :=
    ⟨p,Corp.combine f.company (b.caBeforeLoss - f.company.nonbusinessHere) p.doingUnder23101⟩
def corporation (f : Firm) : Except String CompanyResult :=
   match business (factsOf f) with
   | none => .error "Review units, identifiers and completeness of the 23101 ledger"
   | some p =>
     if matchesFirm f p then
      match Corp.calculate f.company with
      | .error e => .error e
      | .ok b =>
        let r := corrected f p b
        if f.company.us.regularFTC ≤ r.tax.federal.regular then .ok r
         else .error "Recompute FTC against regular tax after updating state liability"
     else .error "Review industry, tax regime, registration, first period or excluded facts"
def JointFirm (f : Firm) (r : CompanyResult) :=
   NexusRule (factsOf f) r.attributed ∧ matchesFirm f r.attributed ∧
   f.company.us.regularFTC ≤ r.tax.federal.regular ∧
   ∃ b, Corp.calculate f.company = .ok b ∧ r.tax =
        Corp.combine f.company (b.caBeforeLoss-f.company.nonbusinessHere) r.attributed.doingUnder23101
theorem company_iff (f : Firm) (r : CompanyResult) :
    corporation f = .ok r ↔ JointFirm f r := by
   simp only [JointFirm,corporation,←economic_contact]
   cases business (factsOf f) <;> cases Corp.calculate f.company <;>
      rcases r with ⟨a,t⟩ <;> simp [corrected] <;> grind
theorem registration_and_industry (f : Firm) (p : FactorOrder) (matchForm : matchesFirm f p) :
    let x := f.company
    Imposition.ordinaryCorp x.us.liability ∧ ¬Corp.shortYear x.state.activities ∧
    CalendarFirst f.registration x.state.activities.firstTaxableYearAfterSOS ∧
    (x.state.bankOrFinancial ↔ classify f.kind ≠ .operating) ∧
     (x.state.bankOrFinancial → p.doingUnder23101) := by
    simp [matchesFirm,calendarRegistration] at matchForm
    simp only [←year_after_formation,Corp.shortYear];grind
end TaxLaw.EnterpriseLaw
