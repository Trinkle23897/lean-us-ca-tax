import TaxLaw.ReadingEveryParagraph
import TaxLaw.PartnersInAnAnnualElection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- Per return or §6226(b)(4)(A) tracking report. Owner count includes
-- distinct direct owners at ANY time that year. Unlike §6221(b),
-- S corporation owners of a partnership do not add their shareholders.
structure EntityFailure where
  filingRequired : Bool
  notFiledIncludingExtensions : Bool
  requiredDataMissing : Bool
  monthsOrParts : Nat
  distinctOwnersDuringYear : Nat
  dueYear : Nat
  reasonableCause : Bool
  afterApplicableStateAmendment : Bool
  otherYearCOLANumeratorDenominator : Option (Nat × Nat)
  deriving Repr,ToJson,FromJson

def indexed195 (numerator denominator : Nat) : Option Nat :=
   if denominator==0 then none else some (5*((195*(denominator+numerator))/(5*denominator)))

def filingUnit (ca : Bool) (f : EntityFailure) : Option Nat :=
   if ca then some 18
   else if f.dueYear==2026 then some 255
   else if f.dueYear==2025 then some 245
   else if f.dueYear==2024 then some 235
   else if f.dueYear≤2014 then some 195
   else f.otherYearCOLANumeratorDenominator.bind fun p => indexed195 p.1 p.2

def delinquentReturn (ca : Bool) (f : EntityFailure) :=
   (!ca || f.afterApplicableStateAmendment) && f.filingRequired &&
   (f.notFiledIncludingExtensions || f.requiredDataMissing)

def perEntityFine (ca : Bool) (f : EntityFailure) :=
  if !delinquentReturn ca f || f.reasonableCause then some 0
  else (filingUnit ca f).map (fun unit => unit*f.distinctOwnersDuringYear*min 12 f.monthsOrParts)

theorem ceiling_twelve (ca : Bool) (x : EntityFailure) (h : 12≤x.monthsOrParts) :
    perEntityFine ca {x with monthsOrParts:=12}=perEntityFine ca x := by
   simp [perEntityFine,delinquentReturn,filingUnit,Nat.min_eq_left h]

inductive LateEntity where
 | partnershipMonths (f : EntityFailure)
 | shareholderMonths (f : EntityFailure)
 | statePartnerMonths (f : EntityFailure)
 | stateHolderMonths (f : EntityFailure)
 deriving Repr,ToJson,FromJson

inductive FilingSanction where
 | satisfied (met : Bool)
 | statedDollars (amount : Nat)
 | roundedDollars (amount : Option Nat)
 | factors (months owners : Nat) (dollars : Option Nat)
 | assessDollars (amount : Option Nat)
 | required (procedure : String)
 | needIndex | count (owners : Nat)
 deriving Repr,DecidableEq,ToJson

def entityFinePlan : LateEntity → Plan FilingSanction
 | .partnershipMonths f =>
   let trigger := delinquentReturn false f
   let monthly := filingUnit false f
   ⟨"US:6698",[
    [clause True False (.satisfied (trigger))],
    [clause True False (.satisfied (f.notFiledIncludingExtensions))],
    [clause True False (.satisfied (f.requiredDataMissing))],
    [clause (trigger ∧ monthly.isSome) f.reasonableCause (.assessDollars (perEntityFine false f)),
     clause (trigger ∧ monthly.isNone) False .needIndex],
    [clause trigger False (.factors (min 12 f.monthsOrParts) f.distinctOwnersDuringYear monthly)],
    [clause True False (.statedDollars 195)],
    [clause True False (.count f.distinctOwnersDuringYear)],
    [clause trigger False (.required "Assess against the partnership, in addition to any section 7203 penalty.")],
    [clause trigger False (.required "Do not apply chapter 63 subchapter B deficiency procedures.")],
    [clause (f.dueYear>2014) False (.required "Apply section 1(f)(3) adjusted with 2013 replacing 2016.")],
    [clause True False (.roundedDollars monthly)]]⟩
 | .shareholderMonths f =>
   let trigger := delinquentReturn false f
   let monthly := filingUnit false f
   ⟨"US:6699",[
    [clause True False (.satisfied (trigger))],
    [clause True False (.satisfied (f.notFiledIncludingExtensions))],
    [clause True False (.satisfied (f.requiredDataMissing))],
    [clause (trigger ∧ monthly.isSome) f.reasonableCause (.assessDollars (perEntityFine false f)),
     clause (trigger ∧ monthly.isNone) False .needIndex],
    [clause trigger False (.factors (min 12 f.monthsOrParts) f.distinctOwnersDuringYear monthly)],
    [clause True False (.statedDollars 195)],
    [clause True False (.count f.distinctOwnersDuringYear)],
    [clause trigger False (.required "Assess against the S corporation, in addition to any section 7203 penalty.")],
    [clause trigger False (.required "Do not apply chapter 63 subchapter B deficiency procedures.")],
    [clause (f.dueYear>2014) False (.required "Apply section 1(f)(3) adjusted with 2013 replacing 2016.")],
    [clause True False (.roundedDollars monthly)]]⟩
 | .statePartnerMonths f =>
   let trigger := delinquentReturn true f
   ⟨"19172",[
    [clause True False (.satisfied (trigger))],
    [clause True False (.satisfied (f.notFiledIncludingExtensions))],
    [clause True False (.satisfied (f.requiredDataMissing)),
     clause trigger f.reasonableCause (.assessDollars (perEntityFine true f))],
    [clause trigger False (.factors (min 12 f.monthsOrParts) f.distinctOwnersDuringYear (some 18))],
    [clause True False (.statedDollars 18)],
    [clause True False (.count f.distinctOwnersDuringYear)],
    [clause trigger False (.required "Assess partnership in addition to any section 19706 penalty.")],
    [clause trigger False (.required "Article 3 deficiency procedures do not apply.")],
    [clause True False (.satisfied (f.afterApplicableStateAmendment))]]⟩
 | .stateHolderMonths f =>
   let trigger := delinquentReturn true f
   ⟨"19172.5",[
    [clause trigger f.reasonableCause (.assessDollars (perEntityFine true f))],
    [clause trigger False (.factors (min 12 f.monthsOrParts) f.distinctOwnersDuringYear (some 18))],
    [clause True False (.statedDollars 18),
     clause True False (.count f.distinctOwnersDuringYear)],
    [clause trigger False (.required "Assess S corporation in addition to any section 19706 penalty.")],
    [clause trigger False (.required "Article 3 deficiency procedures do not apply.")],
    [clause True False (.satisfied (f.afterApplicableStateAmendment))]]⟩

def shortStatement (months : Nat) : EntityFailure :=
   ⟨true,false,true,months,(oneOwnerMore 0).partners.length,2026,false,true,none⟩

theorem two_owners_not_one_hundred :
   electionSize (oneOwnerMore 0)=100 ∧ perEntityFine false (shortStatement 2)=some 1020 ∧
   perEntityFine true (shortStatement 2)=some 72 ∧
   perEntityFine false {shortStatement 2 with dueYear:=2025}=some 980 := by decide +kernel


abbrev LateEntityOutcome := Judgments FilingSanction
abbrev ownerCountFineRule := readPlan entityFinePlan

theorem ownerCountFine_cases (k : String) (x : LateEntity) (v : LateEntityOutcome) :
    resolve (ownerCountFineRule k) x=some v ↔ permits (ownerCountFineRule k) x v :=
  prescribed_effect (ownerCountFineRule k) x v
end TaxLaw.HouseholdCreditsLaw
