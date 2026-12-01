import TaxLaw.CheckAlternatives
import TaxLaw.ElectingGroupMembers

namespace TaxLaw.CheckFederalCaliforniaGroup
open Lean StatutoryCheck

open CodeConstructionLaw (ForeignIndividual nonresidentAlien identification nraWorker)

structure Document where
  person : ForeignIndividual
  ftbPrescribesNumber : Bool
  onlySellerFinancing6109h : Bool
  deriving Repr, ToJson, FromJson

structure Identity where
  mustProvideSSNorITIN : Bool
  ftbMayAskForSubsequentProof : Bool
  deriving Repr, DecidableEq, ToJson

def identity (x : Document) : Identity :=
  ⟨identification 2025 x.person x.ftbPrescribesNumber x.onlySellerFinancing6109h,
    nonresidentAlien x.person && !x.person.eligibleAndIssuedSSNorITIN && x.person.obtainedItSubsequently⟩

def Alien (p : ForeignIndividual) : Prop :=
  p.nonresident17015 ∧ ¬p.usCitizen ∧ ¬p.usResident7701

def Numbers (x : Document) (v : Identity) : Prop :=
  (v.mustProvideSSNorITIN ↔ x.ftbPrescribesNumber ∧ ¬x.onlySellerFinancing6109h ∧
      (¬Alien x.person ∨ x.person.eligibleAndIssuedSSNorITIN)) ∧
  (v.ftbMayAskForSubsequentProof ↔ Alien x.person ∧ ¬x.person.eligibleAndIssuedSSNorITIN ∧
      x.person.obtainedItSubsequently)

theorem number_fields (x : Document) (v : Identity) : identity x = v ↔ Numbers x v := by
  cases v
  simp [identity, Numbers, identification, ReturnsData.ssnOrITIN, Alien, nonresidentAlien]
  grind

theorem identity_agrees (x : Document) (y : Outcome Identity) :
    .ordinary (identity x) = y ↔ ∃ v, Numbers x v ∧ y = .ordinary v := by
  simp [← number_fields, eq_comm]

def document := rule _ (fun x => .ordinary (identity x)) identity_agrees
  ⟨{nraWorker with obtainedItSubsequently := true},true,false⟩

/-- One individual and one payor. Other eligible groups enter only in the
    surcharge test. Amounts are dollars, except outputs explicitly in mills. -/
structure Worker where
  citizenship : ForeignIndividual
  nonresidentThroughout : Bool
  otherCASourceIncomeOutsideEligibleGroups : Bool
  paysForServicesInCalifornia : Bool
  personElectedGroup : Bool
  payorOrAuthorizedFiler : Bool
  serviceTaxableDollars : Nat
  otherGroupTaxableDollars : Nat
  article5WithheldFor2025 : Nat
  ui13020WithheldFor2025 : Nat
  amountsPaidByAgentUnder18537c : Nat
  deriving Repr, ToJson, FromJson

def participates (x : Worker) :=
  nonresidentAlien x.citizenship && x.nonresidentThroughout &&
    !x.otherCASourceIncomeOutsideEligibleGroups && x.paysForServicesInCalifornia &&
    x.personElectedGroup && x.payorOrAuthorizedFiler && x.serviceTaxableDollars > 0

def Elector (x : Worker) : Prop :=
  Alien x.citizenship ∧ x.nonresidentThroughout ∧ ¬x.otherCASourceIncomeOutsideEligibleGroups ∧
    x.paysForServicesInCalifornia ∧ x.personElectedGroup ∧ x.payorOrAuthorizedFiler ∧
    x.serviceTaxableDollars > 0

structure Group where
  agentResponsibleForTaxAdditionsInterestPenalties : Bool
  incomeExcludedDollars : Nat
  taxBeforeCreditsMills : Nat
  withholdingCreditDollars : Nat
  identification : Identity
  deriving Repr, DecidableEq, ToJson

def bill (x : Worker) : Group :=
  let n := x.serviceTaxableDollars
  let rate := if n + x.otherGroupTaxableDollars > 1000000 then 133 else 123
  ⟨true,x.amountsPaidByAgentUnder18537c,n * rate,
    x.article5WithheldFor2025 + x.ui13020WithheldFor2025,identity ⟨x.citizenship,true,false⟩⟩

def GroupTreatment (x : Worker) (r : Group) : Prop :=
  r.agentResponsibleForTaxAdditionsInterestPenalties ∧
  r.incomeExcludedDollars = x.amountsPaidByAgentUnder18537c ∧
  r.taxBeforeCreditsMills = x.serviceTaxableDollars * 123 +
    10 * Returns.groupSurtaxCents (x.serviceTaxableDollars + x.otherGroupTaxableDollars)
      x.serviceTaxableDollars ∧
  r.withholdingCreditDollars = x.article5WithheldFor2025 + x.ui13020WithheldFor2025 ∧
  Numbers ⟨x.citizenship,true,false⟩ r.identification

theorem group_fields (x : Worker) (r : Group) : bill x = r ↔ GroupTreatment x r := by
  cases r
  simp [bill, GroupTreatment, ← number_fields, Returns.groupSurtaxCents]
  grind

def group (x : Worker) : Outcome Group :=
  if participates x then .ordinary (bill x) else .outside

theorem group_agrees (x : Worker) (y : Outcome Group) :
    group x = y ↔ (¬Elector x ∧ y = .outside) ∨
      (Elector x ∧ ∃ r, GroupTreatment x r ∧ y = .ordinary r) := by
  have h : participates x = true ↔ Elector x := by
    simp [participates, Elector, Alien, nonresidentAlien, and_assoc]
  by_cases p : participates x <;> simp [group, ← h, p, ← group_fields, eq_comm]

def sample : Worker := ⟨nraWorker,true,false,true,true,true,100000,900001,4200,0,9100⟩
def service := rule _ group group_agrees sample

/-- Section 19136(c)(2) includes the prior AMT in the first test.
    The current estimated-income test uses §§17041/17048. -/
structure Installment where
  marriedSeparate : Bool
  priorRegularAndMinimum : Nat
  priorCreditsIncludingWithholding : Nat
  currentEstimatedRegular : Nat
  currentCreditsIncludingWithholding : Nat
  unpaidAfterOtherExceptions : Nat
  changeChaptered : California.Date
  appliesTo2025 : Bool
  incrementDueToChange : Nat
  deriving Repr, ToJson, FromJson

def limit (q : Installment) := if q.marriedSeparate then 250 else 500
def small (q : Installment) :=
  q.priorRegularAndMinimum - q.priorCreditsIncludingWithholding < limit q ||
  q.currentEstimatedRegular - q.currentCreditsIncludingWithholding < limit q

def changed (q : Installment) :=
  q.changeChaptered.year == 2025 && q.appliesTo2025

structure Balance where
  unpaidSubjectToAdditionsDollars : Nat
  deriving Repr, ToJson, DecidableEq

def unverified : Outcome Balance := .needs "Determine the date this change was chaptered."

def atRisk (q : Installment) : Outcome Balance :=
  if small q then .special ⟨0⟩
  else if q.incrementDueToChange > 0 && !q.changeChaptered.valid then unverified
  else .ordinary ⟨q.unpaidAfterOtherExceptions - if changed q then q.incrementDueToChange else 0⟩

def Exempt (q : Installment) : Prop :=
  q.priorRegularAndMinimum < q.priorCreditsIncludingWithholding + limit q ∨
    q.currentEstimatedRegular < q.currentCreditsIncludingWithholding + limit q

theorem installment_agrees (q : Installment) (y : Outcome Balance) :
    atRisk q = y ↔
      (Exempt q ∧ y = .special ⟨0⟩) ∨
      (¬Exempt q ∧
        ((0 < q.incrementDueToChange ∧ ¬q.changeChaptered.valid ∧ y = unverified) ∨
         ((q.incrementDueToChange = 0 ∨ q.changeChaptered.valid) ∧
          y = .ordinary ⟨if q.changeChaptered.year = 2025 ∧ q.appliesTo2025
            then q.unpaidAfterOtherExceptions - q.incrementDueToChange else q.unpaidAfterOtherExceptions⟩))) := by
  have h : small q = true ↔ Exempt q := by
    have hpos : 0 < limit q := by unfold limit; split <;> omega
    simp only [small, Exempt, Bool.or_eq_true, decide_eq_true_eq]
    omega
  simp [atRisk, ← h, changed]
  grind

def return2025 : Installment :=
  ⟨false,800,300,900,400,440,⟨2025,10,1⟩,true,75⟩
def underpayment := rule _ atRisk installment_agrees return2025

theorem one_more_dollar_taxes_the_whole_group :
    (bill sample).taxBeforeCreditsMills = 13300000 ∧
    (bill {sample with otherGroupTaxableDollars := 900000}).taxBeforeCreditsMills = 12300000 ∧
    participates sample = true ∧ (bill sample).identification.mustProvideSSNorITIN = false ∧
    group {sample with citizenship.usCitizen := true} = .outside :=
  by decide +kernel

theorem chapter_year_matters :
    atRisk return2025 = .ordinary ⟨365⟩ ∧
    atRisk {return2025 with changeChaptered := ⟨2026,9,14⟩} = .ordinary ⟨440⟩ ∧
    atRisk {return2025 with priorCreditsIncludingWithholding := 301} = .special ⟨0⟩ :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaGroup
