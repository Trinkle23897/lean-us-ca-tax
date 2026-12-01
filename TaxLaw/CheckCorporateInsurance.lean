import TaxLaw.CheckCorporateSavings
import TaxLaw.CarrierStatus

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

def LifeCarrier (c : Insurers.Company) : Prop :=
  2 * c.insuranceIssuanceOrReinsuranceBusiness > c.totalBusinessSameMeasure ∧
  c.issuesQualifyingLifeOrNoncancelableHealth ∧ ¬c.burialCompanyDirectMakerOrFuneralServices ∧
  Insurers.denominator c.initialBook + Insurers.denominator c.closingBook <
    2 * (Insurers.numerator c.initialBook + Insurers.numerator c.closingBook)

theorem life_carrier (c : Insurers.Company) : Insurers.category c = .life ↔ LifeCarrier c := by
  simp [Insurers.life_class, LifeCarrier, Insurers.mostlyInsurance, Insurers.lifeMajority]

structure LifeIncome where
  company : Insurers.Company
  gross803Cents : Int
  deductions804Cents : Int
  statutoryExemption : Option String
  deriving Repr, ToJson, FromJson

structure LifeReturn where
  incomeCents : Int
  taxBeforeCreditsHundredthsOfCent : Nat
  deriving Repr, ToJson, DecidableEq

def lifeFacts := "§816 insurance activities, opening and closing reserve categories and loans"

def run801 (x : LifeIncome) : Outcome LifeReturn :=
  let n := x.gross803Cents - x.deductions804Cents
  requireFacts (Insurers.carrierOK x.company) lifeFacts
    (assess (Insurers.category x.company == .life && x.statutoryExemption.isNone)
      false ⟨n, federalAmount n⟩)

def Law801 (x : LifeIncome) (y : Outcome LifeReturn) : Prop :=
  Supported (Insurers.carrierOK x.company) lifeFacts
    (Determination (x.statutoryExemption = none ∧ LifeCarrier x.company) False
      (fun v => v.incomeCents + x.deductions804Cents = x.gross803Cents ∧
        Amount11 v.incomeCents v.taxBeforeCreditsHundredthsOfCent) y) y

theorem insurer_charge (x : LifeIncome) (y : Outcome LifeReturn) : run801 x = y ↔ Law801 x y := by
  unfold run801 Law801
  apply supported Iff.rfl
  apply determines
  · simp [life_carrier, and_comm]
  · simp
  · intro v
    cases v
    simp only [LifeReturn.mk.injEq, ← twenty_one]
    grind

def section801 : Rule := rule Law801 run801 insurer_charge
  ⟨Insurers.majorityDemo 510001,1010700,70000,none⟩

theorem half_of_reserves_is_insufficient :
    run801 ⟨Insurers.majorityDemo 510001,1010700,70000,none⟩ = .ordinary ⟨940700,19754700⟩ ∧
    run801 ⟨Insurers.majorityDemo 510000,1010700,70000,none⟩ = .outside ∧
    run801 ⟨Insurers.majorityDemo 510001 true,1010700,70000,none⟩ = .outside := by decide +kernel

inductive InsurerTax where
  | section801 | section831 | otherSubchapterL | elsewhere
  deriving Repr, ToJson, FromJson, DecidableEq

structure ForeignCreditBasis where
  tax : InsurerTax
  domestic : Bool
  life801bIncome : Int
  nonLife832aIncome : Int
  deriving Repr, ToJson, FromJson

/-- The effect is a statutory entitlement limited by §901 for domestic
    insurers, and a definition used when applying §906 for foreign insurers. -/
inductive InsurerCredit where
  | allowForeignOrPossessionCreditAsDomesticCorporationUnder901 (taxableIncomeFor904 : Int)
  | useFor906 (taxableIncomeFor904 : Int)
  deriving Repr, ToJson, DecidableEq

def run841 (x : ForeignCreditBasis) : Outcome InsurerCredit :=
  let n := if x.tax == .section801 then x.life801bIncome else x.nonLife832aIncome
  if x.tax != .section801 && x.tax != .section831 then .outside
  else if x.domestic then .ordinary (.allowForeignOrPossessionCreditAsDomesticCorporationUnder901 n)
  else .special (.useFor906 n)

def Law841 (x : ForeignCreditBasis) (y : Outcome InsurerCredit) : Prop :=
  let subject (n : Int) := (x.tax = .section801 ∧ n = x.life801bIncome) ∨
                             (x.tax = .section831 ∧ n = x.nonLife832aIncome)
  (y = .outside ∧ ¬∃ n, subject n) ∨
  (∃ n, subject n ∧
    ((x.domestic ∧ y = .ordinary (.allowForeignOrPossessionCreditAsDomesticCorporationUnder901 n)) ∨
     (¬x.domestic ∧ y = .special (.useFor906 n))))

theorem substituted_credit_base (x : ForeignCreditBasis) (y : Outcome InsurerCredit) :
    run841 x = y ↔ Law841 x y := by
  cases h : x.tax <;> cases d : x.domestic <;> simp [Law841, run841, h, d] <;> grind

def section841 : Rule := rule Law841 run841 substituted_credit_base ⟨.section831,true,0,420000⟩

structure ReportingCycle where
  insurer : InsurerTax
  joinsConsolidated : Bool
  requiredToJoin : Bool
  deriving Repr, ToJson, FromJson

inductive InsuranceYear where
  | calendarOnly | calendarWithAuthorityUnderRegulationsToAdoptCommonParentYear
  deriving Repr, ToJson, DecidableEq

def run843 (x : ReportingCycle) : Outcome InsuranceYear :=
  if x.insurer == .elsewhere then .outside
  else if x.joinsConsolidated || x.requiredToJoin then
    .special .calendarWithAuthorityUnderRegulationsToAdoptCommonParentYear
  else .ordinary .calendarOnly

def Law843 (x : ReportingCycle) (y : Outcome InsuranceYear) : Prop :=
  (x.insurer = .elsewhere ∧ y = .outside) ∨
  (x.insurer ≠ .elsewhere ∧
    ((¬x.joinsConsolidated ∧ ¬x.requiredToJoin ∧ y = .ordinary .calendarOnly) ∨
     ((x.requiredToJoin ∨ x.joinsConsolidated) ∧
       y = .special .calendarWithAuthorityUnderRegulationsToAdoptCommonParentYear)))

theorem accounting_period (x : ReportingCycle) (y : Outcome InsuranceYear) :
    run843 x = y ↔ Law843 x y := by unfold run843 Law843; grind

def section843 : Rule := rule Law843 run843 accounting_period ⟨.section801,false,true⟩

structure Reinsurance where
  agreement : Bool
  related482Parties : Nat
  effectiveAgentOfParty : Bool
  conduitBetweenRelatedPersons : Bool
  secretaryFindsNecessaryForIncomeAmountSourceOrCharacter : Bool
  secretaryFindsSignificantAvoidanceForParty : Bool
  deriving Repr, ToJson, FromJson

structure SecretaryAuthority where
  allocateRelatedItemsRecharacterizeOrOtherwiseAdjustToReflectIncome : Bool
  eliminateAvoidanceIncludingDecember31TerminationJanuary1RestartForParty : Bool
  deriving Repr, ToJson, DecidableEq

def run845 (x : Reinsurance) : Outcome SecretaryAuthority :=
  let agency := x.related482Parties ≥ 2 || x.effectiveAgentOfParty || x.conduitBetweenRelatedPersons
  let correct := agency && x.secretaryFindsNecessaryForIncomeAmountSourceOrCharacter
  assess x.agreement x.secretaryFindsSignificantAvoidanceForParty
    ⟨correct,x.secretaryFindsSignificantAvoidanceForParty⟩

def Law845 (x : Reinsurance) (y : Outcome SecretaryAuthority) : Prop :=
  Determination x.agreement x.secretaryFindsSignificantAvoidanceForParty (fun a =>
    (a.allocateRelatedItemsRecharacterizeOrOtherwiseAdjustToReflectIncome ↔
      x.secretaryFindsNecessaryForIncomeAmountSourceOrCharacter ∧
      (x.effectiveAgentOfParty ∨ x.conduitBetweenRelatedPersons ∨ 1 < x.related482Parties)) ∧
    (a.eliminateAvoidanceIncludingDecember31TerminationJanuary1RestartForParty ↔
      x.secretaryFindsSignificantAvoidanceForParty)) y

theorem adjustments_can_coexist (x : Reinsurance) (y : Outcome SecretaryAuthority) :
    run845 x = y ↔ Law845 x y := by
  unfold Law845 run845
  apply determines Iff.rfl Iff.rfl
  intro v
  cases v
  simp only [SecretaryAuthority.mk.injEq]
  grind

def section845 : Rule := rule Law845 run845 adjustments_can_coexist ⟨true,1,true,false,true,true⟩

end TaxLaw.CheckCorporate
