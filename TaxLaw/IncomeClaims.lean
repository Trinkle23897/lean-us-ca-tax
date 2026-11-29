import TaxLaw.Deductible

namespace TaxLaw.Definitions
open SourceReading Lean

inductive Program where
  | usual | healthCorps | armedForcesHealth | workCollege
  deriving DecidableEq, ToJson, FromJson, Repr

-- Split an award whenever the terms, service requirement, or tax
-- character differ. The two expense fields must refer to disjoint
-- required costs actually paid in conformity with the grant.
structure Scholarship where
  degreeAtSchool170 : Bool
  grant : Nat
  attendanceCosts : Nat
  booksSuppliesEquipmentOrCourseFees : Nat
  requiredService : Bool
  program : Program
  deriving ToJson, FromJson, Repr

def serviceBar (required : Bool) (p : Program) := required && p == .usual

def excluded (s : Scholarship) :=
  if s.degreeAtSchool170 && !serviceBar s.requiredService s.program
  then min s.grant (s.attendanceCosts+s.booksSuppliesEquipmentOrCourseFees) else 0

theorem scholarship_total (s : Scholarship) : excluded s + (s.grant - excluded s) = s.grant := by
  unfold excluded; split <;> omega

theorem service_exception (s : Scholarship) (degree : s.degreeAtSchool170) :
    excluded {s with program := .usual,requiredService := true} = 0 ∧
    excluded {s with program := .workCollege,requiredService := true} =
      min s.grant (s.attendanceCosts+s.booksSuppliesEquipmentOrCourseFees) := by
  simp [excluded,serviceBar,degree]

structure Tuition where
  employeeOfAndEducationAtCoveredOrganizations : Bool
  forSelfOr132h : Bool
  graduate : Bool
  graduateTeachingOrResearchAtThatSchool : Bool
  highlyCompensated414q : Bool
  substantiallySameTermsReasonableNondiscriminatoryGroup : Bool
  servicePayment : Bool
  program : Program
  value : Nat

def reduced (x : Tuition) :=
  if x.employeeOfAndEducationAtCoveredOrganizations && x.forSelfOr132h &&
     (!x.graduate || x.graduateTeachingOrResearchAtThatSchool) &&
     (!x.highlyCompensated414q || x.substantiallySameTermsReasonableNondiscriminatoryGroup) &&
     !serviceBar x.servicePayment x.program then x.value else 0

def educationalAid : Article "US:117" :=
  ⟨direct (fun _ => true) (Sum.elim excluded reduced)⟩

structure Payee where
  receiptForChildServices : Nat
  receivedByChild : Bool
  attributableSpendingSolelyUnderA : Nat

def earnedByChild (x : Payee) :=
  (x.receiptForChildServices,0,x.attributableSpendingSolelyUnderA,
    "Parent includes person entitled to services by parental rights and duties. See §6201(c).")

def services : Article "US:73" := ⟨direct (fun _ => true) earnedByChild⟩

theorem no_payee_shift (p : Payee) :
    earnedByChild {p with receivedByChild := true} = earnedByChild {p with receivedByChild := false} := rfl

-- One separately established nonwage item. Do not infer the state
-- award classification or the eligibility of a second income item.
inductive NewIncome where
  | student (aid : Scholarship)
  | proceeding (p : Proceeding)
  deriving Repr, ToJson, FromJson

structure IncomeInput where
  taxpayer : Personal.Input
  item : NewIncome
  ordinaryNonwageNoninvestmentAndSameUnderlyingClassification : Bool
  deriving Repr, ToJson, FromJson

structure WithIncome where
  gross : Nat
  excluded : Nat
  federalFees : Nat
  stateFees : Nat
  extraEarnedForDeduction : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def incorporate (s : IncomeInput) : Except String WithIncome := do
  let x := s.taxpayer
  let h := x.base.household
  let c := x.base.california
  if !s.ordinaryNonwageNoninvestmentAndSameUnderlyingClassification ||
      c.residence.source?.isSome || c.items.dependentExtraEarned != 0 ||
      h.otherIncome != 0 || h.iraContributions != 0 || h.studentLoanInterest != 0 ||
      h.socialSecurity != 0 || Personal.has2555 x || x.child.isSome ||
      c.adjustments.otherAdditions != 0 || c.adjustments.otherSubtractions != 0 then
    throw "Review income classification, other MAGI calculations, sourcing and any existing receipt"
  let (gross,free,fedFee,caFee,earned) ← match s.item with
    | .student a =>
      if a.requiredService || !h.qualifiedTuition.isEmpty || x.credits.lifeLearningExpenses != 0 ||
        h.head.age < 24 || h.spouse.isSome then
        throw "Check services, education expenses and credits, or potential Form 8615"
      else pure (a.grant,excluded a,0,0,a.grant-excluded a)
    | .proceeding p =>
      if x.base.californiaItemize != some false || x.base.federalItemize != some false then
        throw "Review possible itemized deductions. Both standard elections required by this comparison"
      else pure (p.includedThisYear,0,fees false p,fees true p,0)
  let income := gross-free-fedFee
  let ca := {c with items := {c.items with dependentExtraEarned := earned},
                    adjustments := Personal.supportAdjustment c.adjustments ((fedFee:Int)-caFee)}
  let line ← Personal.calculate {x with base :=
      {x.base with household := {h with otherIncome := income},california := ca}}
  return ⟨gross,free,fedFee,caFee,earned,line⟩

theorem fee_bridge (s : Proceeding) :
    (s.includedThisYear-fees false s : Nat) + ((fees false s:Int)-fees true s) =
      (s.includedThisYear-fees true s : Nat) := by
  have h := limited_award s; omega

def student (degree : Bool) : IncomeInput :=
  let x := Cases.baseline
  let h := {x.base.household with head := {age := 25}, wages := 1000, taxableInterest := 1800,
                                  canBeClaimedAsDependent := true}
  let aid : Scholarship := ⟨degree,2200,200,0,false,.usual⟩
  ⟨{x with base := {x.base with household := h}},.student aid,true⟩

def award (irs : Bool) : IncomeInput :=
  let x := Cases.baseline
  let kind : Action := if irs then .irs7623b else .discrimination .anyCivilRightsOrEmploymentLawIncludingCommonLaw
  ⟨{x with base := {x.base with californiaItemize := some false, federalItemize := some false}},
   .proceeding ⟨kind,50000,5000⟩,true⟩

-- Same class aggregated. Current amounts and the solely attributable
-- tax decrease must be recomputed for the correct chapter/part, taking
-- loss adjustments into account before this final comparison.
structure Restoration where
  priorInclusionApparentUnrestrictedRight : Bool
  deductibleBecauseRightDisprovedAfterPriorYear : Bool
  deductibleIndividualRepaymentThisYear : Bool
  allowed : Nat
  stockInventoryOrHeldForCustomers : Bool
  refundsRegulatedUtilityRatesByAuthorityCourtOrLitigation : Bool
  withDeduction : Nat
  withoutDeduction : Nat
  priorDecrease : Nat
  deriving Repr, ToJson, FromJson

def applicable (ca : Bool) (s : Restoration) :=
  s.priorInclusionApparentUnrestrictedRight && s.allowed > 3000 &&
    (if ca then s.deductibleIndividualRepaymentThisYear
     else s.deductibleBecauseRightDisprovedAfterPriorYear) &&
    (!s.stockInventoryOrHeldForCustomers || (!ca &&
      s.refundsRegulatedUtilityRatesByAuthorityCourtOrLitigation))

structure Recovery where
  usePriorReductionAndDisallowOtherDeduction : Bool
  current : Nat
  deemedPaidOnLastPaymentDay : Nat
  lossOriginPriorYear : Bool
  backAndForwardFederalRules : Bool
  deriving DecidableEq, Repr, ToJson

-- Treasury Reg. §1.1341-1(b)(3) breaks ties in favor of deduction.
-- CA §17049(g) imports compatible regulations. Prior NOL/capital
-- decrease uses §172/1212 or state §§17276, .1, .2, .4, .5, .7
-- or state §1212, never a carry beyond restoration for comparison.
def relief (ca : Bool) (s : Restoration) : Recovery :=
  let credit := s.withDeduction+s.priorDecrease > s.withoutDeduction
  ⟨credit,min s.withDeduction (s.withoutDeduction-s.priorDecrease),
    s.priorDecrease-s.withoutDeduction,credit,!ca⟩

theorem lesser_with_excess (ca : Bool) (s : Restoration) :
    ((relief ca s).current : Int) - (relief ca s).deemedPaidOnLastPaymentDay =
    min (s.withDeduction:Int) ((s.withoutDeduction:Int)-s.priorDecrease) := by
  simp only [relief]; omega

theorem tied (ca : Bool) (s : Restoration) (tie : s.withDeduction+s.priorDecrease = s.withoutDeduction) :
    (relief ca s).usePriorReductionAndDisallowOtherDeduction = false := by simp [relief,tie]

def claim : Article "US:1341" := ⟨direct (applicable false) (relief false)⟩
def stateClaim : Article "CA:17049" := ⟨direct (applicable true) (relief true)⟩

structure RestorationInput where
  federal : Restoration
  state : Restoration
  verifiedLossAndYearRecomputations : Bool
  deriving Repr, ToJson, FromJson

def recover (s : RestorationInput) : Except String (Option Recovery × Option Recovery) := do
  if !s.verifiedLossAndYearRecomputations then throw "Recompute both taxes and associated losses through the restoration year"
  let line := fun ca x => if applicable ca x then some (relief ca x) else none
  return (line false s.federal, line true s.state)

def restoration (amount : Nat) : RestorationInput :=
  ⟨⟨true,true,true,amount,false,false,100,480,660⟩,
   ⟨true,true,true,amount,false,false,60,180,120⟩,true⟩

theorem boundary_or_exception :
    applicable false (restoration 3000).federal = false ∧ applicable true (restoration 3001).state = true ∧
    (let s := {(restoration 3001).federal with
        stockInventoryOrHeldForCustomers := true,
        refundsRegulatedUtilityRatesByAuthorityCourtOrLitigation := true}
     applicable false s = true ∧ applicable true s = false) := by decide +kernel

structure UtilityInterest where
  interestPaidOrAccrued : Nat
  publicCompany9604dFinancesAcquisitionInstallation : Bool
  onQualifiedResidence163h4AInCalifornia : Bool
  certifiedImprovement399_4a2 : Bool
  zoneHeatingIsGasCECOrWoodEPAIfClaimedAsSuch : Bool

def energyInterest : Article "CA:17208.1" :=
  ⟨direct (fun x : UtilityInterest => x.publicCompany9604dFinancesAcquisitionInstallation &&
      x.onQualifiedResidence163h4AInCalifornia && x.certifiedImprovement399_4a2 &&
      x.zoneHeatingIsGasCECOrWoodEPAIfClaimedAsSuch)
    (fun x => (x.interestPaidOrAccrued,
    "No second deduction or interest credit. Utility must issue 1098 or equivalent. Encourage written notice, including alternative financing. Legislative intent to inquire with IRS about SMUD."))⟩

inductive PersonalReferral where
  | nonresident | retaliation | withholding | minimum | specifiedDeath | restoration
def generalReferral : PersonalReferral → Nat
  | .nonresident => 871 | .retaliation => 891 | .withholding => 1441
  | .minimum => 55 | .specifiedDeath => 692 | .restoration => 1341

inductive CompanyReferral where
  | unrelated | accumulatedOrHolding | retaliation | withholding | minimum
def corporateReferral : CompanyReferral → String
  | .unrelated => "511" | .accumulatedOrHolding => "Subchapter G Parts I and II, 531 et seq."
  | .retaliation => "891" | .withholding => "1442" | .minimum => "55"

def individualReferences : Article "US:5" := ⟨direct (fun _ => true) generalReferral⟩
def corporateReferences : Article "US:12" := ⟨direct (fun _ => true) corporateReferral⟩
theorem read_overrides :
    generalReferral .restoration = 1341 ∧ corporateReferral .minimum = "55" := ⟨rfl,rfl⟩

end TaxLaw.Definitions
