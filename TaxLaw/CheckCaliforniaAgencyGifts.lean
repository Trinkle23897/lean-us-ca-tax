import TaxLaw.CheckCaliforniaFundTransfers
import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck Checkoff California

structure AgingAppropriation where
  code : Nat
  annualMoneyAppropriatedCents : Nat
  ftbAndControllerArticleCostsCents : Nat
  financeAnnualCapCents : Option Nat
  areaPopulationAtLeast60 : Nat
  totalPopulationAtLeast60 : Nat
  areaElectsToReceive : Bool
  directService : Bool
  identifiedInAreaPlan : Bool
  deriving Repr, ToJson, FromJson

structure SeniorBudget where
  ftbAndControllerReimbursementDueCents : Nat
  toCommissionForTaccCents : Nat
  toDepartmentOfAgingCents : Nat
  thisAreaPerCapitaCentsNumerator : Nat
  denominator : Nat
  authorizedService : Bool
  annualNarrativeRequired : Bool
  furtherDirections : String
  deriving Repr, DecidableEq, ToJson

def agingDirections :=
  "TACC advocacy operations may carry over and be encumbered in later years. Finance may adjust the cap annually for agency salary, price and travel changes in the Budget Act. Agencies accepting funds must report receipts and uses."

def seniorBudget (x : AgingAppropriation) : SeniorBudget :=
  let funds := x.annualMoneyAppropriatedCents - x.ftbAndControllerArticleCostsCents
  let (tacc,rest) := seniorMoney funds (some (x.financeAnnualCapCents.getD 8000000))
  ⟨min x.annualMoneyAppropriatedCents x.ftbAndControllerArticleCostsCents,tacc,rest,rest * x.areaPopulationAtLeast60,
    max 1 x.totalPopulationAtLeast60,x.directService && x.identifiedInAreaPlan,x.areaElectsToReceive,agingDirections⟩

def seniorBudgetLaw (x : AgingAppropriation) (a : SeniorBudget) : Prop :=
  let cap := x.financeAnnualCapCents.getD 8000000
  let funds := x.annualMoneyAppropriatedCents - x.ftbAndControllerArticleCostsCents
  a.ftbAndControllerReimbursementDueCents = min x.annualMoneyAppropriatedCents x.ftbAndControllerArticleCostsCents ∧
  a.toCommissionForTaccCents ≤ cap ∧
  (a.toCommissionForTaccCents = cap ∨ a.toDepartmentOfAgingCents = 0) ∧
  a.toDepartmentOfAgingCents + a.toCommissionForTaccCents = funds ∧
  a.thisAreaPerCapitaCentsNumerator = x.areaPopulationAtLeast60 * a.toDepartmentOfAgingCents ∧
  a.denominator = max x.totalPopulationAtLeast60 1 ∧
  (a.authorizedService ↔ x.identifiedInAreaPlan ∧ x.directService) ∧
  a.annualNarrativeRequired = x.areaElectsToReceive ∧ a.furtherDirections = agingDirections

theorem seniorBudget_agrees (x : AgingAppropriation) (a : SeniorBudget) :
    seniorBudget x = a ↔ seniorBudgetLaw x a := by
  rcases a with ⟨cost,t,r,share,den,use,report,dir⟩
  unfold seniorBudget seniorBudgetLaw
  simp only [seniorMoney,Option.getD_some]
  rw [SeniorBudget.mk.injEq,bool_equivalence _ use]
  simp [Nat.mul_comm x.areaPopulationAtLeast60,Nat.max_comm x.totalPopulationAtLeast60]
  grind

def agingData := "Supply a valid population of residents aged at least 60 for the per capita allocation."

def agingRun (x : AgingAppropriation) : Outcome SeniorBudget :=
  let b := seniorBudget x
  recordWhen (x.code == 400 && x.annualMoneyAppropriatedCents > 0)
    (x.areaPopulationAtLeast60 ≤ x.totalPopulationAtLeast60 &&
     (b.toDepartmentOfAgingCents == 0 || x.totalPopulationAtLeast60 != 0)) agingData b

def agingLaw (x : AgingAppropriation) : Outcome SeniorBudget → Prop :=
  recordLaw (0 < x.annualMoneyAppropriatedCents ∧ x.code = 400)
    (x.areaPopulationAtLeast60 ≤ x.totalPopulationAtLeast60 ∧
     (x.ftbAndControllerArticleCostsCents + x.financeAnnualCapCents.getD 8000000 < x.annualMoneyAppropriatedCents →
       0 < x.totalPopulationAtLeast60)) agingData (seniorBudgetLaw x)

theorem aging_agrees (x : AgingAppropriation) (y : Outcome SeniorBudget) :
    agingRun x = y ↔ agingLaw x y := by
  unfold agingRun agingLaw
  simp only []
  apply record_agrees
  · simp [and_comm]
  · simp [seniorBudget,seniorMoney]; omega
  · exact seniorBudget_agrees x

def agencySeniorShare : Rule :=
  rule agingLaw agingRun aging_agrees ⟨400,9000000,200000,none,25000,960000,true,true,true⟩

inductive DistributionPoint where
  | lea (mckinneyVentoHomelessPupil : Bool)
  | domesticViolenceShelter (childLivesThere : Bool)
  | basicOrTransitionalCenter (eligibleFederal2015 : Bool) (homelessUnderGov111393 : Bool)
      (residesOrServed : Bool)
  | other
  deriving Repr, ToJson, FromJson

def eligibleCenter : DistributionPoint → Bool
  | .lea pupil | .domesticViolenceShelter pupil => pupil
  | .basicOrTransitionalCenter a b c => a && b && c
  | .other => false

def pointRule : DistributionPoint → Prop
  | .lea pupil | .domesticViolenceShelter pupil => pupil
  | .basicOrTransitionalCenter a b c => c ∧ b ∧ a
  | .other => False

theorem receiptPlace_agrees (s : DistributionPoint) : eligibleCenter s = true ↔ pointRule s := by
  cases s <;> simp [eligibleCenter,pointRule]; grind

structure InKindSupply where
  donorVerifiedCents : Option Nat
  retailMarketCents : Nat
  deriving Repr, ToJson, FromJson

def materialCredit (s : InKindSupply) : Nat := min (s.donorVerifiedCents.getD 0) s.retailMarketCents

theorem materialCreditMax (s : InKindSupply) (n : Nat) :
    materialCredit s = n ↔
    n ≤ s.retailMarketCents ∧ n ≤ s.donorVerifiedCents.getD 0 ∧
      ∀ t, t ≤ s.retailMarketCents → t ≤ s.donorVerifiedCents.getD 0 → t ≤ n := by
  unfold materialCredit
  constructor
  · intro h
    refine ⟨by omega,by omega,?_⟩
    intros; omega
  · rintro ⟨_,_,h⟩
    have := h _ (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    omega

structure SchoolAwards where
  code : Nat
  fundCents : Nat
  ftbControllerAndSocialServicesArticleCostsCents : Nat
  grantCents : Nat
  priorGrantsCents : Nat
  allMatchingMoneyCents : Nat
  allMatchingMaterials : List InKindSupply
  designatedNonprofit : Bool
  exempt501c3 : Bool
  statewideCaliforniaPupilAssistance : Bool
  signedSubventionOrGrantAgreement : Bool
  deliveryEvidencePresented : Bool
  onlySchoolSuppliesOrHealthProducts : Bool
  procurementAssemblyAndShippingCents : Nat
  administrationOrOperationsChargedToGrantCents : Nat
  destination : DistributionPoint
  revoked : Option Date
  deriving Repr, ToJson, FromJson

def matchAvailable (x : SchoolAwards) :=
  x.allMatchingMoneyCents + (x.allMatchingMaterials.map materialCredit).sum

def schoolCostTerms (x : SchoolAwards) : Bool :=
  x.grantCents + x.priorGrantsCents ≤ matchAvailable x &&
  x.grantCents ≤ x.procurementAssemblyAndShippingCents && x.administrationOrOperationsChargedToGrantCents == 0

def paySchoolGrant (x : SchoolAwards) : Bool :=
  let available := x.fundCents - x.ftbControllerAndSocialServicesArticleCostsCents
  0 < x.grantCents && x.grantCents ≤ available &&
  x.designatedNonprofit && x.revoked.isNone && x.exempt501c3 && x.statewideCaliforniaPupilAssistance &&
  x.signedSubventionOrGrantAgreement && x.deliveryEvidencePresented &&
  x.onlySchoolSuppliesOrHealthProducts && eligibleCenter x.destination && schoolCostTerms x

def suppliesDistribution (x : SchoolAwards) : Prop :=
  pointRule x.destination ∧ x.deliveryEvidencePresented ∧ x.onlySchoolSuppliesOrHealthProducts ∧
  x.exempt501c3 ∧ x.statewideCaliforniaPupilAssistance ∧ x.designatedNonprofit ∧
  x.signedSubventionOrGrantAgreement ∧ x.revoked = none ∧
  x.administrationOrOperationsChargedToGrantCents = 0 ∧ x.procurementAssemblyAndShippingCents ≥ x.grantCents ∧
  x.priorGrantsCents + x.grantCents ≤ matchAvailable x ∧
  x.ftbControllerAndSocialServicesArticleCostsCents + x.grantCents ≤ x.fundCents ∧ 0 < x.grantCents

theorem paySchool_agrees (x : SchoolAwards) : paySchoolGrant x = true ↔ suppliesDistribution x := by
  simp [paySchoolGrant,schoolCostTerms,suppliesDistribution,receiptPlace_agrees]
  grind

structure SchoolFundingDecision where
  continuousReimbursementsCents : Nat
  remainingForSocialServicesCents : Nat
  eligibleMatchingCents : Nat
  proposedGrantComplies : Bool
  threeMonthReplacementDateIfRevoked : Option Date
  duties : String
  deriving Repr, DecidableEq, ToJson

def suppliesDirections :=
  "Social Services selects a nonprofit every three years from January 1, 2017 while operative. Next regular date January 1, 2026. May revoke on noncompliance and must replace within three calendar months or as soon as administratively feasible. Verify procurement and match. Report online annually on distribution, payments, matching money or materials, and administration."

def supplyRun (x : SchoolAwards) : Outcome SchoolFundingDecision :=
  recordWhen (x.code == 422) (x.revoked.all Date.valid) "Check the revocation date."
    ⟨min x.fundCents x.ftbControllerAndSocialServicesArticleCostsCents,
      x.fundCents - x.ftbControllerAndSocialServicesArticleCostsCents,matchAvailable x,paySchoolGrant x,
      x.revoked.map (fun d => Procedure.months d 3),suppliesDirections⟩

def supplyLaw (x : SchoolAwards) : Outcome SchoolFundingDecision → Prop :=
  recordLaw (x.code = 422) (∀ d, x.revoked = some d → d.valid) "Check the revocation date." fun a =>
    (a.proposedGrantComplies ↔ suppliesDistribution x) ∧
    a.eligibleMatchingCents = matchAvailable x ∧ a.duties = suppliesDirections ∧
    a.continuousReimbursementsCents = min x.fundCents x.ftbControllerAndSocialServicesArticleCostsCents ∧
    a.remainingForSocialServicesCents = x.fundCents - a.continuousReimbursementsCents ∧
    a.threeMonthReplacementDateIfRevoked = x.revoked.map (fun d => Procedure.months d 3)

theorem supply_agrees (x : SchoolAwards) (y : Outcome SchoolFundingDecision) :
    supplyRun x = y ↔ supplyLaw x y := by
  apply record_agrees
  · simp
  · cases x.revoked <;> simp
  · rintro ⟨a,b,c,d,e,g⟩
    rw [SchoolFundingDecision.mk.injEq,bool_equivalence _ d,paySchool_agrees]
    grind

def exampleSchool : SchoolAwards :=
  ⟨422,1100,100,1000,500,1000,[⟨some 700,500⟩],true,true,true,true,true,true,
    1000,0,.lea true,none⟩

def supplyGrant : Rule := rule supplyLaw supplyRun supply_agrees exampleSchool

theorem donation_match_boundary :
    paySchoolGrant exampleSchool = true ∧
    paySchoolGrant {exampleSchool with allMatchingMoneyCents := 999} = false ∧
    paySchoolGrant {exampleSchool with allMatchingMaterials := [⟨none,500⟩]} = false := by decide +kernel

theorem senior_appropriation_conserved (x : AgingAppropriation) :
    let b := seniorBudget x
    b.ftbAndControllerReimbursementDueCents + b.toCommissionForTaccCents + b.toDepartmentOfAgingCents =
      x.annualMoneyAppropriatedCents := by
  simp [seniorBudget,seniorMoney]
  omega

theorem school_fund_conserved (x : SchoolAwards) (d : SchoolFundingDecision)
    (h : supplyRun x = .ordinary d) :
    d.continuousReimbursementsCents + d.remainingForSocialServicesCents = x.fundCents := by
  have r := (supply_agrees x (.ordinary d)).mp h
  simp [supplyLaw,recordLaw] at r
  grind

end TaxLaw.CheckCalifornia
