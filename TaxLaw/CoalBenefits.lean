import TaxLaw.FederalTrustReceipts
namespace TaxLaw.AgencyFunds
open SourceReading Procedure Merchants Lean
structure Relation where
  group52a : Bool
  commonControl52b : Bool
  coalVentureWithEligibleEmployees : Bool
  limitedPartnerOnly : Bool
  succeededToSpecifiedPerson : Bool
  specialPurchaserExceptionEstablished : Bool
def related (q : Relation) :=
  !q.specialPurchaserExceptionEstablished &&
  (q.group52a || q.commonControl52b ||
    (q.coalVentureWithEligibleEmployees && !q.limitedPartnerOnly) || q.succeededToSpecifiedPerson)
structure Beneficiary where
  covered1950or1974AsOfJuly20_1992 : Bool
  relatedBeneficiary : Bool
  inEmployerPlanFeb1_1993 : Bool
  ageServiceMetAtCutoffAndNowEligibleEmployer : Bool
  qualifyingOperatorOrRelatedInBusiness : Bool
  actuallyReceivesRequiredCoverage : Bool
  eligibleButForChapterBasedOn1993Service : Bool
  retirementDate : Date
  deriving Repr,ToJson,FromJson
/-- Facts for related people include the legal relationship entitling them to
    benefits. The independent employer-plan conditions refer to the retiree. -/
def combined (q : Beneficiary) := q.covered1950or1974AsOfJuly20_1992
def death (q : Beneficiary) := combined q && !q.relatedBeneficiary
def early (q : Beneficiary) : Bool := q.retirementDate.stamp≤19940930
def employer (q : Beneficiary) :=
 q.qualifyingOperatorOrRelatedInBusiness && (q.inEmployerPlanFeb1_1993 ||
    (q.ageServiceMetAtCutoffAndNowEligibleEmployer && early q))
def plan1992 (q : Beneficiary) :=
 !combined q && early q && (q.eligibleButForChapterBasedOn1993Service ||
    (employer q && !q.actuallyReceivesRequiredCoverage))
theorem no_two_funds (q : Beneficiary) (c : combined q) : plan1992 q=false := by
 simp [plan1992,c]
theorem family_health_only (q : Beneficiary) (h : q.relatedBeneficiary) :
  death q = false := by simp [death,h]
structure Premium where
  perEligible : Nat
  eligibleAssigned : Nat
  deathActuarial : Nat
  required402 : Nat
  transferred9705b : Nat
  shareNumerator : Nat
  shareDenominator : Nat
def annual (x : Premium) :=
 (x.perEligible*x.eligibleAssigned*x.shareDenominator +
   (x.deathActuarial+(x.required402-x.transferred9705b))*x.shareNumerator, x.shareDenominator)
def initialAmount (d : Date) := if [19930201,19931001,19941001].contains d.stamp then 70000000 else 0
def reassess (fy : Nat) (agreement1988 : Bool) :=
 if agreement1988 || fy<2007 then (false,100) else
 (true, if fy==2007 then 55 else if fy==2008 then 40 else if fy==2009 then 15 else 0)
theorem no_transition (fy : Nat) (h : fy ≥ 2010) : reassess fy false=(true,0) := by
 unfold reassess; simp; split <;> grind
def coalRelation : Article "US:9701" :=
  ⟨onFacts related⟩
def structureCombined : Article "US:9702" :=
  ⟨direct (fun d : Date => d.valid && d.stamp==19930201)
    (fun _ => "Merge 1950 and 1974 UMWA Benefit Plans into Combined Fund. No wage-agreement employer withdrawal.")⟩
def benefits : Article "US:9703" :=
  ⟨onFacts (fun q : Beneficiary => (combined q,death q))⟩
def coalPremium : Article "US:9704" :=
  ⟨direct (fun q : Premium => q.shareDenominator>0 && q.shareNumerator≤q.shareDenominator)
   (fun q => let (n,d) := annual q
     ((n,d),(n,d*12),"Before account adjustments and relief, due 25th monthly. Prefunding deduction limit disregarded."))⟩
def reserved : Article "US:9705" :=
  ⟨onFacts initialAmount⟩
def assignments : Article "US:9706" :=
  ⟨onFacts (fun x : Nat × Bool => reassess x.1 x.2)⟩
def exclusiveCoal : Article "US:9708" :=
  ⟨direct (fun whenArising : Date => whenArising.stamp≥19930201)
    (fun _ => "Combined Fund contribution liabilities determined exclusively under chapter 99.")⟩
def employerPlan : Article "US:9711" :=
  ⟨onFacts employer⟩
def alternatePlan : Article "US:9712" :=
  ⟨onFacts plan1992⟩
def claims : Article "US:9721" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
   (fun (_requiredByChapter,_mining402hContribution) => "Apply ERISA 4301 like a withdrawal-liability claim.")⟩
def disregard : Article "US:9722" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
   let (principalPurposeAvoiding99,withDeal,withoutDeal) := q
   if principalPurposeAvoiding99 then (true,withoutDeal) else (false,withDeal))⟩
end TaxLaw.AgencyFunds
