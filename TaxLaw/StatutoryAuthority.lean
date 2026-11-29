import TaxLaw.FamilyInterest
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
structure RuleDates where
  enactment : Date
  filedRegister : Date
  issued : Date
  relevantPreliminaryFilingForFinal : Option Date
  publicSubstantialNotice : Option Date
  yearEnd : Date
  retroactivityForAbuseOrDefectDirected : Bool
  internalPoliciesPracticesOrProcedures : Bool
  supersedingLegislativeGrantUsed : Bool
  authorizedTaxpayerElection : Bool
def eventWithin18 (e d : Date) : Bool := e.stamp ≤ d.stamp && d.stamp ≤ (months e 18).stamp
def defaultBar (r : RuleDates) : Bool :=
  let after := fun d : Date => decide (r.yearEnd.stamp < d.stamp)
  after r.filedRegister && r.relevantPreliminaryFilingForFinal.all after &&
    r.publicSubstantialNotice.all after
def earlierRule (x : RuleDates) : Bool :=
  eventWithin18 x.enactment x.filedRegister || eventWithin18 x.enactment x.issued ||
  x.retroactivityForAbuseOrDefectDirected || x.internalPoliciesPracticesOrProcedures ||
  x.supersedingLegislativeGrantUsed || x.authorizedTaxpayerElection
def barred (x : RuleDates) := defaultBar x && !earlierRule x
theorem public_notice (x : RuleDates) (n : Date) (h : x.publicSubstantialNotice = some n)
    (k : n.stamp ≤ x.yearEnd.stamp) : barred x=false := by
  simp [barred,defaultBar,h,Nat.not_lt.mpr k]

structure Assistance where
  application : Bool
  immediateThreat : Bool
  accountDelayDays : Nat
  significantCostsOrEnduringOrIrreparableInjury : Bool
  advocateFindsActualOrImminentHardshipCaused : Bool
  otherRegulatoryCriteria : Bool
def advocate (x : Assistance) :=
 (x.immediateThreat || x.accountDelayDays>30 || x.significantCostsOrEnduringOrIrreparableInjury,
  x.application && (x.advocateFindsActualOrImminentHardshipCaused || x.otherRegulatoryCriteria),
  "Action absent application not precluded.")
inductive Nonbinding where
 | seeCrossReference | titlePlacement | contentsOrOutline
def interpretiveEffect : Nonbinding → Bool := fun _ => false
theorem no_effect_from_pointer (k : Nonbinding) : interpretiveEffect k=false := rfl
def enforceTitle : Article "US:7801" :=
  ⟨direct (fun assignedByExpressLawElsewhere : Bool => !assignedByExpressLawElsewhere)
    (fun _ => "Treasury Secretary administers and enforces or supervises.")⟩
def oversightQuorum : Article "US:7802" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
   let (present,voting,affirmative) := q
   affirmative≤voting && voting≤present && present≤9 && present≥5 && 2*affirmative>voting)⟩
def commissionerTerm : Article "US:7803" :=
  ⟨onFacts (fun termIndexFrom1997 : Nat =>
    let year := 1997+5*termIndexFrom1997
    ((⟨year,11,13⟩ : Date), (⟨year+5,11,12⟩ : Date),"Remainder only for interim appointment. President may remove at will."))⟩
def internalPersonnel : Article "US:7804" :=
  ⟨direct (fun contraryDirection : Bool => !contraryDirection)
    (fun _ => "Commissioner may employ appropriate number for administration.")⟩
def retroactivityBar : Article "US:7805" :=
  ⟨onFacts barred⟩
def editorialPointers : Article "US:7806" :=
  ⟨onFacts interpretiveEffect⟩
def oldRegulation : Article "US:7807" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && !q.2.2)
   (fun (_immediatelyInEffectBeforeEnactment,_couldBePrescribedUnderDependentSection,_alreadyPromulgated) =>
       "Apply as if promulgated.")⟩
def depositary : Article "US:7808" :=
  ⟨onFacts (fun state : String => (state,"Secretary may designate one or more depositaries."))⟩
def treasuryReceipts : Article "US:7809" :=
  ⟨direct (fun q : Bool × Nat => !q.1)
   (fun (_exceptionSubBSubC63067651765276547810,gross) => ("Pay daily into Treasury",gross))⟩
def revolvingFund : Article "US:7810" :=
  ⟨direct (fun necessarySecretaryRealtyRedemptionExpense : Bool => necessarySecretaryRealtyRedemptionExpense)
   (fun _ => "Fund available without fiscal year limitation for 7425(d) or 28 USC 2410.")⟩
def assistanceOrder : Article "US:7811" :=
  ⟨onFacts advocate⟩
def criticalPosition : Article "US:7812" :=
  ⟨direct (fun q : Bool × Date => q.1 && q.2.valid2025)
   (fun (_criticalToIRSIT,day) => decide (day.month ≤ 9))⟩
def initialYears : Article "US:7851" :=
  ⟨onFacts (fun q : Date × Date => let (chOneTwoSixBegin,ending) := q
    chOneTwoSixBegin.year > 1953 && ending.stamp > (⟨1954,8,16⟩ : Date).stamp)⟩
def severability : Article "US:7852" :=
  ⟨direct (fun provisionOrApplicationInvalidated : Bool => provisionOrApplicationInvalidated)
    (fun _ => "Other provisions and applications unaffected.")⟩
def tribalGift : Article "US:7871" :=
  ⟨direct (fun q : Bool × String => q.1 && ["170","2055","2106(a)(2)","2522"].contains q.2)
    (fun (_qualifiedTribalGovernmentOrSubdivision,_) => "Treat as State to determine deductibility and amount.")⟩
def fishingRights : Article "US:7873" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1)
    (fun (_recognizedFishingRightsRelatedActivity,memberOrQualifiedEntityIncome,
         memberServicesForOtherMemberOrQualifiedEntity) =>
          (memberOrQualifiedEntityIncome,memberServicesForOtherMemberOrQualifiedEntity))⟩
end TaxLaw.Examination
