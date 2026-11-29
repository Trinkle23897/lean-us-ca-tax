import TaxLaw.ChangedPair
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
structure Workload where
  federalIndividualEstateTrustReasonablyExpectedForFirm : Nat
  federallyFiledByPreparer : Bool
  usExclusionOrGrantedWaiver : Bool
  caMaximumTimelyOriginalsFiledSince2003 : Nat
  caPreviousCalendarYearIndividualOriginalsPrepared : Nat
  caMandateContinuing : Bool
  caAtLeastOneAcceptableSoftwareReturnCurrentYear : Bool
  caAcceptableOriginal : Bool
  caDocumented8454OptOutOrReasonableCause : Bool
  deriving Repr,ToJson,FromJson
def usElectronic (w : Workload) :=
  w.federallyFiledByPreparer && w.federalIndividualEstateTrustReasonablyExpectedForFirm>10 &&
   !w.usExclusionOrGrantedWaiver
def caElectronic (w : Workload) :=
  w.caPreviousCalendarYearIndividualOriginalsPrepared > 25 &&
    (w.caMandateContinuing ||
     (w.caAtLeastOneAcceptableSoftwareReturnCurrentYear && w.caMaximumTimelyOriginalsFiledSince2003 > 100)) &&
    w.caAcceptableOriginal
theorem small_prior (w : Workload) (small : w.caPreviousCalendarYearIndividualOriginalsPrepared ≤ 25) :
    caElectronic w = false := by simp [caElectronic,Nat.not_lt.mpr small]
def media : Article "US:6011" := ⟨onFacts usElectronic⟩
def stateMedia : Article "CA:18621.9" := ⟨onFacts caElectronic⟩
def annualMedium : Article "CA:18621.10" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (acceptable,usedSoftware,annualWaiverGranted) := q
    acceptable && usedSoftware && !annualWaiverGranted)⟩
def barredSoftware : Article "CA:18621.7" :=
  ⟨direct (fun requiresConsent17530_5 : Bool => requiresConsent17530_5)
     (fun _ => "FTB must refuse e-filing approval.")⟩
def eFiled : Article "CA:18621.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (prescribedForm,correctFilerSignedDeclaration) := q
    prescribedForm && correctFilerSignedDeclaration)⟩
def fraudulent : Article "CA:18626" :=
  ⟨direct (fun x : Bool => x) (fun _electronic => "Included in Chapter 9 return definition.")⟩
def preparerPeriodEnd (d : Date) : Date := ⟨if d.month < 7 then d.year else d.year+1,6,30⟩
def employerReturn : Article "US:6060" :=
  ⟨direct (fun q : Date × Bool × Bool => q.2.1 && !q.2.2)
     (fun (d,_employsIncludingSelfForOtherPersons,_regulatoryException) =>
        (preparerPeriodEnd d,"Name, taxpayer number and place of work of each preparer employed."))⟩
def retainEnd (periodDay : Date) := months (preparerPeriodEnd periodDay) 36
def copyDuty (presented periodDay : Date) :=
  (presented, retainEnd periodDay, "Completed copy by presentation for signature. Retain copy or list, allow inspection.")
def assembled : Article "US:6107" := ⟨onFacts (fun q : Date × Date => copyDuty q.1 q.2)⟩
def copyState : Article "CA:18625" := ⟨assembled.rule⟩
theorem july_changes :
    retainEnd ⟨2026,6,30⟩ = ⟨2029,6,30⟩ ∧ retainEnd ⟨2026,7,1⟩ = ⟨2030,6,30⟩ := by decide +kernel
structure MediaReview where
  filer : Workload
  dayWithinVerifiedReturnPeriod : Date
  oneIndividualInBothNoSpecialRuleOrOtherPreparer : Bool
  deriving Repr,ToJson,FromJson
structure Files where
  federalElectronic : Bool
  caStatutoryPreparersRule : Bool
  caElectronicAfter8454 : Bool
  retainCopyOrListThrough : Date
  deriving Repr,DecidableEq,ToJson
def inspectRule (x : MediaReview) : Except String Files := do
  let w := x.filer
  if !x.oneIndividualInBothNoSpecialRuleOrOtherPreparer || !x.dayWithinVerifiedReturnPeriod.valid ||
      x.dayWithinVerifiedReturnPeriod.year != 2026 ||
      (w.caMandateContinuing && w.caMaximumTimelyOriginalsFiledSince2003≤100) then
    throw "One 2025 personal return. Check regulatory exclusions, opt-out, history and dates."
  return ⟨usElectronic w,caElectronic w,caElectronic w && !w.caDocumented8454OptOutOrReasonableCause,
    retainEnd x.dayWithinVerifiedReturnPeriod⟩
def recordSet (n m prior : Nat) (july paper : Bool) : MediaReview :=
  ⟨⟨n,true,false,m,prior,m>100,true,true,paper⟩,if july then ⟨2026,7,1⟩ else ⟨2026,6,30⟩,true⟩
end TaxLaw.ReturnsData
