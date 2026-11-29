import TaxLaw.FailureToPay
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
structure Document where
  willful : Bool
  coveredSubscribedUnderPerjury : Bool
  personallyDoubtsMaterialTruth : Bool
  coveredAssistanceMakingOrPresenting : Bool
  fraudulentOrMateriallyFalse : Bool
  principalKnowledgeOrConsent : Bool
  corporation : Bool
  deriving Repr,ToJson,FromJson
def signedPersonally (x : Document) :=
  x.willful && x.coveredSubscribedUnderPerjury && x.personallyDoubtsMaterialTruth
def participated (x : Document) :=
  x.willful && x.coveredAssistanceMakingOrPresenting && x.fraudulentOrMateriallyFalse
def commonViolation (x : Document) := signedPersonally x || participated x
def limits (us : Bool) (x : Document) : Printed :=
  if us then stated (if x.corporation then 500000 else 100000) 36 true
  else ⟨if x.corporation then 200000 else 50000,none,true⟩
def perjuryUS : Article "US:7206" := ⟨direct commonViolation (limits true)⟩
def perjuryCA : Article "CA:19705" := ⟨direct commonViolation (limits false)⟩
theorem not_imputed (x : Document) (vote : Bool) :
    participated {x with principalKnowledgeOrConsent:=vote}=participated x := rfl
theorem accident (x : Document) (h : x.willful=false) :
    commonViolation x = false := by simp [commonViolation,signedPersonally,participated,h]
def materialDelivery : Article "US:7207" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1)
    (fun (_deliveredToSecretaryWillfully,_knowsMaterialFalsityOrFraud,corporate) =>
       stated (if corporate then 50000 else 10000) 12)⟩
structure Authorized where
  jointReturnPhysicalDiseaseOrInjury : Bool
  spouseConsentsOrally : Bool
  signedInCorrectCapacityAndOwnRight : Bool
  datedSignedStatementAttached : Bool
  namesReturnYearCauseConsentAndResponsibility : Bool
def satisfiesException (x : Authorized) :=
  x.jointReturnPhysicalDiseaseOrInjury && x.spouseConsentsOrally &&
    x.signedInCorrectCapacityAndOwnRight && x.datedSignedStatementAttached &&
    x.namesReturnYearCauseConsentAndResponsibility
def spouseSignature : Article "CA:19701.5" :=
  ⟨direct (fun x : Bool × Authorized => x.1 && !satisfiesException x.2)
    (fun (_purportedSpousalSignatureOrEFilingWithoutOtherAuthorization,_) =>
      (stated 5000 12 true,"Same act punishable here and under Penal Code. Do not punish twice."))⟩
structure Duty where
  coveredDefault : Bool
  reasonableDoubtAboutDutyOrPersonShown : Bool
  failureBeyondControlShown : Bool
  groundSolelyNoFundsImmediatelyAfterWages : Bool
  deriving Repr,ToJson,FromJson
def noDefense (x : Duty) :=
  x.coveredDefault && !x.reasonableDoubtAboutDutyOrPersonShown &&
    (!x.failureBeyondControlShown || x.groundSolelyNoFundsImmediatelyAfterWages)
def trustUS : Article "US:7215" := ⟨direct noDefense (fun _ => stated 5000 12 true)⟩
def trustCA : Article "CA:19713" := ⟨trustUS.rule⟩
theorem independent_doubt (x : Duty) (doubt : x.reasonableDoubtAboutDutyOrPersonShown) :
   noDefense x=false := by simp [noDefense,doubt]
def venueIfNoOther : Article "CA:19707" :=
  ⟨onFacts (fun q : Option String × Option String =>
    let (inStateResidenceOrPrincipalBusiness,criminalAlternativeUnderPenalCode) := q
    (inStateResidenceOrPrincipalBusiness.getD "Sacramento",criminalAlternativeUnderPenalCode))⟩
def prepared : Article "CA:19712" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1 && q.2.1<q.2.2)
    (fun (_preparerEndorsedOrNegotiatedCoveredWarrant,_advanced,_amount) => stated 1000 12 true)⟩
def unreasonable : Article "CA:19714" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 || q.2.1 || q.2.2)
     (fun (_primarilyDelay,_groundlessOrFrivolous,_unreasonableFailureToPursue) => ("Penalty ceiling",5000))⟩
def restrainCA : Article "CA:19715" :=
  ⟨direct (fun q : Nat × Bool × Bool => [19173,19174,19177,19178].contains q.1 && q.2.1 && q.2.2)
     (fun (_penaltyProvision,_specifiedConductFound,_appropriateToPreventRecurrence) => "Court may enjoin.")⟩
def oldStatement : Article "CA:19718" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && !q.2.2)
    (fun (_historicalLegalizationWindow,_qualifiedRequestedWageStatement,_preMay1987OrIndependentDiscoveryOrOtherExclusion) =>
       "Immunity here limited to disclosed facts and statutory time.")⟩
def suspended : Article "CA:19719" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_exercisingDespiteCoveredSuspension,_permittedInsurerOrCounselDefense) => (250,stated 1000 12))⟩
def refundConduct : Article "CA:19720" :=
  ⟨direct (fun knowinglyProhibitedRefundActivity : Bool => knowinglyProhibitedRefundActivity)
    (fun _ => (5000,stated 10000 12 true))⟩
def aggravated : Article "CA:19721" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && q.2.2)
     (fun (_knowingCoveredRefundConduct,_willful,_intentToDefraud) =>
       (10000,stated 50000 12 true,"State prison alternative."))⟩
def restitution : Article "CA:19722" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1)
    (fun (_courtCriminalCoveredRestitution,lawfulRate,s19521) =>
     (max lawfulRate s19521,"No ordinary credit, refund or §19255 limit."))⟩
end TaxLaw.Proceedings
