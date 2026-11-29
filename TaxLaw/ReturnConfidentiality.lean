import TaxLaw.FiledStatements
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
inductive Standard where
  | absent | negligence | knowing | grossNegligence | willful
  deriving Repr,DecidableEq,ToJson,FromJson
structure Exposure where
  employeeOrOfficerUS : Bool
  violation6103 : Bool
  violation6104c : Bool
  fault : Standard
  goodFaithErroneous6103Interpretation : Bool
  requestedByTaxpayer : Bool
  discovered : Date
  filedInDistrictCourt : Date
  actsFoundLiableIfCovered : Nat
  actualDamage : Nat
  punitiveIfPermittedAndAwarded : Nat
  costs : Nat
  qualifies7430c4Aii : Bool
  reasonableAttorneysFees : Nat
  prevailing : Bool
  criminalIndictmentOrInformation7431e : Bool
  agencyProposesDisciplineSecretaryAware : Bool
  deriving Repr,ToJson,FromJson
def civil (x : Exposure) :=
   (x.violation6103 || (!x.employeeOrOfficerUS && x.violation6104c)) &&
   x.fault != .absent && !x.goodFaithErroneous6103Interpretation && !x.requestedByTaxpayer
def fee (x : Exposure) :=
   if x.qualifies7430c4Aii && (!x.employeeOrOfficerUS || x.prevailing) then x.reasonableAttorneysFees else 0
def punitive (x : Exposure) :=
   if x.fault==.grossNegligence || x.fault==.willful then x.punitiveIfPermittedAndAwarded else 0
def damages (x : Exposure) :=
   max (1000*x.actsFoundLiableIfCovered) (x.actualDamage + punitive x) + x.costs + fee x
structure Disclosure where
  defendantHere : Option String
  nominalLimit : Date
  timely : Bool
  civilDamagesHereIfProven : Option Nat
  notifyTaxpayer : Bool
  deriving DecidableEq,Repr,ToJson
def disclosure (x : Exposure) : Disclosure :=
  let d := months x.discovered 24
  let ok := civil x
  let t := decide (x.filedInDistrictCourt.stamp≤d.stamp)
  ⟨if ok then some (if x.employeeOrOfficerUS then "United States" else "person") else none,
    d,t,if ok && t && x.actsFoundLiableIfCovered>0 then some (damages x) else none,
    x.criminalIndictmentOrInformation7431e || x.agencyProposesDisciplineSecretaryAware⟩
def notifiedDamages : Article "US:7431" := ⟨onFacts disclosure⟩
theorem damages_floor (x : Exposure) : 1000*x.actsFoundLiableIfCovered+x.costs ≤ damages x := by
   unfold damages; omega
theorem notice_even_after (x : Exposure) (over : (months x.discovered 24).stamp < x.filedInDistrictCourt.stamp)
    (admin : x.agencyProposesDisciplineSecretaryAware) :
    (disclosure x).civilDamagesHereIfProven = none ∧ (disclosure x).notifyTaxpayer=true := by
  simp [disclosure,Nat.not_le.mpr over,admin]
structure Unlawful where
  coveredPersonDataAndUse : Bool
  specificallyAuthorized : Bool
  willful : Bool
  isUSEmployee : Bool
def prohibited (x : Unlawful) := x.coveredPersonDataAndUse && !x.specificallyAuthorized
def privateRule (disclosed : Bool) :=
  direct (fun q : Unlawful => prohibited q && q.willful) (fun q =>
    (if disclosed then stated 5000 60 true else stated 1000 12 true,q.isUSEmployee))
def federalDisclosure : Article "US:7213" := ⟨privateRule true⟩
def inspection : Article "US:7213A" := ⟨privateRule false⟩
def agencyDisclosure : Article "CA:19542" :=
  ⟨direct prohibited (fun _ => "Misdemeanor.")⟩
def caNotification (knownQualifiedIncident chargesForUnauthorizedInspectionOrDisclosure : Bool) :=
  knownQualifiedIncident && chargesForUnauthorizedInspectionOrDisclosure
def examining : Article "CA:19542.1" :=
  ⟨onFacts (fun q : Unlawful × Bool × Bool × Bool =>
     let (x,unwarrantedDisclosureOrUse,known,charged) := q
     let covered := prohibited x && (x.willful || unwarrantedDisclosureOrUse)
     (covered,caNotification (covered && known) charged))⟩
def softwarePrivate : Article "CA:19542.3" :=
  ⟨direct (fun willfullyBroke195045DivulgenceRule : Bool => willfullyBroke195045DivulgenceRule)
    (fun _ => (stated 5000 12 true,"State prison alternative."))⟩
def preparer : Article "US:7216" :=
  ⟨direct (fun q : Bool × Bool × Bool × Bool => q.1 && q.2.1 && !q.2.2.1)
    (fun (_qualifyingPreparerAndInformation,_knowingOrRecklessDisclosureOrOtherUse,
       _codeCourtStatePreparationOrRegulatoryException,aggravated6713b) =>
          stated (if aggravated6713b then 100000 else 1000) 12 true)⟩
structure FraudulentReturn where
  willfulFraudInformationPurportedPaymentToOther : Bool
  filed : Date
  reasonableDiscovery : Date
  proximateLoss : Nat
  courtCosts : Nat
  discretionaryFees : Nat
def minimumAward : Article "US:7434" :=
  ⟨direct FraudulentReturn.willfulFraudInformationPurportedPaymentToOther (fun q =>
     (Remedy.laterDate (months q.filed 72) (months q.reasonableDiscovery 12),
      max 5000 (q.proximateLoss+q.courtCosts+q.discretionaryFees)))⟩
structure Incident where
  federal : Exposure
  knownStateViolation : Bool
  specifiedCACharges : Bool
  noExtensionsAndSeparateFindingsConfirmed : Bool
  deriving Repr,ToJson,FromJson
structure IncidentResult where
  us : Disclosure
  caNoticeHere : Bool
  deriving Repr,DecidableEq,ToJson
def breach (q : Incident) : Except String IncidentResult :=
  if !q.noExtensionsAndSeparateFindingsConfirmed || !q.federal.discovered.valid2025 ||
      !q.federal.filedInDistrictCourt.valid || q.federal.filedInDistrictCourt.stamp<q.federal.discovered.stamp then
    .error "Require separate findings, deemed filings and actual discovery in 2025."
  else .ok ⟨disclosure q.federal,caNotification q.knownStateViolation q.specifiedCACharges⟩
def breachCase (level : Standard) (late charged : Bool) : Incident :=
  let x : Exposure := ⟨true,true,false,level,false,false,⟨2025,2,22⟩,⟨2027,2,if late then 23 else 22⟩,
         3,1800,5500,200,true,500,false,charged,true⟩
  ⟨x,true,charged,true⟩
end TaxLaw.Proceedings
