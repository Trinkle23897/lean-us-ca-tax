import TaxLaw.RecoveredDistribution
namespace TaxLaw.Stamped
open SourceReading Procedure Merchants Lean
def transitDuties (transporterOnCoveredRoads : Bool) (unmarked otherCents : Nat) :=
 transporterOnCoveredRoads && (unmarked>400 || otherCents≥2500)
def announce (equivalent : Nat) := decide (equivalent≥12200)
def plus := California.Statute.plusDays
def claimDue (personalOrMail publication : Option Date) :=
 (personalOrMail.orElse (fun _ => publication)).map (plus 20)
theorem direct_notice_priority (d : Date) (pub : Option Date) :
 claimDue (some d) pub = some (plus 20 d) := rfl
inductive Kind where
 | listing | nonpaidCigarettes | businessCodeMandatory | money | other
inductive Disposal where
 | destroyRecord | depositGeneral | mayDestroyRecord | publicAuction
 deriving Repr,DecidableEq
def disposition (k : Kind) (unsalable : Bool) : Disposal :=
 match k with
 | .listing | .nonpaidCigarettes | .businessCodeMandatory => .destroyRecord
 | .money => .depositGeneral
 | .other => if unsalable then .mayDestroyRecord else .publicAuction
theorem mandatory_rule (canNotSell : Bool) :
 disposition .listing canNotSell=.destroyRecord := rfl
def documentation_30431 : Article "CA:30431" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool =>
    let (transporterRoad,unmarkedSticks,otherProductCents,inVehiclePermit) := q
    let required := transitDuties transporterRoad unmarkedSticks otherProductCents
    (required, required && !inVehiclePermit))⟩
def documentation_30432 : Article "CA:30432" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool =>
    let (transporterRoad,unmarkedSticks,otherProductCents,inVehicleCompleteDocuments) := q
    let required := transitDuties transporterRoad unmarkedSticks otherProductCents
    (required, required && !inVehicleCompleteDocuments))⟩
def reasonable_30435 : Article "CA:30435" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (boardEmployeeCredentials,properLocationPurpose,reasonableMannerAndTime,refused) := q
    let authorized := boardEmployeeCredentials && properLocationPurpose && reasonableMannerAndTime
    (authorized,authorized && refused))⟩
def forfeiture_30436 : Article "CA:30436" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (seized,badTransportation,unpaidWithIntent,loadedMachine,forbiddenMark,directoryViolation) := q
    seized && (badTransportation || unpaidWithIntent || loadedMachine || forbiddenMark || directoryViolation))⟩
def notice_30437 : Article "CA:30437" :=
  ⟨onFacts (fun q : Date × Nat × Nat =>
    let (date,knownClaimants,equivalentSticks) := q
    (knownClaimants,if announce equivalentSticks then some (months date 6) else none))⟩
def recover_30438 : Article "CA:30438" :=
  ⟨onFacts (fun q : Option Date × Option Date × Option Date × Bool =>
    let (directDay,published,verifiedFiled,actionByBoard) := q
    (claimDue directDay published).map (fun d : Date => (d,!(verifiedFiled.any (fun s : Date => s.stamp≤d.stamp)),actionByBoard)))⟩
def finding_30439 : Article "CA:30439" :=
  ⟨onFacts (fun q : Bool × Option Date =>
    let (erroneousOrUnlawful,denialDate) := q
    (erroneousOrUnlawful,denialDate.map (plus 5)))⟩
def suit_30440 : Article "CA:30440" :=
  ⟨onFacts (fun denialMailed : Date => (plus 20 denialMailed,"Sacramento Superior Court"))⟩
def deposit_30441 : Article "CA:30441" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Bool =>
    let (interested,daysAfterSeizure,boardFMVOffered,satisfiedCompliance) := q
    interested && daysAfterSeizure≤20 && boardFMVOffered && satisfiedCompliance)⟩
def action_30442 : Article "CA:30442" :=
  ⟨onFacts (fun q : Bool × Bool × String =>
    let (seized30436,beforeDisposal,seizureCounty) := q
    if seized30436 && beforeDisposal then some seizureCounty else none)⟩
def serve_30443 : Article "CA:30443" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (known,found,personalRegisteredOrCertified,onePublication30437) := q
    if known && found then personalRegisteredOrCertified else onePublication30437)⟩
def answer_30444 : Article "CA:30444" :=
  ⟨onFacts (fun service : Date => plus 20 service)⟩
def default_30445 : Article "CA:30445" :=
  ⟨onFacts (fun q : Bool × Date × Bool =>
    let (answerOnFile,answerPeriodEnd,satisfiedByEvidence) := q
    if answerOnFile then none else some (plus 30 answerPeriodEnd,satisfiedByEvidence))⟩
def hearing_30446 : Article "CA:30446" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (timelyAnswer,deadline) := q
    if timelyAnswer then some (plus 30 deadline,true) else none)⟩
def standing_30447 : Article "CA:30447" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (timelyAnswer,evidenceOfErroneousOrIllegalSeizure,atHearing) := q
    timelyAnswer && evidenceOfErroneousOrIllegalSeizure && atHearing)⟩
def remedy_30448 : Article "CA:30448" :=
  ⟨CivicProperty.institution "Court must determine legality of seizure and order appropriate disposition."⟩
def disposition_30449 : Article "CA:30449" :=
  ⟨onFacts (fun q : Kind × Bool × Nat × Nat =>
    let (kind,unsalable,postingsInCounty,daysBeforeAuction) := q
    (disposition kind unsalable,postingsInCounty≥3 && daysBeforeAuction≥5 && daysBeforeAuction≤10))⟩
end TaxLaw.Stamped
