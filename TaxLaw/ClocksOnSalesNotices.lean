import TaxLaw.SpecialNotices
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, ToJson, FromJson for DefaultClock, Volunteer, Merchants.Retail, Purchaser, Stored, Former

structure Consent where
  inWriting : Bool
  agreedAt : Nat
  untilExclusive : Nat
  deriving Repr, ToJson, FromJson

/-- Exact instants in one common unit. To extend, agreement must be
    reached strictly before the end of the current period. -/
def agree (endAt : Nat) (c : Consent) :=
  if c.inWriting && c.agreedAt<endAt then max endAt c.untilExclusive else endAt

def successive (original : Nat) (series : List Consent) := series.foldl agree original

def chronologically (previous : Nat) : List Consent → Bool
 | [] => true
 | c::cs => previous≤c.agreedAt && chronologically c.agreedAt cs

theorem no_revival (ends : Nat) (cs : List Consent)
    (expired : ∀ c∈cs, ends≤c.agreedAt) : successive ends cs=ends := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    have cap := expired a (by simp)
    have h : agree ends a=ends := by simp [agree,Nat.not_lt_of_ge cap]
    simpa [successive,h] using ih (fun c hc => expired c (by simp [hc]))

inductive TimingFacts where
  | general (incomeTaxElection : Bool) (facts : DefaultClock)
  | retailer (q : Merchants.Retail)
  | purchaser (q : Purchaser)
  | marketplace (q : Stored)
  | died (liabilityDuringLife properWrittenFiduciaryOrLiableRequest : Bool) (requested : Date)
  | former (q : Former)
  | spouses (q : Posted)
  | consent (end6487Exclusive : Nat) (sequence : List Consent) (proposedAt : Nat)
  deriving Repr, ToJson, FromJson

inductive ClockResult where
  | differentRule
  | no6487Limit
  | serveBy (day : Date)
  | shortWindow (day : Date) (reliefMandatory reliefPermitted swornStatementOutstanding : Bool)
  | after2016 (reachable penaltyWaived : Bool)
  | departed (lastDay : Option Date) (selfAssessedExempt : Bool)
  | useTiming (report : ClockAnswer)
  | agreed (finalExclusive : Nat) (within : Bool)
  deriving Repr, ToJson, DecidableEq

def noticeWindow (k : String) : ProcedureRule TimingFacts ClockResult
  | .general elected q => do
    guard (k=="6487" && q.inQuarter.valid && !q.annualEnding.any (fun d => !d.valid)
           && !q.filed.any (fun d => !d.valid))
    let usual := (defaultEnd q).map ClockResult.serveBy
    return ⟨!elected,usual.isNone,.differentRule,usual.getD .differentRule,.no6487Limit⟩
  | .retailer q => do
    guard (k=="6487.05" && q.first.q.valid)
    let a := fresh q.first && !q.first.here && q.registeredVoluntarily && q.engaged6203
    return ⟨a,q.fraud,.differentRule,.shortWindow (shortTime q.first)
        (excused q.first.cause) false (filingOutstanding q.first.cause),.differentRule⟩
  | .purchaser q => do
    guard (k=="6487.06" && q.first.q.valid)
    let a := fresh q.first && q.first.here && q.voluntarilyFilesIndividualForHereBoughtOutside &&
      !q.previousIndividualOrIncomeTaxUseReport && !q.retailerEngagedHere
    return ⟨a,q.vehicleVesselOrAircraft,.differentRule,.shortWindow (shortTime q.first)
            false q.reliefCauseOrBeyondFound (filingOutstanding q.first.cause),.differentRule⟩
  | .marketplace q => do
    guard (k=="6487.07" && q.sale.valid &&
      !q.appliesAndFinallyPaysUnderAgreement.any (fun d => !d.valid))
    return ⟨earlySeller q,q.sale.stamp<20160401,.differentRule,
               .after2016 true (q.sale.stamp≤20190331),.after2016 false false⟩
  | .died lifetime qualified day => do
    guard (k=="6487.1" && day.valid)
    return .onlyWhen (lifetime && qualified) .differentRule (.serveBy (months day 4))
  | .former q => do
    guard (k=="6487.2" && q.changeOn.valid &&
        !q.noticeUnderCoveredSectionPeriodBegan.any (fun d => !d.valid) &&
        !q.unpaidSelfAssessmentDue.any (fun d => !d.valid))
    let a := q.recordedNaturalGeneralPartner && q.withdrewCreatingNewPersonWithoutNotification
    let (last,removed) := consequences q
    return ⟨a,q.fraudOrIntentOrRetainedSuccessorCorporateOwnership,.differentRule,
         .departed last removed,.differentRule⟩
  | .spouses q => do
    guard (k=="6487.3")
    let z ← (testNotice q).toOption
    return .onlyWhen true .differentRule (.useTiming z)
  | .consent last cs whenServed => do
    guard (k=="6488" && chronologically 0 cs)
    let extended := successive last cs
    return ⟨true,last<extended,.differentRule,.agreed last (whenServed<last),
              .agreed extended (whenServed<extended)⟩

def volunteer (localBuyer : Bool) : Volunteer :=
  ⟨⟨2025,9,28⟩,localBuyer,false,false,true,⟨true,true,false,true,true⟩⟩

def repeatedConsent (signedAt : Nat) :=
  TimingFacts.consent 500 [⟨true,480,650⟩,⟨true,signedAt,790⟩] 700

theorem before_expiry :
  resolve (noticeWindow "6488") (repeatedConsent 649)=some (.agreed 790 true) ∧
  resolve (noticeWindow "6488") (repeatedConsent 650)=some (.agreed 650 false) := by decide +kernel

theorem limits_on_determination (k : String) (x : TimingFacts) (v : ClockResult) :
    resolve (noticeWindow k) x=some v ↔ permits (noticeWindow k) x v :=
  prescribed_effect (noticeWindow k) x v
end TaxLaw.ReturnsAndCollectionLaw
