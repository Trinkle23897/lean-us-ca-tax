import TaxLaw.NonTaxDebtCollection
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive OriginatingCourtCharge where
  | californiaCriminalCourtCharge | restitutionOrder | restitutionFine | finalClientSecurityFundDetermination
  | welfare903_1 | professional6086_10 | professional6086_13 | professional6140_5 | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive CourtReferrer where
  | juvenileOrSuperior | county | state | stateBar | corrections | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure VictimRecovery where
  underCurrentOrFormerJurisdiction : Bool := false
  designatedCountyCollectionForJailOrSupervision : Bool := false
  existingSystem : Bool := false
  countyObjects : Bool := false
  countySaysWillCollect : Bool := false
  entitledVictimNotifiedPreferenceForFTB : Option Bool := none
  governmentAgencyAgreedWithFTB : Bool := false
  authorityForStateOrVictim : Bool := false
  agencyResponsibleForDistributing : Bool := false
  coordinatesOtherCollections : Bool := false
  restitutionFundLawObserved : Bool := false
  deriving Repr, ToJson, FromJson
def reservesCountyCollection (r : VictimRecovery) :=
  r.designatedCountyCollectionForJailOrSupervision && r.existingSystem && r.countyObjects && r.countySaysWillCollect
def victimRecoveryReferral (fromCorrectionsOrCounty : Bool) (r : VictimRecovery) :=
  let permitted := r.entitledVictimNotifiedPreferenceForFTB.getD (!(fromCorrectionsOrCounty && reservesCountyCollection r))
  permitted && r.governmentAgencyAgreedWithFTB && r.authorityForStateOrVictim &&
    r.agencyResponsibleForDistributing && r.coordinatesOtherCollections && r.restitutionFundLawObserved
structure CriminalReferral where
  origin : OriginatingCourtCharge
  referrer : CourtReferrer
  aggregateDueCents : Nat
  lawfulAdministrativeAndRelatedChargesCents : Nat
  guidelinesMinimumCents : Nat
  otherGuidelinesSatisfied : Bool
  delinquentSince : Date
  referralDay : Date
  submittedToFTB : Bool
  writtenNoticeDay : Option Date
  preReferralInterestCents : Nat
  laterAccruedCents : Nat
  paymentsCents : Nat
  victim : VictimRecovery
  interest : ReferralInterest
  levy : Option ReferredLevy
  deriving Repr, ToJson, FromJson
def courtAggregate (q : CriminalReferral) := q.aggregateDueCents+q.lawfulAdministrativeAndRelatedChargesCents
def restitutionWageException (q : CriminalReferral) := q.origin == .restitutionOrder || q.origin == .restitutionFine
def courtAuthority (q : CriminalReferral) :=
  let order := q.origin == .restitutionOrder
  let collecting := q.referrer == .county || q.referrer == .corrections
  let regular := q.referrer != .corrections && q.referrer != .other && !(order && collecting)
  let custodial := order && collecting && q.victim.underCurrentOrFormerJurisdiction
  (regular || custodial) && (!order || victimRecoveryReferral collecting q.victim)
def courtMayRefer (q : CriminalReferral) :=
  q.origin != .other && q.delinquentSince.valid && q.referralDay.valid &&
    (DueProcess.days 90 q.delinquentSince).stamp ≤ q.referralDay.stamp &&
    courtAggregate q ≥ max 10000 q.guidelinesMinimumCents && q.otherGuidelinesSatisfied && courtAuthority q
def courtNotice (q : CriminalReferral) :=
  q.writtenNoticeDay.filter (fun d => d.valid && q.referralDay.stamp ≤ d.stamp)
def courtBalance (q : CriminalReferral) :=
  courtAggregate q + q.preReferralInterestCents + q.laterAccruedCents - q.paymentsCents
def courtReferralRows (src : String) (q : CriminalReferral) : Plan Effect :=
  let r := q.victim
  let order := q.origin == .restitutionOrder
  let debt := courtBalance q
  let permitted := courtMayRefer q
  let referred := permitted && q.submittedToFTB
  let due := referred && (courtNotice q).isSome
  let special := q.referrer == .county || q.referrer == .corrections
  let exemptLevy := restitutionWageException q
  let issued := due && q.levy.all (fun l => (courtNotice q).any (fun d => d.stamp ≤ l.issued.stamp))
  let rows := [
    directRow permitted "An authorized referring body may send this amount to FTB." ++
      [clause q.delinquentSince.valid False (.deadline (DueProcess.days 90 q.delinquentSince)),
       clause permitted False (.cents (courtAggregate q)),
       clause (order && special && !r.underCurrentOrFormerJurisdiction) False
         (.review "Check jurisdiction or other referring authority for this restitution order.")],
    directRow (order && special && reservesCountyCollection r && r.entitledVictimNotifiedPreferenceForFTB != some true)
       "Honor the designated county's existing system, objection and undertaking to collect.",
    directRow (order && r.entitledVictimNotifiedPreferenceForFTB.isSome)
       "Honor the entitled victim's agency preference communicated to corrections or the designated county agency.",
    directRow true "Apply referral criteria.",
    directRow (q.lawfulAdministrativeAndRelatedChargesCents > 0) "Authorized government additions from the offense, trial or conviction count as court-imposed.",
    directRow (order && r.governmentAgencyAgreedWithFTB) "FTB-agreed government referrer of the restitution order. All four conditions apply.",
    directRow (order && r.authorityForStateOrVictim) "Authorized to collect for state or victim.",
    directRow (order && r.agencyResponsibleForDistributing) "Responsible for appropriate distributions.",
    directRow (order && r.coordinatesOtherCollections) "Coordinate related collection activities.",
    directRow (order && r.restitutionFundLawObserved) "Observe Restitution Fund reimbursement law.",
    directRow true "FTB sets criteria including a minimum. Aggregate threshold in cents." ++ [clause True False (.cents (max 10000 q.guidelinesMinimumCents))],
    directRow true "FTB and the Judicial Council seek resources for referrals from all 58 counties or superior courts.",
    directRow due "Upon written notice the debt including pre-referral interest is final. FTB collects as delinquent personal income tax, including earnings withholding." ++
      [clause due False (.cents debt),
       clause (q.levy.isSome && !issued) False (.review "Verify lawful referral and written notice before enforcement.")],
    incorporatedParts referred,referredAgencyPowers referred,preserveTaxMission,
    referralInterestRow referred q.interest,separateFromIncome referred]
  ⟨src,rows ++ referredLevyRows (issued && !exemptLevy) debt q.levy ++
    [directRow (due && exemptLevy) "Subdivision (h)'s special limits exclude restitution orders and fines. Other applicable limits require separate review."]⟩
def courtChargeCase : CriminalReferral :=
  ⟨.californiaCriminalCourtCharge,.county,10000,0,0,true,⟨2025,4,1⟩,⟨2025,6,30⟩,true,
    some ⟨2025,7,15⟩,250,0,0,{},interestReferralCase,some referredLevyExample⟩
set_option maxRecDepth 6000 in
theorem court_referral_thresholds :
    courtMayRefer courtChargeCase ∧ !courtMayRefer {courtChargeCase with aggregateDueCents := 9999} ∧
    !courtMayRefer {courtChargeCase with referralDay := ⟨2025,6,29⟩} ∧
    restitutionWageException {courtChargeCase with origin := .restitutionFine} := by decide +kernel
theorem victim_choice_and_authority :
    let r : VictimRecovery := ⟨true,true,true,true,true,none,true,true,true,true,true⟩
    !victimRecoveryReferral true r ∧
    victimRecoveryReferral true {r with entitledVictimNotifiedPreferenceForFTB := some true} ∧
    !victimRecoveryReferral true {r with entitledVictimNotifiedPreferenceForFTB := some true, agencyResponsibleForDistributing := false} :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
