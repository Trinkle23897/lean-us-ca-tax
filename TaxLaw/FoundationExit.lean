import TaxLaw.CharitySupport

namespace TaxLaw.TaxExempt
open SourceReading Lean

structure Donor where
  creatorOfTrust : Bool
  everSubstantial : Bool
  personContributionsFMV : Nat
  attributedSpouseFMV : Nat
  totalThroughGiftYear : Nat
  yearsWithoutRelatedContributionsOrManagement : Nat
  secretaryInsignificantIncludingAppreciation : Bool

def substantialDonor (s : Donor) :=
  let given := s.personContributionsFMV+s.attributedSpouseFMV
  (s.creatorOfTrust || s.everSubstantial || (5000 < given && s.totalThroughGiftYear < 50*given)) &&
    !(10 ≤ s.yearsWithoutRelatedContributionsOrManagement && s.secretaryInsignificantIncludingAppreciation)

structure Termination where
  excessWillfulActionChapter42 : Bool
  voluntarilyNotifiedIRS : Bool
  imposedBySecretaryNotice : Bool
  allNetToFederalClass : Bool
  allNetToStateClassExempt : Bool
  minimumMonthsEachBeforeDistribution : Nat
  public509a123FromYearStartMonths : Nat
  advanceAndAfterSatisfactoryProof : Bool
  stateNoticeOrAGOrder : Bool
  publicStatusAndFederalNoticeCopiedToFTB : Bool
  correctiveActionCertified : Bool
  recordedBenefit : Nat
  netFirstDay : Nat
  netLastDay : Nat
  amountAbated : Nat
  paid : Nat
  fullyEstablishedFoundationFactsNoTransitionYear : Bool
  deriving Repr, ToJson, FromJson

def distributed (ca : Bool) (x : Termination) :=
  (if ca then x.allNetToStateClassExempt else x.allNetToFederalClass) &&
    x.minimumMonthsEachBeforeDistribution ≥ 60
def ordinaryConversion (x : Termination) :=
  !x.excessWillfulActionChapter42 && (distributed false x ||
    (x.public509a123FromYearStartMonths ≥ 60 && x.advanceAndAfterSatisfactoryProof))
def specialConversion (q : Termination) :=
  !ordinaryConversion q && (q.voluntarilyNotifiedIRS ||
    (q.excessWillfulActionChapter42 && q.imposedBySecretaryNotice))
def terminationLevy (q : Termination) :=
  if specialConversion q then min q.recordedBenefit (max q.netFirstDay q.netLastDay) else 0
def outstanding (q : Termination) := terminationLevy q - q.paid - q.amountAbated
def endedUS (u : Termination) :=
  ordinaryConversion u || (specialConversion u && outstanding u == 0)
def endedCA (u : Termination) :=
  distributed true u || u.publicStatusAndFederalNoticeCopiedToFTB ||
    u.stateNoticeOrAGOrder || endedUS u
def exitValid (s : Termination) :=
  s.fullyEstablishedFoundationFactsNoTransitionYear &&
  s.paid+s.amountAbated ≤ terminationLevy s &&
    (s.amountAbated == 0 || distributed false s || s.correctiveActionCertified)
structure Exit where
  automaticFederal : Bool
  section507c : Nat
  outstandingUS : Nat
  endedFederal : Bool
  endedCalifornia : Bool
  deriving Repr, ToJson, DecidableEq

def exitFinding (s : Termination) : Exit :=
  ⟨ordinaryConversion s,terminationLevy s,outstanding s,endedUS s,endedCA s⟩
def terminate (s : Termination) : Except String Exit :=
  if exitValid s then .ok (exitFinding s) else
    .error "Confirm §507 benefit, covered acts, asset dates, IRS determination, state filings and authority for any unpaid portion abated."
def endFoundation : Article "US:507" := ⟨direct exitValid exitFinding⟩
def caTermination : Article "CA:23707" := ⟨direct exitValid endedCA⟩

theorem levy_ceiling (q : Termination) :
    terminationLevy q ≤ max q.netFirstDay q.netLastDay ∧
    terminationLevy q ≤ q.recordedBenefit := by unfold terminationLevy; split <;> omega
theorem no_unpaid_conversion (q : Termination) (h : specialConversion q) (due : outstanding q > 0) :
    !endedUS q := by simp_all [endedUS,specialConversion]; omega

def foundationTransfer (months : Nat) (willful := false) (abatement := 0) : Termination :=
  ⟨willful,true,false,true,true,months,0,false,false,false,false,150000,100000,0,abatement,0,true⟩
theorem month_and_abate :
    (exitFinding (foundationTransfer 59)).section507c = 100000 ∧
    (exitFinding (foundationTransfer 60)).section507c = 0 ∧
    !(exitFinding (foundationTransfer 60 true)).endedFederal ∧
    (exitFinding (foundationTransfer 60 true)).endedCalifornia ∧
    (exitFinding (foundationTransfer 60 true 100000)).endedFederal := by decide +kernel

theorem spouse_and_continuing_status :
    !substantialDonor ⟨false,false,3000,3000,300000,0,false⟩ ∧
    substantialDonor ⟨false,false,3001,3000,300000,0,false⟩ ∧
    substantialDonor ⟨false,true,3001,3000,990000,10,false⟩ ∧
    !substantialDonor ⟨false,true,3001,3000,990000,10,true⟩ := by decide +kernel
end TaxLaw.TaxExempt
