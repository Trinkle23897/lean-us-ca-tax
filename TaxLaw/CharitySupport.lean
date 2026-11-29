import TaxLaw.ElectedCharity

namespace TaxLaw.TaxExempt
open SourceReading Lean

structure Support where
  totalDollars : Nat -- adjusted support under §509(d)
  eligibleGiftsAndMembership : Nat
  eligibleActivityGrossByPayer : List Nat
  grossInvestment : Nat
  unrelatedTaxableForTest : Nat
  tax511OnThatIncome : Nat
  deriving Repr, ToJson, FromJson

def creditedCents (s : Support) :=
  let perPayerCents := max 500000 s.totalDollars
  100*s.eligibleGiftsAndMembership +
    (s.eligibleActivityGrossByPayer.map (fun v => min (100*v) perPayerCents)).sum

def privateCents (s : Support) :=
  100*(s.grossInvestment + (s.unrelatedTaxableForTest-s.tax511OnThatIncome))

structure Mix where
  totalCents : Nat
  publicCents : Nat
  investmentAndUnrelatedCents : Nat
  deriving Repr, ToJson, DecidableEq

def mix (all : List Support) : Mix :=
  ⟨100*(all.map Support.totalDollars).sum,(all.map creditedCents).sum,(all.map privateCents).sum⟩
def publicTest (m : Mix) :=
  m.totalCents < 3*m.publicCents && 3*m.investmentAndUnrelatedCents ≤ m.totalCents

theorem asymmetric_thirds (total publicPart passive : Nat) :
    (3*publicPart = total → !publicTest ⟨total,publicPart,passive⟩) ∧
    (3*passive = total → total < 3*publicPart → publicTest ⟨total,publicPart,passive⟩) := by
  simp [publicTest]; omega

structure SupportPeriod where
  current : Support
  previousFiveMostRecentFirst : List Support
  otherPublicExclusion : Bool
  wasPrivateNotTerminated : Bool
  noEarlyYearsOrOtherTestsAmountsApproved : Bool
  deriving Repr, ToJson, FromJson
structure PublicFinding where
  currentPeriod : Mix
  priorPeriod : Mix
  qualifies509a2 : Bool
  privateFoundationInBoth : Bool
  deriving Repr, ToJson, DecidableEq

def supportNow (z : SupportPeriod) : PublicFinding :=
  let c := mix (z.current :: z.previousFiveMostRecentFirst.take 4)
  let p := mix z.previousFiveMostRecentFirst
  let passes := publicTest c || publicTest p
  ⟨c,p,passes,z.wasPrivateNotTerminated || !(z.otherPublicExclusion || passes)⟩

def usablePeriod (z : SupportPeriod) :=
  z.noEarlyYearsOrOtherTestsAmountsApproved && z.previousFiveMostRecentFirst.length == 5 &&
    (z.current :: z.previousFiveMostRecentFirst).all (fun y =>
      100*(y.eligibleGiftsAndMembership + y.eligibleActivityGrossByPayer.sum) +
        privateCents y ≤ 100*y.totalDollars)
def supportRun (z : SupportPeriod) : Except String PublicFinding :=
  if usablePeriod z then .ok (supportNow z) else
    .error "Establish six years of common adjusted support, other classifications, §4946 exclusions, §507 history and UBIT allocation."
def publicSupport : Article "US:509" := ⟨direct usablePeriod supportNow⟩
def caClass : Article "CA:23709" := ⟨publicSupport.rule⟩

def activityReceipts (split : Bool) : SupportPeriod :=
  let single : Support := ⟨120000,35000,[15000],40000,0,0⟩
  ⟨{single with eligibleActivityGrossByPayer := if split then [13000,2000] else [15000]},
    List.replicate 5 single,false,false,true⟩

theorem payer_cap_changes_result :
    (supportNow (activityReceipts false)).privateFoundationInBoth ∧
    !(supportNow (activityReceipts true)).privateFoundationInBoth := by decide +kernel

structure Charter where
  churchIncludesAuxiliaries : Bool
  discretionaryNoticeExclusion : Bool
  foundation : Bool
  normallyGross : Nat
  organizedAfter19691009 : Bool
  applicationValidForPeriod : Bool
  usNonPrivateNotice : Bool
  caNonPrivateNotice : Bool
  federalRecognition : Bool
  stateRecognition : Bool
  trust4947 : Bool
  charterRequiresDistributionsAndBarsConflictsExcessHoldingsAndJeopardy : Bool
  charterForbidsTaxableSpending : Bool
  federalRequirementsDeterminedMet : Bool
  terminationTaxImposed : Bool
  entireUnpaidAbated : Bool
  giftAfterNotice : Bool
  substantialInActionYearOrLater : Bool

def exceptNotice (ca : Bool) (p : Charter) :=
  p.churchIncludesAuxiliaries || p.discretionaryNoticeExclusion ||
    (!p.foundation && (ca || p.normallyGross ≤ 5000))

def presumed (ca : Bool) (p : Charter) :=
  !exceptNotice ca p &&
    !(if ca then p.caNonPrivateNotice || p.federalRequirementsDeterminedMet else p.usNonPrivateNotice)

def charterSuffices (ca : Bool) (q : Charter) :=
  (!q.foundation && !q.trust4947) ||
    (q.charterRequiresDistributionsAndBarsConflictsExcessHoldingsAndJeopardy &&
     (ca || q.charterForbidsTaxableSpending))
def established (ca : Bool) (q : Charter) :=
  if ca then q.federalRecognition || q.stateRecognition else
    !q.organizedAfter19691009 || exceptNotice false q || q.applicationValidForPeriod

def giftDisallowed (ca : Bool) (s : Charter) :=
  !(ca && s.federalRequirementsDeterminedMet) &&
    (!charterSuffices ca s || !established ca s ||
      (s.terminationTaxImposed && !s.entireUnpaidAbated &&
        (s.giftAfterNotice || s.substantialInActionYearOrLater)))
def tests (ca : Bool) (p : Charter) := (presumed ca p,giftDisallowed ca p)
def presumption : Article "US:508" := ⟨direct (fun _ => true) (tests false)⟩
def governingInstrument : Article "CA:23708" := ⟨direct (fun _ => true) (tests true)⟩

theorem ca_recognizes_federal_finding (s : Charter) (h : s.federalRequirementsDeterminedMet) :
    !presumed true s ∧ !giftDisallowed true s := by simp [presumed,giftDisallowed,h]

end TaxLaw.TaxExempt
