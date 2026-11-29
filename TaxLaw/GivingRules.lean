import TaxLaw.AdvisedFunds
import TaxLaw.SourceReading

namespace TaxLaw.Charity
open SourceReading

structure ReturnFacts where
  incomeWithoutCarryback : Nat
  facts : Ledger

def fullySupported (p : ReturnFacts) := (calculate p.incomeWithoutCarryback p.facts).toOption.isSome

def allowedGift (ca : Bool) (p : ReturnFacts) :=
  let r := distribute p.incomeWithoutCarryback p.facts
  if ca then r.california else r.federal

def giftRule (ca : Bool) := checked fullySupported
  (fun p => (if ca then p.facts.ca else p.facts.us).reducesAllCapital)
  (fun p =>
    let f := if ca then p.facts.ca else p.facts.us
    let prev := if ca then p.facts.priorState else p.facts.priorFederal
    settle p.incomeWithoutCarryback (groups ca {f with reducesAllCapital := false} p.facts.gifts) prev)
  (fun p =>
    let f := if ca then p.facts.ca else p.facts.us
    let prev := if ca then p.facts.priorState else p.facts.priorFederal
    settle p.incomeWithoutCarryback (groups ca {f with reducesAllCapital := true} p.facts.gifts) prev)
  (allowedGift ca)
  (by
    intro p _
    cases ca <;> simp only [allowedGift,distribute,Bool.false_eq_true,↓reduceIte]
    · cases p.facts.us with | mk a b e => cases e <;> rfl
    · cases p.facts.ca with | mk a b e => cases e <;> rfl)

def federalGift : Article "US:170" := ⟨giftRule false⟩
def statePercentage : Article "CA:17250.1" := ⟨giftRule true⟩

theorem federal_eligibility (p : Subject Gift) (plan : PropertySchedule) :
    Rules.Clauses (p.governing = some true ∧ valid p.facts = true)
      (recordsSufficient false false p.facts = false)
      (unavailable p) (.effect (value false false plan.reducesAllCapital p.facts)) (.effect 0)
      (applyWhen p (valid p.facts) (counted false false plan p.facts)) := by
  unfold Rules.Clauses applyWhen counted
  simp only [Bool.and_eq_true,beq_iff_eq]
  grind

def reliefElection : Article "CA:17206" :=
  ⟨checked (fun x : Nat × Bool × Bool => 20050101 ≤ x.1 && x.1 ≤ 20050131 && x.2.1)
    (fun x => x.2.2) (fun x => x.1) (fun _ => 20041231)
    (fun x => tsunami x.1 x.2.1 x.2.2)
    (by intro x h; unfold tsunami; simp only [h,Bool.true_and])⟩

def improperAdmissions : Article "CA:17275.4" :=
  ⟨direct barred (fun _ => "Neither the specified charitable nor business deduction")⟩

def charitableProof : Article "CA:17275.5" :=
  ⟨direct valid (fun g => (recordsSufficient true false g,
    "No §170(f)(10)(F), (13), (18). Apply (11)(E) from 2010 and (19) from 2024."))⟩

def stateTierRule : Article "CA:17275.6" :=
  ⟨checked validLand (fun x => !permitted true x) netLand (fun _ => 0) (conservationAllowance true)
    (by intro p _; unfold conservationAllowance; split <;> simp_all)⟩

structure CorpDonation where
  item : Gift
  eligibleAccrual : Bool
  boardAuthorizedDuringYear : Bool
  electionOnFiling : Bool
  possessionVested : Bool
  transferAndSubstantiationConfirmedUnderFTB : Bool

def corporatePayment (x : CorpDonation) :=
  let p := x.item
  p.date.valid && paid2025 p.date.stamp x.eligibleAccrual x.boardAuthorizedDuringYear x.electionOnFiling &&
    x.possessionVested && x.transferAndSubstantiationConfirmedUnderFTB && recordsSufficient true true p

def companyTransfer : Article "CA:24357" := ⟨direct corporatePayment (fun x => value true true false x.item)⟩
def eligibleOrganization : Article "CA:24359" := ⟨direct (fun _ => true) (donee true true)⟩
def appreciatedGifts : Article "CA:24357.1" :=
  ⟨direct (fun p : Gift => valid p && !isMoney p.item) (value true true false)⟩

def partialGift : Article "CA:24357.2" :=
  ⟨checked (fun p : Partial => !p.whole) exceptionalPart
    (fun p => min p.valueOfGift p.wouldAllowInTrust) Partial.valueOfGift partialAmount
    (by intro p h; simp [partialAmount] at *; grind)⟩

def futureEstate : Article "CA:24357.3" :=
  ⟨direct (fun _ : Nat × Nat × Option Nat => true) (fun a => termValue a.1 a.2.1 a.2.2)⟩

def debtAssumption : Article "CA:24357.4" := ⟨direct Liability.assumedOrSubject reduceDebt⟩

def barredOrg : Article "CA:24357.5" :=
  ⟨direct (fun is4948c4 : Bool => is4948c4) (fun _ => (0:Nat))⟩

def legislation : Article "CA:24357.6" :=
  ⟨checked (fun x : Bool × Bool × Bool => x.1 && x.2.1) (fun x => x.2.2)
    (fun _ => true) (fun _ => false) (fun x => (lobby x.1 x.2.2 x.2.1 false false).1)
    (by intro x h; simp [lobby] at *; grind)⟩

/-- California allows §24359(a),(b) organizations. The category
    under the federal-only §170(h)(3) test need not be the same. -/
def corporateLand (x : Land × Bool) :=
  qualifies {x.1 with organization := if x.2 then .governmentOrPublicVI else .other}

def stateLand : Article "CA:24357.7" := ⟨direct (fun _ => true) corporateLand⟩
def research : Article "CA:24357.8" :=
  ⟨direct (equipment true) (fun p => (enhancedTwice p.fmv p.basis,2))⟩
def educationalComputers : Article "CA:24357.9" :=
  ⟨direct computer (fun p => (enhancedTwice p.fmv p.basis,2))⟩
def athletics : Article "CA:24357.10" :=
  ⟨direct (fun p : Bool × Nat × Nat => p.1 && p.2.2 ≤ p.2.1)
    (fun p => seating true p.2.1 p.2.2)⟩
/-- Protect an already available equipment credit or deduction against
    these two objections only. §23606 is a historical reference. -/
def donorReasons (market image : Bool) := market || image

def preserveGrant (otherwiseAllowed : Nat) (market image otherBar : Bool) : Option Nat :=
  if donorReasons market image then some (if otherBar then 0 else otherwiseAllowed) else none

theorem donor_motive_only (amt : Nat) (market image : Bool)
    (h : donorReasons market image) :
    preserveGrant amt market image false = some amt ∧
    preserveGrant 0 market image false = some 0 ∧
    preserveGrant amt market image true = some 0 := by simp [preserveGrant,h]

def trainingMotive : Article "CA:24359.1" :=
  ⟨direct (fun g : Nat × Bool × Bool × Bool => donorReasons g.2.1 g.2.2.1)
    (fun g => preserveGrant g.1 g.2.1 g.2.2.1 g.2.2.2)⟩

def corporatePercentage : Article "CA:24358" :=
  ⟨direct (fun p : Int × Nat × List CorporateVintage => validPrior true (p.2.2.map generic))
    (fun p => companyAmounts p.1 p.2.1 p.2.2)⟩

def sponsorTax : Article "US:4966" := ⟨direct activeDistribution distribution⟩

theorem no_second_benefit_tax (p : Grant) :
    Rules.Clauses (prohibitedBenefit p) p.imposed4958 noneOwed (benefitFee p) noneOwed
      (benefit p) := by unfold Rules.Clauses benefit; grind

def advisorTax : Article "US:4967" :=
  ⟨checked prohibitedBenefit Grant.imposed4958 benefitFee (fun _ => noneOwed) benefit
    (by intro x h; simp [benefit,h]; grind)⟩

structure ExcessBenefit where
  coveredPersonAndEvent : Bool
  entireAmountCoveredTransfer : Bool
  transfer : Nat
  consideration : Nat
  knowingParticipation : Bool
  notWillfulWithReasonableCause : Bool
  correctedWithinTaxablePeriod : Bool

def assessment (x : ExcessBenefit) (overdue : Bool) :=
  excessTransaction true x.knowingParticipation x.notWillfulWithReasonableCause overdue
    (taxablePayment true x.entireAmountCoveredTransfer x.transfer x.consideration)

def excessTax : Article "US:4958" :=
  ⟨checked ExcessBenefit.coveredPersonAndEvent ExcessBenefit.correctedWithinTaxablePeriod
    (fun x => assessment x true) (fun x => assessment x false)
    (fun x => assessment x !x.correctedWithinTaxablePeriod)
    (by intro p _; cases p.correctedWithinTaxablePeriod <;> rfl)⟩

def dispositionReport : Article "US:6050L" :=
  ⟨direct (fun _ => true) report6050L⟩

def donorLetter : Article "US:6115" :=
  ⟨direct noticeDue (fun p => ("written at solicitation or receipt",p.estimatedBenefit,
    p.valueReceived-p.estimatedBenefit))⟩

def solicitationPenalty : Article "US:6714" :=
  ⟨direct (fun n => decide (0 < n)) penaltyForOneEvent⟩

/-- Division T §605(a)(3), §605(d)(2) of P.L.117-328, RTC §17275.6.
    Listing here is for the specified limitations provisions only. -/
def limitations (ca h7Denied : Bool) (date : California.Date) : List String :=
  if h7Denied && date.valid && date.stamp ≥ (if ca then 20240101 else 20221230)
  then if ca then ["CA:19755"] else ["US:6501/c/10","US:6235/c/6"]
  else []

structure Deed where
  original : California.Date
  changed : California.Date
  noticeLanguageAndBothSignatures : Bool
  reportableOr201710 : Bool
  h7Denied : Bool
  contestedFederalDisallowanceDocketedBeforeChange : Bool
  claimedCausedFinalUnderpaymentPenalty6662Or3 : Bool

def eligibleCorrection (d : Deed) :=
  d.original.valid && d.changed.valid && d.original.stamp ≤ d.changed.stamp &&
    d.changed.stamp ≤ 20230724 && d.noticeLanguageAndBothSignatures &&
    !d.reportableOr201710 && !d.h7Denied && !d.contestedFederalDisallowanceDocketedBeforeChange &&
    !d.claimedCausedFinalUnderpaymentPenalty6662Or3

def effectiveDeed (d : Deed) := if eligibleCorrection d then some d.original else none

theorem special_deed_window (d : Deed) :
    (eligibleCorrection d = true → effectiveDeed d = some d.original) ∧
    (d.changed.stamp > 20230724 ∨ d.h7Denied = true → effectiveDeed d = none) := by
  unfold effectiveDeed eligibleCorrection; grind

theorem state_referral (d : California.Date) (ok : d.valid) (since : 20240101 ≤ d.stamp) :
    limitations true true d = ["CA:19755"] ∧
    limitations false true d = ["US:6501/c/10","US:6235/c/6"] ∧
    limitations true false d = [] := by simp [limitations,ok,since,show 20221230 ≤ d.stamp by omega]

theorem whole_or_exception (p : Partial) :
    (exceptionalPart p = true → partialAmount p = p.valueOfGift) ∧
    (!p.whole && !exceptionalPart p → partialAmount p ≤ p.wouldAllowInTrust) := by
  simp [partialAmount]; grind

theorem tsunami_window (d : Nat) :
    (d < 20050101 ∨ d > 20050131 → tsunami d true true = d) ∧
    tsunami d true false = d ∧ tsunami d false true = d := by
  simp [tsunami]; grind

end TaxLaw.Charity
