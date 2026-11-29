import TaxLaw.OtherExchanges

namespace TaxLaw.Disposition
open SourceReading

/-! §1059. Events are for a single share, including basis-linked persons.
    Money units are common. Ignore other shares. Dates in windows are civil
    day numbers, not YYYYMMDD. Count only receipts subject to aggregation. -/
def windowSum (es : List (Nat × Nat)) (start days : Nat) :=
  ((es.filter (fun z => start ≤ z.1 && z.1 < start+days)).map Prod.snd).sum

def peak (es : List (Nat × Nat)) (day days : Nat) :=
  let starts := (es.map Prod.fst).filter (fun i => i ≤ day && day < i+days)
  (starts.map (fun i => windowSum es i days)).foldl max 0

def exceptionalSize (preferred : Bool) (shortBasis annualBasis peak85 peak365 : Nat) :=
  peak85 * (if preferred then 20 else 10) ≥ shortBasis || 5*peak365 > annualBasis

theorem annual_strict (s t : Nat) (small : 10*s < 5*t) :
    exceptionalSize false (5*t) (5*t) s t = false ∧
    exceptionalSize false (5*t) (5*t) s (t+1) = true := by
  simp [exceptionalSize]; omega

structure DividendFacts where
  corporateRecipient : Bool
  purchased : Bool
  currentBasis : Nat
  basisWithout1059 : Nat
  electedProvenValueDayBefore : Option Nat
  preferred : Bool
  otherExDates : List (Nat × Nat)
  exDay : Nat
  yearOfReceipt : Nat
  cash : Nat
  distributedFMV : Nat
  sec301b2 : Nat
  sec24452b : Nat
  grossInclusion : Nat
  allowed243or245or245A : Nat
  allowed24402 : Nat
  overTwoYearsBeforeEarliestDeclarationAnnouncementOrAgreement : Bool
  heldFromInceptionNoOutsideEarningsConsistentWithPurpose : Bool
  qualifying243NoOutsideGroupEarnings : Bool
  redemptionPartialLiquidationOrNonProRata : Bool
  optionsOr304CausedDividend : Bool
  decliningRateOrExcessIssuePriceOrAvoidanceStructure : Bool
  fixedAtLeastAnnualNoArrearsWhenAcquired : Bool
  actualRateAtMost15 : Bool
  overFiveYears : Bool
  disposed : Bool
  excessOverStatedLessEarlierReductions : Nat

def forced (d : DividendFacts) := d.redemptionPartialLiquidationOrNonProRata ||
  d.optionsOr304CausedDividend || (d.preferred && d.decliningRateOrExcessIssuePriceOrAvoidanceStructure)
def preferredProtection (d : DividendFacts) :=
  d.preferred && d.fixedAtLeastAnnualNoArrearsWhenAcquired && d.actualRateAtMost15
def grossDividend (ca : Bool) (d : DividendFacts) :=
  d.cash + (d.distributedFMV - (if ca then d.sec24452b else d.sec301b2))

inductive ShareAdjustment where
  | unchanged | review
  | adjust (openingExDay basis receiptYear gain : Nat) (redeemedBasisOnly : Bool)
  deriving DecidableEq

def extraordinary (ca : Bool) (d : DividendFacts) : ShareAdjustment :=
  let D := grossDividend ca d
  let deduction := if ca then d.allowed24402 else d.allowed243or245or245A
  let es := (d.exDay,D) :: d.otherExDates
  let meets := exceptionalSize d.preferred (d.electedProvenValueDayBefore.getD d.currentBasis)
    (d.electedProvenValueDayBefore.getD d.basisWithout1059) (peak es d.exDay 85) (peak es d.exDay 365)
  let protection := preferredProtection d
  let excluded := d.heldFromInceptionNoOutsideEarningsConsistentWithPurpose ||
    d.qualifying243NoOutsideGroupEarnings || (protection && d.overFiveYears)
  if d.grossInclusion > D || deduction > d.grossInclusion ||
      (forced d && (excluded || protection)) then .review
  else if !forced d && (!meets || excluded ||
      d.overTwoYearsBeforeEarliestDeclarationAnnouncementOrAgreement) then .unchanged
  else if protection && !d.disposed then .review
  else
    let nontaxed := D - (d.grossInclusion - deduction)
    let reduction := if protection then min d.excessOverStatedLessEarlierReductions nontaxed else nontaxed
    .adjust d.exDay (d.currentBasis-reduction) d.yearOfReceipt (nontaxed-d.currentBasis) d.optionsOr304CausedDividend

-- Governing requires applicable version and prior §246(c), §356,
-- and regulation findings. Split mixed earnings before calculating.
-- The RTC port resolves §301 to §§24451–54, (b)(2) to §24452(b),
-- (c)(2) to §24453(b). Do not presume availability of §24402.
def abnormal : Article "US:1059" := ⟨direct DividendFacts.corporateRecipient (extraordinary false)⟩
def abnormalCA : Article "CA:24966" := ⟨direct (fun d => d.corporateRecipient && d.purchased)
  (extraordinary true)⟩

def noPublicLaw126 : Article "CA:24990.1" :=
  ⟨direct (fun amendment114113s126aTo1202 : Bool => amendment114113s126aTo1202) (fun _ => false)⟩
def noPreferred : Article "CA:24990.2" := ⟨Assets.preferred.rule⟩
-- Fields are year start, taxpayer is C corp, improvement by an S in
-- which taxpayer is shareholder. Return eligibility on entity ground
-- alone and whether this additional attribution applies.
def subdivision : Article "CA:24990.4" := ⟨direct (fun p : Nat × Bool × Bool => p.1 ≥ 19970101)
  (fun p => (!p.2.1,p.2.2))⟩
def company1245 : Article "CA:24990.6" := ⟨direct (fun _ : String × Nat => true)
  (fun p => (["24356.2","24356.3","24356.4"].contains p.1, decide (p.2 ≥ 20100101)))⟩
def foreignSale : Article "CA:24990.7" := ⟨direct (fun startAndSale : Nat × Nat =>
  startAndSale.1 ≥ 19900101 && startAndSale.2 > 19900820) (fun _ => false)⟩
def renumbered : Article "CA:24990.8" := ⟨Assets.references.rule⟩
def patent : Article "CA:24990.9" := ⟨Assets.patentAmendment.rule⟩
def companyObligation : Article "CA:24991" := ⟨Assets.exemptBond.rule⟩
def companyLoan : Article "CA:24993" := ⟨Assets.continuingCare.rule⟩
def passiveCompany : Article "CA:24995" := ⟨Assets.passive.rule⟩

end TaxLaw.Disposition
