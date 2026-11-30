import TaxLaw.RelatedAssessmentLimits
import TaxLaw.FranchiseCreditInterest
import TaxLaw.InterestOnUnpaidPortions
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

inductive OffsetAccounts where
  | oneTaxpayer | taxpayerAndSpouse | decedentAndOwnEstate (yearOfDeath : Nat) | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure DeficiencyCredit where
  accounts : OffsetAccounts
  overpaidByIndividual : Bool
  -- One amount still available after previous carryforwards and refunds.
  credit : IncomeClaimClock
  independentCreditThrough : Option Date
  overpaymentMade : Date
  deficiencyYear : Nat
  issue : DeficiencyIssue
  deficiencyCents : Nat
  taxpayerWrittenConsentToFTB : Option Date
  spouseWrittenConsentToFTB : Option Date
  actualSpouseCreditCents : Nat
  deriving Repr, ToJson, FromJson
def offsetDate (q : DeficiencyCredit) := q.issue.facts.asOf
def commonOffsetYear (q : DeficiencyCredit) :=
  q.credit.returnAccount.taxableYear == q.deficiencyYear
def estateOffset (q : DeficiencyCredit) :=
  match q.accounts with | .decedentAndOwnEstate _ => true | _ => false
def deemedDifferentYear (q : DeficiencyCredit) :=
  commonOffsetYear q && q.accounts == .decedentAndOwnEstate q.deficiencyYear
def interYearCredit (q : DeficiencyCredit) :=
  (q.accounts == .oneTaxpayer || estateOffset q) && (!commonOffsetYear q || deemedDifferentYear q)
def offsetPeriod (q : DeficiencyCredit) : Option Date := do
  let day := offsetDate q
  let c := q.credit
  guard (day.valid && q.overpaymentMade.valid && q.overpaymentMade.stamp ≤ day.stamp &&
    q.independentCreditThrough.all Date.valid &&
    (!(incomeWithheld c.paymentKind || advanceEstimated c.paymentKind) ||
       c.returnAccount.filedOn.any (·.stamp ≤ day.stamp)))
  let standard ← incomeOrdinaryEnd {c with eventDate := day}
  return Remedy.withConsent standard q.independentCreditThrough
def spouseConsents (q : DeficiencyCredit) :=
  let last := offsetPeriod q
  [q.taxpayerWrittenConsentToFTB,q.spouseWrittenConsentToFTB].all (fun w =>
    w.any (fun d => d.valid && d.stamp ≤ (offsetDate q).stamp && last.any (fun e => d.stamp ≤ e.stamp)))
def spousalCredit (q : DeficiencyCredit) :=
  q.accounts == .taxpayerAndSpouse && commonOffsetYear q && q.overpaidByIndividual && spouseConsents q
def requiredCrossCredit (q : DeficiencyCredit) :=
  interYearCredit q && (offsetPeriod q).any (fun d => (offsetDate q).stamp ≤ d.stamp) &&
    (noticePeriod q.issue).any (periodStillOpen (offsetDate q))
def satisfactionCap (q : DeficiencyCredit) := min q.deficiencyCents q.credit.availablePortionCents
def interestFreeSatisfaction (spouses : Bool) (q : DeficiencyCredit) :=
  if spouses then
    if spousalCredit q then min (satisfactionCap q) q.actualSpouseCreditCents else 0
  else if requiredCrossCredit q then satisfactionCap q else 0
theorem credit_within_both_accounts (spouses : Bool) (q : DeficiencyCredit) :
    interestFreeSatisfaction spouses q ≤ q.deficiencyCents ∧
    interestFreeSatisfaction spouses q ≤ q.credit.availablePortionCents := by
  unfold interestFreeSatisfaction satisfactionCap
  grind
def extinguishedStop (spouses : Bool) (q : DeficiencyCredit) : Option PendingPeriod :=
  if interestFreeSatisfaction spouses q > 0 then some ⟨plusDays 1 q.overpaymentMade,none⟩ else none
def crossCreditRows (src : String) (q : DeficiencyCredit) : Plan Effect :=
  let spouses := src == "19107"
  let applied := interestFreeSatisfaction spouses q
  let active := applied > 0
  let possible := satisfactionCap q > 0 &&
    (if spouses then q.accounts == .taxpayerAndSpouse && commonOffsetYear q else interYearCredit q)
  let relief :=
    [clause active False (Effect.instruction "Exclude interest after the overpayment date on the portion of this deficiency extinguished by credit."),
     clause active False (.cents applied),
     clause active False (.deadline (plusDays 1 q.overpaymentMade)),
     clause (possible && ((offsetPeriod q).isNone || (!spouses && (noticePeriod q.issue).isNone))) False
       (.review "Verify the overpayment date, return and the ordinary or independent credit and assessment periods.")]
  let rows := if spouses then
    [relief ++ directRow (possible && spousalCredit q) "Both spouses gave timely written permission to use this same-year individual overpayment."]
    else
    [relief ++ [clause active False (.instruction "Apply the credit. Credit or refund the overpayment balance."),
       clause active False (.cents (q.credit.availablePortionCents - applied))],
     [clause (estateOffset q) False (.instruction "Treat the decedent and estate as the same taxpayer."),
      clause (deemedDifferentYear q) False (.instruction "Treat both returns for the year of death as for different taxable years.")],
     directRow true "Preserve independent offset and recoupment authority involving barred assessments."]
  ⟨src,rows⟩

-- Counterfactual under §19113. The actual credit and the hypothetical
-- refund are different dispositions. Identify any restricted loss
-- component of the credit so unrelated cents retain their entitlement.
structure InterestCreditDay where
  ifRefunded : FranchiseDisbursement
  creditAllowedOn : Date
  actualTaxSatisfiedCents : Nat
  restrictedLossCentsInCredit : Nat
  interestDay : Date
  deriving Repr, ToJson, FromJson
def interestFreePrincipalToday (q : InterestCreditDay) : Option Nat := do
  let refund := q.ifRefunded
  let judicial := refund.judgmentForOverpayment
  let satisfied := q.actualTaxSatisfiedCents
  let d := q.interestDay
  guard (validDisbursement judicial refund && !refund.disposition.asCredit &&
    q.creditAllowedOn.valid && refund.clock.actualPayment.stamp ≤ q.creditAllowedOn.stamp &&
    d.valid && satisfied ≤ refund.clock.availablePortionCents)
  if blocksFTBInterest judicial refund then return 0
  let first ← overpaymentInterestStart judicial refund
  let last ← refundEndpoint judicial refund.disposition
  if d.stamp < first.stamp || last.stamp ≤ d.stamp then return 0
  match refund.lossClaim.bind extendedLossGap with
  | none => return satisfied
  | some (lo,hi) =>
    if d.stamp < lo.stamp || hi.stamp < d.stamp then return satisfied
    let loss ← refund.lossClaim
    let restricted := min (preservedPortion loss.clock) loss.attributedCents
    let removed := q.restrictedLossCentsInCredit
    guard (removed ≤ satisfied && removed ≤ restricted &&
      satisfied-removed ≤ refund.clock.availablePortionCents-restricted)
    return satisfied-removed
def offsetDayRows (src : String) (q : InterestCreditDay) : Plan Effect :=
  let allowed := interestFreePrincipalToday q
  ⟨src,[[clause (allowed.any (· > 0)) False
      (.instruction "Interest would be allowable on the overpayment today. Exclude Article 6 interest on these satisfied tax dollars."),
    clause allowed.isSome False (.cents (allowed.getD 0)),
    clause allowed.isNone False (.review "Check the hypothetical payment and warrant dates, actual satisfaction and allocation of restricted loss credits.")]]⟩

def creditOnDeath : DeficiencyCredit :=
  let period := {npaFacts.dates with
    returnDuty := .individualPart10, periodEnding := ⟨2024,12,31⟩, statutoryDueIgnoringExtensions := ⟨2025,4,15⟩,
    actualFiled := some ⟨2025,3,1⟩, paymentPrescribed := ⟨2025,4,15⟩, actualPayment := ⟨2025,4,15⟩}
  let issue := {revisedNpa with facts := {npaFacts with dates := period},corporation := false}
  ⟨.decedentAndOwnEstate 2024,true,interestDisbursement.clock,none,⟨2025,6,30⟩,2024,issue,5000,
    none,none,0⟩
def spousePermission : DeficiencyCredit :=
  {creditOnDeath with
    accounts := .taxpayerAndSpouse, taxpayerWrittenConsentToFTB := some ⟨2026,2,10⟩,
    spouseWrittenConsentToFTB := some ⟨2026,2,12⟩,actualSpouseCreditCents := 123}
theorem both_spouses_or_year_of_death :
    interestFreeSatisfaction true spousePermission = 123 ∧
    interestFreeSatisfaction true {spousePermission with spouseWrittenConsentToFTB := none} = 0 ∧
    interestFreeSatisfaction false creditOnDeath = 5000 ∧
    interestFreeSatisfaction false {creditOnDeath with accounts := .oneTaxpayer} = 0 ∧
    (extinguishedStop false creditOnDeath).map (·.first) = some ⟨2025,7,1⟩ := by decide +kernel
def creditedOnJulyFirst : InterestCreditDay :=
  ⟨interestDisbursement,⟨2025,7,12⟩,1240,0,⟨2025,7,1⟩⟩
theorem overlap_requires_interest_on_refund :
    let q := creditedOnJulyFirst
    let withheld := {q.ifRefunded with agentOverpayment18662Or18666 := true}
    interestFreePrincipalToday q = some 1240 ∧
    interestFreePrincipalToday {q with interestDay := ⟨2025,7,2⟩} = some 0 ∧
    interestFreePrincipalToday {q with ifRefunded := withheld} = some 0 :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
