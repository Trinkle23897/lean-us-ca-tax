import TaxLaw.QualifyingCorporateDividends

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (Norm Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

-- Use one row per disjoint amount. Split a payment allocated in part to
-- the previous return. §562 qualification, including combined consent
-- distributions, is determined before this timing calculation.
structure Payment where
  day : Date
  eligible562 : Nat
  usedPreviousYear563 : Bool
  usedAsDeficiency547 : Bool
  deriving Repr, FromJson, ToJson

structure DividendPeriod where
  starts : Date
  closes : Date
  payments : List Payment
  consents : List DividendConsent
  electedOnReturn : Nat
  firstPrior : HeldCompany.PaidYear
  secondPrior : HeldCompany.PaidYear
  deriving Repr, FromJson, ToJson

def cutoff563 (d : DividendPeriod) := ISO.afterMonths {d.closes with day := 15} 4
def filedConsent (q : DividendConsent) := q.filedAgreementWithCorporateReturnUnderRegulations
def consistentConsents (qs : List DividendConsent) :=
  let filed := qs.filter filedConsent
  let total := (filed.map DividendConsent.thisConsent).sum
  filed.all (fun q => consentTotal q == total && q.accompanyingAuthorizedPayment ≤ q.required1441Or1442 &&
    filed.head?.all (fun first => aggregateCap q == aggregateCap first))
def dated (d : DividendPeriod) :=
  d.starts.valid && d.closes.valid && d.starts.stamp ≤ d.closes.stamp &&
    d.payments.all (·.day.valid) && consistentConsents d.consents
def available (p : Payment) := !p.usedPreviousYear563 && !p.usedAsDeficiency547
def currentPayment (d : DividendPeriod) (p : Payment) :=
  if available p && d.starts.stamp ≤ p.day.stamp && p.day.stamp ≤ d.closes.stamp then p.eligible562 else 0
def laterPayment (d : DividendPeriod) (p : Payment) :=
  if available p && d.closes.stamp < p.day.stamp && p.day.stamp ≤ (cutoff563 d).stamp then p.eligible562 else 0
def paidNow (d : DividendPeriod) := (d.payments.map (currentPayment d)).sum
def paidLater (d : DividendPeriod) := (d.payments.map (laterPayment d)).sum
def sumConsentShares : List DividendConsent → Nat × Nat
  | [] => (0,0)
  | q :: tail =>
    let previous := sumConsentShares tail
    let s := deemedAfter q previous.1
    if s.ownerLastDayEligibleStock && filedConsent q && dividendApproved q.preferenceOnCombinedDistribution &&
       q.required1441Or1442 == q.accompanyingAuthorizedPayment then
      (previous.1+q.thisConsent,previous.2+HeldCompany.consentAmount s)
    else previous
def allConsents (d : DividendPeriod) := (sumConsentShares d.consents).2
def carry (d : DividendPeriod) := HeldCompany.carried d.firstPrior d.secondPrior
def before563 (d : DividendPeriod) := paidNow d + allConsents d + carry d
def aetPaid (d : DividendPeriod) := paidNow d + allConsents d + paidLater d

-- Schedule PH, Part I line 12 refers only to Part VI line 1. Consent is on
-- line 2 and reduces the undistributed amount but does not enlarge the
-- 20% ceiling. Keep amounts in fifths of a dollar until return rounding.
def phcFollowingFifths (d : DividendPeriod) (adjusted545 : Int) :=
  min (5 * min (paidLater d) d.electedOnReturn)
      (min (paidNow d) (5*(adjusted545 - before563 d).toNat))
def phcPaidFifths (d : DividendPeriod) (adjusted545 : Int) :=
  5*before563 d + phcFollowingFifths d adjusted545

theorem payment_accounted_once (d : DividendPeriod) (p : Payment) :
    currentPayment d p + laterPayment d p ≤ p.eligible562 := by
  unfold currentPayment laterPayment
  split <;> split <;> simp_all <;> omega

theorem postyear_limits (d : DividendPeriod) (adjusted : Int) :
    let n := phcFollowingFifths d adjusted
    n ≤ paidNow d ∧ n ≤ 5*d.electedOnReturn ∧ n ≤ 5*paidLater d ∧
      n ≤ 5*(adjusted - before563 d).toNat := by
  dsimp only [phcFollowingFifths]
  omega

theorem consent_cannot_enlarge_election (d : DividendPeriod) (adjusted : Int) (q : DividendConsent) :
    phcFollowingFifths {d with consents := q :: d.consents} adjusted ≤ phcFollowingFifths d adjusted := by
  let t := {d with consents := q :: d.consents}
  have current : paidNow t = paidNow d := rfl
  have later : paidLater t = paidLater d := rfl
  have more : before563 d ≤ before563 t := by
    have r : carry t = carry d := rfl
    have s : allConsents d ≤ allConsents t := by
      change (sumConsentShares d.consents).2 ≤ (sumConsentShares (q :: d.consents)).2
      simp only [sumConsentShares]
      split <;> simp
    rw [before563,before563,r,current]; omega
  change phcFollowingFifths t adjusted ≤ _
  unfold phcFollowingFifths
  rw [current,later]
  have equal : t.electedOnReturn = d.electedOnReturn := rfl
  rw [equal]; omega

inductive DividendQuestion where
  | total561 (isPHC : Bool) (period : DividendPeriod) (adjusted545 : Int)
  | permitted562 (facts : DividendDistribution)
  | following563 (isPHC : Bool) (period : DividendPeriod) (adjusted545 : Int)
  | carry564 (isPHC : Bool) (first second : HeldCompany.PaidYear)
  | consent565 (facts : DividendConsent)
  deriving Repr, FromJson, ToJson

def dividendsPlan : DividendQuestion → Plan Effect
  | .total561 phc d net =>
    let ok := dated d
    ⟨"US:561",[
      [clause (ok ∧ phc) False (.rationalDollars (phcPaidFifths d net) 5),
       clause (ok ∧ ¬phc) False (.dollars (aetPaid d)),
       clause (¬ok) False (.review "Check period, payment dates, shareholder consent totals and remittances.")],
      [clause ok False (.dollars (paidNow d))],
      [clause ok False (.dollars (allConsents d))],
      [clause ok (¬phc) (.dollars (carry d))],
      [clause ok False (.rationalDollars (if phc then phcFollowingFifths d net else 5*paidLater d) 5)]]⟩
  | .permitted562 d => eligibleRows d
  | .following563 phc d net =>
    let ok := dated d
    ⟨"US:563",[
      [clause (ok ∧ ¬phc) False (.dollars (paidLater d)),clause ok False (.date (cutoff563 d)),
       clause (¬ok) False (.review "Check period, payment dates, shareholder consent totals and remittances.")],
      [clause (ok ∧ phc) (d.electedOnReturn = 0) (.rationalDollars (phcFollowingFifths d net) 5)],
      [clause (ok ∧ phc) False (.dollars (net - before563 d).toNat)],
      [clause (ok ∧ phc) False (.rationalDollars (paidNow d) 5)],
      [clause (ok ∧ paidLater d > 0) (phc ∧ phcFollowingFifths d net = 0) (.date d.closes)]]⟩
  | .carry564 phc recent older =>
    let pos := HeldCompany.unused
    let deficit := HeldCompany.deficit
    let amount := fun n => clause phc False (Effect.dollars n)
    ⟨"US:564",[
      [amount (HeldCompany.carried recent older)],
      [clause phc False (.instruction "Use the two preceding tax years.")],
      [clause phc False (.instruction "Recompute under §545 even for non-PHC prior years. Exclude carry from each year's §561 deduction.")],
      [amount (pos recent),amount (deficit recent),amount (pos older),amount (deficit older)],
      [amount (pos recent)],
      [amount (pos older - deficit recent)],
      [amount (deficit recent)]]⟩
  | .consent565 q => consentRows q

abbrev paidDividendsRule := readPlan dividendsPlan
theorem paidDividends_cases (k : String) (q : DividendQuestion) (v : Judgments Effect) :
    resolve (paidDividendsRule k) q = some v ↔ permits (paidDividendsRule k) q v :=
  prescribed_effect _ _ _

def electedAfterClose (day : Nat) : DividendPeriod :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,[⟨⟨2025,6,30⟩,20000,false,false⟩,⟨⟨2026,4,day⟩,5000,false,false⟩],
    [regularConsent 6000],5000,⟨0,0⟩,⟨0,0⟩⟩

theorem first_day_after_deadline :
    let a := electedAfterClose 15
    let b := electedAfterClose 16
    phcPaidFifths a 80000 = 5*30000 ∧ phcPaidFifths b 80000 = 5*26000 ∧
    phcFollowingFifths a 27800 = 5*1800 ∧
    aetPaid a = 31000 ∧ aetPaid b = 26000 := by decide +kernel
def twoEqualConsents (amount available : Nat) : DividendPeriod :=
  let q := {regularConsent amount with
    otherConsents := amount,moneyAndOtherProperty := 0,
    amount316IfAllConsentsDistributedAtYearEnd := available}
  {electedAfterClose 15 with payments := [],electedOnReturn := 0,consents := [q,q]}
theorem no_double_claim_on_company_earnings :
    let d := twoEqualConsents 5000 8000
    dated d ∧ allConsents d = 8000 ∧ allConsents (twoEqualConsents 1 1) = 1 ∧
    ¬dated {d with consents := d.consents.take 1} := by decide +kernel
end TaxLaw.CorporateEarningsLaw
