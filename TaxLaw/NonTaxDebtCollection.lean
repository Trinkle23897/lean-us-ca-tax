import TaxLaw.AdjustedFranchiseRates
import TaxLaw.ReferredDebts
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
structure ReferralInterest where
  calculationDay : Date
  underlyingRateBP : Nat
  mailedInterestNotice : Option Date
  fullPayment : Option Date
  applicable19521Source : RateSource := .published
  deriving Repr, ToJson, FromJson
def referredAfterNoticeRate (q : ReferralInterest) : Option Nat := do
  let d := q.calculationDay
  guard (d.valid && q.mailedInterestNotice.all Date.valid && q.fullPayment.all Date.valid)
  let within := q.mailedInterestNotice.any fun n => d.stamp > n.stamp && q.fullPayment.any fun paid =>
    n.stamp ≤ paid.stamp && paid.stamp ≤ (California.Statute.plusDays 15 n).stamp
  if within || q.fullPayment.any (fun p => p.stamp < d.stamp) then return 0
  let rate ← adjustedRateBP ⟨d,0,.personal,false,false,true,[],q.applicable19521Source⟩
  return max q.underlyingRateBP rate
def referralInterestRow (active : Bool) (q : ReferralInterest) : List (Norm Effect) :=
  let rate := referredAfterNoticeRate q
  [clause active False (.instruction "Use the higher underlying or section 19521 rate. Payment within 15 days of the mailed interest notice eliminates post-notice interest."),
   clause (active && rate.isSome) False (.rate (rate.getD 0) 1),
   clause (active && rate.isNone) False (.review "Verify the notice, full payment and applicable rates for this day.")]
def referredAgencyPowers (b : Bool) := directRow b "FTB may use the referring authority's information and remedies alone or together with its own."
def preserveTaxMission := directRow true "Administration must preserve FTB's primary tax functions."
def separateFromIncome (b : Bool) := directRow b "Collection does not count as payment of Part 10 or Part 11 income taxes."
def incorporatedParts (b : Bool) := directRow b "Apply consistent, relevant provisions of Parts 10, 10.2, 10.7 and 11."
def interestReferralCase : ReferralInterest :=
  ⟨⟨2025,8,5⟩,1000,some ⟨2025,8,1⟩,some ⟨2025,8,16⟩,.published⟩
theorem interest_notice_fifteen_days :
    let q := interestReferralCase
    referredAfterNoticeRate q = some 0 ∧
    referredAfterNoticeRate {q with calculationDay := ⟨2025,8,1⟩} = some 1000 ∧
    referredAfterNoticeRate {q with fullPayment := some ⟨2025,8,17⟩} = some 1000 ∧
    referredAfterNoticeRate {q with underlyingRateBP := 300, fullPayment := none} = some 700 := by decide +kernel

structure ReferredLevy where
  issued : Date
  disposableWeekCents : Nat
  payDateStateMinimumHourlyCents : Nat
  payLocationMinimumHourlyCents : Nat
  depositBalanceCents : Nat
  standardOfCare704_220Cents : Nat
  deriving Repr, ToJson, FromJson
def within2022LevyLimit (x : ReferredLevy) := x.issued.valid && x.issued.stamp ≥ 20220101
def payrollReferredCap (x : ReferredLevy) :=
  let wage := max x.payDateStateMinimumHourlyCents x.payLocationMinimumHourlyCents
  let pay := x.disposableWeekCents
  if x.issued.stamp ≥ 20230901 then min (pay/5) (2*(pay-48*wage)/5)
  else min (pay/4) ((pay-40*wage)/2)
def limitedReferredAmounts (debt : Nat) (x : ReferredLevy) :=
  (min debt (payrollReferredCap x),min debt (x.depositBalanceCents-x.standardOfCare704_220Cents))
def referredLevyRows (ordered : Bool) (debt : Nat) (levy : Option ReferredLevy) : List (List (Norm Effect)) :=
  let p := levy.filter within2022LevyLimit
  let limits := (p.map (limitedReferredAmounts debt)).getD (0,0)
  let applies := ordered && p.isSome
  let wages := applies && p.any (fun q => q.payDateStateMinimumHourlyCents > 0)
  let deposits := applies && p.any (fun q => q.standardOfCare704_220Cents > 0)
  [directRow applies "Apply both safeguards to this levy or order issued from January 1, 2022." ++
      [clause (ordered && levy.any (fun t => !t.issued.valid)) False (.review "Verify levy date.")],
    directRow applies "Week's ceiling under CCP 706.050, limited by outstanding debt." ++
      [clause wages False (.cents limits.1),clause (applies && !wages) False (.review "Verify applicable hourly minimum wage.")],
    directRow applies "Maximum from deposits after protecting the statutory minimum. Check other exemptions." ++
      [clause deposits False (.cents limits.2),clause (applies && !deposits) False (.review "Verify the current CCP 704.220(a) minimum.")]]
def referredLevyExample : ReferredLevy := ⟨⟨2025,8,1⟩,100000,1650,1750,225000,224400⟩
theorem weekly_limit_and_deposit_floor :
    let q := referredLevyExample
    limitedReferredAmounts 5000 q = (5000,600) ∧
    payrollReferredCap q = 6400 ∧ payrollReferredCap {q with disposableWeekCents := 84000} = 0 ∧
    payrollReferredCap {q with issued := ⟨2023,8,31⟩} = 15000 := by decide +kernel
end TaxLaw.StateProcedureLaw
