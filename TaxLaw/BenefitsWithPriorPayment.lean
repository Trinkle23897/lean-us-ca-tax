import TaxLaw.FederalRateYears
import TaxLaw.ReceiptExceptions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw ReceiptsLaw

-- Benefits allocated to the tax year. The independent §708 check-date
-- question returns a month to use when preparing that allocation.
structure SocialSupplement where
  filing : Lump
  repaidFromCurrent : Nat
  otherwise165 : Nat
  tierOne3f3 : Nat
  railroadTierTwo : Nat
  sickPayUnderRailroadAct : Nat
  earlyMonth708 : Option California.Date
  purpose : Use
  deriving Repr, ToJson, FromJson

def nextBenefitMonth (d : California.Date) : California.Date :=
  if d.month == 12 then ⟨d.year+1,1,1⟩ else ⟨d.year,d.month+1,1⟩

def socialTotals (ca : Bool) (q : SocialSupplement) : Option Int := do
  let p := q.filing.base.paid
  let _ ← amountsPaid ⟨p,q.repaidFromCurrent,q.otherwise165⟩
  guard (q.tierOne3f3 ≤ p.tierOneEquivalent)
  taxablePart ca q.filing

def socialRows (ca : Bool) (q : SocialSupplement) : List EstimateLine :=
  let x := q.filing
  let b := x.base
  let p := b.paid
  let base := (limits b).1
  let adjusted := (limits b).2
  let net := Benefits.net p
  let deduction := amountsPaid ⟨p,q.repaidFromCurrent,q.otherwise165⟩
  let twice := 2 * modified b + net
  let excess := (twice - 2*base).toNat
  let extra := (twice - 2*adjusted).toNat
  let mid := min (20*net) (10*excess)
  let top := min mid (20*(adjusted-base).toNat)
  let total := socialTotals ca q
  let result := [clause total.isSome False (Effect.signedDollars (total.getD 0))] ++
      missingEstimate total.isNone "Verify repayment, railroad amounts, prior returns and election authority"
  let joint := b.filing == .mfj
  let separate := b.filing == .mfs
  let same := separate && !b.apartAllYear
  let defaultLimit := !joint && !same
  let dollars := fun (a : Bool) n => [clause a False (Effect.signedDollars n)]
  let frac := fun (a : Bool) n => [clause a False (Effect.fractionalDollars n 40)]
  let met := excess>0
  let high := extra>0
  let monthly := q.earlyMonth708.filter (fun d => d.valid)
  let elect := checkedElection x && x.election.isSome
  let back := (x.election.map (fun v => (v.years.map Benefits.increase40).sum)).getD 0
  let special := fun s => taxLine (q.purpose == s) "Social security treated as pension or annuity"
  if ca then
    [result, baseLine (q.railroadTierTwo>0) q.railroadTierTwo ++
       taxLine (q.railroadTierTwo>0) "Do not apply 72(r)",
     baseLine (q.sickPayUnderRailroadAct>0) q.sickPayUnderRailroadAct ++
       taxLine (q.sickPayUnderRailroadAct>0) "Railroad sickness exclusion"]
  else
  [[clause met high (.fractionalDollars mid 40)] ++ result,
   frac met (20*net),frac met (10*excess),
   frac high (min (34*net) (17*extra+top)),frac high (17*extra+top),
   frac high (17*extra),frac high top,frac high (34*net),
   taxLine met "Provisional income exceeds base",
   dollars true (modified b) ++ frac true (20*net),
   dollars true (modified b),frac true (20*net),dollars true base,dollars true (modified b),
   dollars true b.agiWithout86_85c_135_137_221_911_931_933,baseLine true b.taxFreeInterest,
   taxLine true "Use filing status and living arrangement",dollars true base,
   dollars defaultLimit base,dollars joint base,dollars same base,
   taxLine separate "Married at close and filing separately",taxLine same "Spouses lived together at some time",
   dollars true adjusted,dollars defaultLimit adjusted,dollars joint adjusted,dollars same adjusted,
   baseLine true (Benefits.received p),baseLine true p.monthlyTitleII,baseLine true p.tierOneEquivalent,
   baseLine true net,baseLine deduction.isSome (deduction.getD (0,0)).2,
   baseLine true p.reductionReplacedByWC,baseLine true p.tierOneEquivalent,
   baseLine (q.tierOne3f3 ≤ p.tierOneEquivalent) (p.tierOneEquivalent-q.tierOne3f3),
   baseLine (q.tierOne3f3 ≤ p.tierOneEquivalent) q.tierOne3f3,
   quarterDate monthly.isSome (nextBenefitMonth (monthly.getD ⟨0,0,0⟩)),
   taxLine elect "Lump-sum method",
   baseLine elect ((x.election.map Benefits.allocated).getD 0),
   taxLine elect "Authorized election",frac elect back.toNat ++ result,
   taxLine elect "Attribute to year of generally applicable payment date",
   taxLine x.election.isSome "Prescribed filing required, revocation needs Secretary consent",
   taxLine (pensionFor q.purpose) "Special pension characterization",
   special .reduction22c3A,special .wages32c2,special .ira219f1,special .foreign911b1,
   taxLine (pensionFor q.purpose) "Treat benefits as pension or annuity for the specified use"]

def backpaySSA (elect : Bool) : SocialSupplement :=
  ⟨paidToTerry elect,0,0,0,0,0,some ⟨2024,12,31⟩,.ira219f1⟩

theorem lump_cap_and_state :
    socialTotals false (backpaySSA false) = some 3000 ∧
    socialTotals false (backpaySSA true) = some 2500 ∧
    socialTotals true (backpaySSA true) = some 0 ∧
    nextBenefitMonth ⟨2024,12,31⟩ = ⟨2025,1,1⟩ := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
