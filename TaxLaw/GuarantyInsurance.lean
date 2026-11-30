import TaxLaw.PolicyAcquisition
import TaxLaw.SmallNonlifeElection

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

inductive GuarantyPolicy where
  | mortgage | lease | exemptObligation
  deriving Repr, DecidableEq, ToJson, FromJson
structure GuarantyLedger where
  kind : GuarantyPolicy
  requiredByStateCents : Nat
  relevantPremiumsEarnedCents : Nat
  priorUndeductedWithinCapsOldestFirst : List Nat
  incomeBeforeDeductionAndNOLCarrybackCents : Nat
  deductionSupportedByTaxAndLossBondsCents : Nat
  timelyOrApprovedLateWithInterestAndPenalties : Bool
  openingAccountOldestFirst : List Nat
  currentStateReservePost1966Cents : Nat
  nolBefore5cCents : Nat
  improperSubtractionsBondsRedeemedCents : Nat
  ceasedBusinessOrOutside831NextYear : Bool
  transferred381a : Bool
  deriving Repr, ToJson, FromJson

structure GuarantyClose where
  addition : Nat
  allowed : Nat
  expired : Nat
  aboveReserve : Nat
  offsetNOL : Nat
  improper : Nat
  accelerated : Nat
  included : Nat
  nextUndeducted : List Nat
  nextAccount : List Nat
  deriving Repr, DecidableEq, ToJson
def guarantyTerm (k : GuarantyPolicy) := if k == .exemptObligation then 20 else 10
def closeGuaranty (x : GuarantyLedger) : Option GuarantyClose := do
  let ys := x.priorUndeductedWithinCapsOldestFirst
  let xs := x.openingAccountOldestFirst
  guard (ys.length == 8 && xs.length == guarantyTerm x.kind)
  let addition := min x.requiredByStateCents (x.relevantPremiumsEarnedCents/2)
  let bought := if x.timelyOrApprovedLateWithInterestAndPenalties then x.deductionSupportedByTaxAndLossBondsCents else 0
  let allowed := min bought (min x.incomeBeforeDeductionAndNOLCarrybackCents (addition+ys.sum))
  let expired := xs.headD 0
  let left := xs.tail.sum + allowed
  let above := left-x.currentStateReservePost1966Cents
  let nol := min (left-above) x.nolBefore5cCents
  let improper := x.improperSubtractionsBondsRedeemedCents
  guard (improper ≤ left-above-nol)
  let endAccount := x.ceasedBusinessOrOutside831NextYear && !x.transferred381a
  let accel := if endAccount then left-above-nol-improper else 0
  let withdrawals := above+nol+improper+accel
  -- reduceLatest draws from the head. Supplying oldest first implements FIFO.
  let next := Insurers.reduceLatest withdrawals (xs.tail ++ [allowed])
  let carry := Insurers.reduceLatest allowed (ys ++ [addition])
  return ⟨addition,allowed,expired,above,nol,improper,accel,expired+withdrawals,carry.tail,next⟩

def account832Rows (x : Option GuarantyLedger) : List Finding :=
  let b := x.bind closeGuaranty
  let ok := b.isSome
  let item := fun (f : GuarantyClose → Nat) => centsIf ok ((b.map f).getD 0)
  let line := fun (f : GuarantyLedger → Nat) => centsIf ok ((x.map f).getD 0)
  [instructionIf ok "Maintain the guaranty account and eight years of unused state additions." ++
     reviewIf (x.isSome && !ok) "Check all vintages, bond redemptions and additions since 1967.",
   item (·.allowed),item (·.addition),line (fun r => r.priorUndeductedWithinCapsOldestFirst.sum),
   line (·.incomeBeforeDeductionAndNOLCarrybackCents) ++ instructionIf ok "Apply the 50% premium cap and oldest amounts first.",
   line (·.deductionSupportedByTaxAndLossBondsCents) ++
     instructionIf ok "Purchase by the payment deadline or within approved time with all interest and penalties paid.",
   item (fun r => r.nextAccount.sum),item (·.allowed),item (·.included),
   item (·.expired),item (·.aboveReserve),item (·.offsetNOL),item (·.improper),
   item (·.accelerated) ++ instructionIf ok "Recognize the balance in the last §831 year unless transferred under §381(a).",
   countIf ok ((x.map (fun q => guarantyTerm q.kind)).getD 0) ++
     instructionIf (ok && x.any (fun q => q.kind == .exemptObligation)) "Include declining-revenue losses."]

def mortgageCompany (carryTransaction : Bool) : GuarantyLedger :=
  ⟨.mortgage,12500000,20000000,1000000 :: List.replicate 7 0,20000000,9000000,true,
   [2000000,4000000,8000000] ++ List.replicate 7 0,17000000,0,0,true,carryTransaction⟩
theorem guaranty_vintages_draw_in_order :
    (closeGuaranty (mortgageCompany true)).map (fun t =>
      (t.included,t.nextUndeducted.sum,t.nextAccount.headD 0,t.nextAccount.sum)) =
      some (6000000,2000000,0,17000000) ∧
    (closeGuaranty (mortgageCompany false)).map (fun t => (t.included,t.nextAccount.sum)) =
      some (23000000,0) := by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
