import TaxLaw.NativeSettlementElection
namespace TaxLaw.FiduciaryLaw
open Lean
open TrustIncome (Four classify)

/-- Whole dollars before computing tax. The 4952 lines and the
    special-rate gain amounts have already been determined. -/
structure NativePayment where
  election : NativeElection
  taxableWithout651And661 : Nat
  qualifiedDividends : Nat
  longTermNet : Int
  capitalNet : Int
  elected4952Line4g : Nat
  limit4952Line4e : Nat
  total1250And28Percent : Nat
  incomeTaxPaid : Nat
  exempt103 : Nat
  unusedEarlierEligible : Nat
  cashDistributed : Nat
  deriving Repr, ToJson, FromJson

/-- Form 1041-N Schedule D Part IV, lines 17-26. -/
def reduced646 (v : NativePayment) :=
  let q := v.qualifiedDividends - (v.elected4952Line4g-v.limit4952Line4e)
  let g := min v.longTermNet.toNat v.capitalNet.toNat -
                   min v.elected4952Line4g v.limit4952Line4e
  min v.taxableWithout651And661 (q+g-min g v.total1250And28Percent)

def eligible646 (q : NativePayment) :=
  q.taxableWithout651And661 - q.incomeTaxPaid + q.exempt103

structure NativeShare where
  taxTenthsOfDollar : Nat
  contributionInBeneficiaryIncome : Nat
  epReductionByContribution : Nat
  tiers : Four
  deriving DecidableEq, Repr, ToJson

def payments646 (ca : Bool) (q : NativePayment) : Option NativeShare :=
  if (determine646 ca q.election).electingForYear && q.incomeTaxPaid ≤ q.taxableWithout651And661 then
    some ⟨q.taxableWithout651And661-reduced646 q,0,0,
          classify q.cashDistributed (eligible646 q) q.unusedEarlierEligible q.election.sponsorAdjustedEPAtClose⟩
  else none

/-- The first two columns are excluded, the third a §301(c)(1)
    dividend and the fourth an excess over DNI. -/
def Exhausted (n a b c : Nat) (v : Four) :=
  v.top+v.next+v.third+v.remaining=n ∧ v.top≤a ∧ v.next≤b ∧ v.third≤c ∧
  (v.next+v.third+v.remaining>0 → v.top=a) ∧
  (v.third+v.remaining>0 → v.next=b) ∧ (v.remaining>0 → v.third=c)

theorem unique_waterfall (n a b c : Nat) (v : Four) :
    classify n a b c=v ↔ Exhausted n a b c v := by
  cases v
  simp [Exhausted,classify];omega

theorem cash_alaska (ca : Bool) (x : NativePayment) (v : NativeShare) :
  payments646 ca x = some v ↔ (determine646 ca x.election).electingForYear ∧
    x.incomeTaxPaid≤x.taxableWithout651And661 ∧
    v.taxTenthsOfDollar+reduced646 x=x.taxableWithout651And661 ∧
    v.contributionInBeneficiaryIncome=0 ∧ v.epReductionByContribution=0 ∧
    Exhausted x.cashDistributed (eligible646 x) x.unusedEarlierEligible
              x.election.sponsorAdjustedEPAtClose v.tiers := by
  have bound : reduced646 x ≤ x.taxableWithout651And661 := Nat.min_le_left _ _
  cases v
  simp [payments646,unique_waterfall];grind

/-- §646(i). One sponsor share. Use a common exact unit.
    Each list entry is a per-share contribution determined on
    its contribution date, on or after the election began. -/
def shareLoss (ca : Bool) (x : Nat × List Nat) := if ca then x.1 else x.1-x.2.sum

theorem loss_floor (ca : Bool) (x : Nat × List Nat) (n : Nat) :
    some (shareLoss ca x)=some n ↔
      (ca ∧ n=x.1) ∨ (¬ca ∧ n+x.2.sum=max x.1 x.2.sum) := by
  cases ca <;> simp [shareLoss] <;> omega

def alaskaCash : NativePayment :=
  ⟨alaskaElection true,20000,2000,10000,9000,2500,1000,1500,1300,100,5000,90000⟩

theorem taxable_and_excludable :
    payments646 false alaskaCash = some ⟨13000,0,0,⟨18800,5000,60000,6200⟩⟩ ∧
    payments646 true alaskaCash = none := by decide +kernel
end TaxLaw.FiduciaryLaw
