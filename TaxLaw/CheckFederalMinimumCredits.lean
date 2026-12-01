import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMinimumRates
import TaxLaw.MinimumForeign

namespace TaxLaw.CheckFederalMinimumCredits
open Lean StatutoryCheck

open MinimumLaw (Schedule)
open CheckFederalMinimumBasis (Exposure)
open CheckFederalMinimumRates (Charge Portions)

-- Include recapture only when it is present in the §26(b) total.
-- §26(b) already removes §55 and §59A. NIIT belongs to chapter 2A.
structure Regular where
  additionalChapterOneNet : Int := 0
  section42jk : Nat := 0
  section45e11C : Nat := 0
  section49b : Nat := 0
  section50a : Nat := 0
  foreign27 : Nat := 0
  deriving Repr, ToJson, FromJson

def excluded (x : Regular) := x.section42jk+x.section45e11C+x.section49b+x.section50a

def comparable (x : Regular) (unaveraged : Nat) :=
  (x.additionalChapterOneNet+unaveraged).toNat - (excluded x+x.foreign27)

def withoutIncreases (x : Regular) (gross : Nat) :=
  ((gross:Int)-x.foreign27+x.additionalChapterOneNet-x.section42jk-
    x.section49b-x.section50a-x.section45e11C).toNat

theorem unaveraged_tax (x : Regular) (gross : Nat) : comparable x gross = withoutIncreases x gross := by
  unfold comparable withoutIncreases excluded
  omega

structure Comparison where
  minimumBeforeCredit : Nat
  minimumForeignCredit : Nat
  tentativeMinimum : Nat
  comparativeRegular : Nat
  additional55 : Nat
  deriving Repr, DecidableEq, ToJson

-- §443(d) applies the short-period ratio to the annual tentative
-- minimum tax. For a full year or a final individual return use 12.
def impose (gross ftc regular beat months : Nat) : Comparison :=
  let tentative := ((gross-ftc)*months+6)/12
  let baseline := regular+beat
  ⟨gross,ftc,tentative,baseline,Corp.additional tentative regular beat⟩

def charged (gross ftc regular beat months : Nat) : Comparison :=
  let after := gross - min ftc gross
  let tmt := (6+months*after)/12
  ⟨gross,ftc,tmt,beat+regular,max (regular+beat) tmt - (regular+beat)⟩

theorem additional_only (gross ftc reg beat months : Nat) :
    impose gross ftc reg beat months = charged gross ftc reg beat months := by
  have h : gross - min ftc gross = gross-ftc := by omega
  simp only [impose,charged,h,Nat.mul_comm months,Nat.add_comm 6,Corp.additional,Comparison.mk.injEq, true_and]
  omega

structure Election where
  electedInEarlierYear : Bool
  firstClaimAfter1997 : Bool
  filingElection : Bool
  revokingElection : Bool
  revocationApproved : Bool
  deriving Repr, ToJson, FromJson

def simplified (x : Election) :=
  Alt.simplifiedForeign x.electedInEarlierYear x.firstClaimAfter1997 x.filingElection
    x.revokingElection x.revocationApproved

def simpler (x : Election) :=
  (x.firstClaimAfter1997 && x.filingElection) ||
    (x.electedInEarlierYear && (!x.revocationApproved || !x.revokingElection))

theorem election_persists (x : Election) : simplified x = simpler x := by
  simp [simplified,simpler,Alt.simplifiedForeign,Bool.or_comm]

-- Form 1116 parts III–IV. Supply one row per distinct basket.
-- The signed numerators are after source, loss and rate adjustments.
structure Basket where
  foreignAMT17 : Int
  foreignRegular17 : Int
  availableAMT14 : Nat
  increase960c : Nat
  deriving Repr, ToJson, FromJson

def credited (simple : Bool) (world tax : Nat) (b : Basket) :=
  let cap := Alt.amtFTC false simple b.foreignAMT17.toNat b.foreignRegular17.toNat world tax tax
  min b.availableAMT14 (cap+b.increase960c)

def basketLimit (simple : Bool) (world tax : Nat) (b : Basket) : Nat :=
  let amount := if simple then b.foreignRegular17.toNat else b.foreignAMT17.toNat
  let share := (tax*min amount world+world/2)/world
  min (b.increase960c+min share tax) b.availableAMT14

theorem separate_limits (simple : Bool) (world tax : Nat) (b : Basket) :
    credited simple world tax b = basketLimit simple world tax b := by
  by_cases h : world=0 <;> simp [h,credited,Alt.amtFTC,basketLimit,Nat.min_comm,Nat.add_comm]

-- Form 6251 instructions, AMT Worksheet for Form 1116 line 18.
-- Four decimal places are the factors printed by the IRS.
def worksheet18 (a : Exposure) (p : Portions) :=
  let remove := 1071*p.twentyFive4+2857*p.twenty4+4643*p.fifteen4+10000*p.zero4
  (a.amti4.toNat*10000-remove+20000)/40000

inductive World where
  | unadjusted | rateWorksheet | computed1116Line18 (dollars : Nat)
  deriving Repr, ToJson, FromJson

def denominator (a : Exposure) (p : Portions) : World → Nat
  | .unadjusted => (a.amti4.toNat+2)/4
  | .rateWorksheet => worksheet18 a p
  | .computed1116Line18 v => v

inductive Foreign where
  | noCredit
  | election904j (allForeignGrossQualifiedPassive allOnPayeeStatements : Bool)
      (creditableTaxCents : Nat)
  | form1116Line35 (amount : Nat)
  | categories (election : Election) (world : World) (baskets : List Basket)
      (boycott34 : Nat)
  deriving Repr, ToJson, FromJson

def smallElection (s : Schedule) (passive shown : Bool) (amount : Nat) :=
  s != .estateTrust && passive && shown && amount ≤ (if s == .living .mfj then 60000 else 30000)

def credit (s : Schedule) (a : Exposure) (c : Charge) (regular gross : Nat) : Foreign → Option Nat
  | .noCredit => some 0
  | .election904j p b v =>
    if smallElection s p b v && regular ≤ (v+50)/100 then some regular else none
  | .form1116Line35 v => some v
  | .categories e w baskets boycott =>
    let d := denominator a c.portions w
    let total := (baskets.map (credited (simplified e) d gross)).sum
    some (min gross total-boycott)

def creditAllowed (s : Schedule) (a : Exposure) (c : Charge) (regular gross : Nat) : Foreign → Option Nat
  | .noCredit => some 0
  | .election904j p b v =>
    if p ∧ b ∧ s ≠ .estateTrust ∧ (v ≤ 30000 ∨ (s = .living .mfj ∧ v ≤ 60000)) ∧
       100*regular ≤ v+50 then some regular else none
  | .form1116Line35 v => some v
  | .categories e w categories reduction =>
    let limits := categories.map (basketLimit (simpler e) (denominator a c.portions w) gross)
    some (min (limits.sum-reduction) (gross-reduction))

theorem distinct_foreign_credits (s : Schedule) (a : Exposure) (c : Charge) (r t : Nat) (f : Foreign) :
    credit s a c r t f = creditAllowed s a c r t f := by
  cases f with
  | noCredit | form1116Line35 => rfl
  | election904j p b v =>
    by_cases k : s = .living .mfj <;> simp [credit,creditAllowed,smallElection,k] <;> grind
  | categories e w bs boycott =>
    have eqB : credited (simplified e) (denominator a c.portions w) t =
        basketLimit (simpler e) (denominator a c.portions w) t := by
      rw [election_persists]
      funext b
      exact separate_limits _ _ _ _
    simp only [credit,creditAllowed,eqB,Option.some.injEq]
    omega

theorem foreign_amounts_and_short_ratio :
    let b : Basket := ⟨20000,70000,20000,100⟩
    credited false 100000 15000 b = 3100 ∧ credited true 100000 15000 b = 10600 ∧
    smallElection (.living .qss) true true 30001 = false ∧
    smallElection (.living .mfj) true true 60000 = true ∧
    impose 40000 8000 10000 0 6 = ⟨40000,8000,16000,10000,6000⟩ := by decide +kernel

end TaxLaw.CheckFederalMinimumCredits
