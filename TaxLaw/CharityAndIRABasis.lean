import TaxLaw.CharityAndRemainder
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
open Retirement (Gift)
/-- QCD to one public charity in 2025. Value is the total value
    including this payout. No other distribution, conversion,
    late basis, adjustments or split interests. -/
structure FromIRA where
  born : Date
  paid : Date
  gift : Gift
  ongoingSEPOrSIMPLE : Bool
  supportingOrganization509OrDAF : Bool
  entirelyEligible170BeforeLimited : Bool
  combinedValue : Nat
  combinedCost : Nat
  noOtherOutflowAndPoolsEstablished : Bool
  deriving Repr, ToJson, FromJson

def establishedQCD (p : FromIRA) :=
  p.born.valid && p.paid.valid2025 && p.born.stamp ≤ p.paid.stamp && (ISO.afterMonths p.born 846).valid &&
   p.gift.amount ≤ p.combinedValue && p.combinedCost ≤ p.combinedValue &&
   p.gift.pastExclusionReductions ≤ p.gift.deductions219StartingYear70half &&
   p.noOtherOutflowAndPoolsEstablished && (p.gift.amount ≤ 108000 || p.combinedCost == 0)

def qcdChannel (p : FromIRA) :=
  Retirement.eligibleQCD p.gift p.born p.paid && !p.ongoingSEPOrSIMPLE &&
  !p.supportingOrganization509OrDAF && p.entirelyEligible170BeforeLimited

structure DirectEffect where
  eligibleQCD : Nat
  qcdExcluded : Nat
  taxable : Nat
  basisRecovered : Nat
  remainingBasis : Nat
  offeredForItemization : Nat
  reductionCarry : Nat
  deriving Repr, DecidableEq, ToJson

def allocateGift (p : FromIRA) : DirectEffect :=
  let eligible := min p.gift.amount (p.combinedValue-p.combinedCost)
  let capped := min eligible 108000
  let accumulated := Retirement.offsetQCD p.gift
  let excluded := capped-accumulated
  let recovered := p.gift.amount-eligible
  ⟨eligible,excluded,eligible-excluded,recovered,p.combinedCost-recovered,p.gift.amount-excluded,accumulated-capped⟩

def outrightIRA (p : FromIRA) : Option (Option DirectEffect) :=
  if establishedQCD p then some (if qcdChannel p then some (allocateGift p) else none) else none

def QualifiesOutright (p : FromIRA) :=
  ¬p.ongoingSEPOrSIMPLE ∧ p.gift.trusteeToEligibleOutrightPublicCharity ∧
  ¬p.supportingOrganization509OrDAF ∧ (ISO.afterMonths p.born 846).stamp ≤ p.paid.stamp ∧
   p.entirelyEligible170BeforeLimited

def ByBasis (p : FromIRA) (v : DirectEffect) :=
  v.eligibleQCD ≤ p.combinedValue-p.combinedCost ∧
  (v.basisRecovered=0 ∨ v.eligibleQCD=p.combinedValue-p.combinedCost) ∧
  v.eligibleQCD+v.basisRecovered=p.gift.amount ∧ v.basisRecovered+v.remainingBasis=p.combinedCost ∧
  reducedQCD ⟨v.eligibleQCD,0,p.gift.deductions219StartingYear70half,p.gift.pastExclusionReductions⟩ =
     some (v.qcdExcluded,v.reductionCarry) ∧
  v.qcdExcluded+v.taxable=v.eligibleQCD ∧ v.offeredForItemization=v.taxable+v.basisRecovered

theorem recover_after_taxable_first (p : FromIRA) (h : establishedQCD p) (v : DirectEffect) :
    allocateGift p = v ↔ ByBasis p v := by
  have b : p.gift.amount ≤ p.combinedValue ∧ p.combinedCost ≤ p.combinedValue ∧
      p.gift.pastExclusionReductions ≤ p.gift.deductions219StartingYear70half := by
    simp [establishedQCD] at h;grind
  let g := p.gift
  let t := min g.amount (p.combinedValue-p.combinedCost)
  let e := min t 108000 - Retirement.offsetQCD g
  let carry := Retirement.offsetQCD g - min t 108000
  have window : e ≤ t := Nat.le_trans (Nat.sub_le ..) (Nat.min_le_left ..)
  have rule : reducedQCD ⟨t,0,g.deductions219StartingYear70half,g.pastExclusionReductions⟩ =
      some (e,carry) := by
    simp [g,reducedQCD,Nat.not_lt.mpr b.2.2,e,carry,Retirement.offsetQCD,Nat.min_comm]
  have cap : g.amount-t ≤ p.combinedCost := by simp only [t,g];omega
  have close : t+ (g.amount-t)=g.amount := by simp only [t];omega
  constructor
  · rintro rfl
    change t ≤ _ ∧ (g.amount-t=0 ∨ t=_) ∧ t+(g.amount-t)=_ ∧
      g.amount-t+(p.combinedCost-(g.amount-t))=_ ∧ _ ∧ e+(t-e)=t ∧ g.amount-e=t-e+(g.amount-t)
    exact ⟨Nat.min_le_right .., by simp only [t];omega,close, by omega,rule, by omega, by omega⟩
  · rintro ⟨bound,empty,transfer,cost,excluded,net,offered⟩
    change v.eligibleQCD + v.basisRecovered = g.amount at transfer
    have eq : v.eligibleQCD = t := by simp only [t];omega
    rw [eq,rule,Option.some.injEq,Prod.mk.injEq] at excluded
    cases v
    change DirectEffect.mk t e (t-e) (g.amount-t) (p.combinedCost-(g.amount-t)) (g.amount-e) carry = _
    simp only [DirectEffect.mk.injEq] at *
    omega

theorem one_transfer_one_exclusion (p : FromIRA) (v : Option DirectEffect) :
    outrightIRA p = some v ↔ establishedQCD p ∧
      ((QualifiesOutright p ∧ ∃ e, v=some e ∧ ByBasis p e) ∨
       (¬QualifiesOutright p ∧ v=none)) := by
  by_cases h:establishedQCD p
  · have c : qcdChannel p ↔ QualifiesOutright p := by
      simp [establishedQCD] at h
      simp [qcdChannel,QualifiesOutright,Retirement.eligibleQCD];grind
    simp [outrightIRA,h,←c,←recover_after_taxable_first p h];grind
  · simp [outrightIRA,h]

/-- Pub. 590-B, 'Amy'. The month and day of birth are synthetic. -/
def amy : FromIRA :=
  ⟨⟨1950,1,20⟩,⟨2025,12,23⟩,⟨true,25000,0,0⟩,false,false,true,30000,10000,true⟩

theorem pub590b_amy : outrightIRA amy = some (some ⟨20000,20000,0,5000,5000,5000,0⟩) := by decide +kernel
end TaxLaw.RetirementLaw
