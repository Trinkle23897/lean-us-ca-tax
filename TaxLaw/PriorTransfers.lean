import TaxLaw.ForeignDeathCredits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

/-- This interest (or one half of a split gift) is wholly deductible
or wholly taxable. Divide partially deductible interests first. -/
structure PriorHalf where
  periodTaxCents : Nat
  beforeSpecificExemption : Nat
  valueAtGiftReduced2503 : Nat
  charitableOrMaritalGiftReduction : Nat
  giftValueInGrossNetOfExclusion : Nat
  deathValueInGrossNetOfExclusion : Nat
  deriving Repr, ToJson, FromJson
def halfGiftAmount (h : PriorHalf) := h.valueAtGiftReduced2503 - h.charitableOrMaritalGiftReduction
def taxForHalf (h : PriorHalf) :=
  if h.beforeSpecificExemption = 0 then 0 else
    DRD.ratio (halfGiftAmount h) h.beforeSpecificExemption h.periodTaxCents
structure OldEstateGift where
  includedAtDeath : Bool
  date : Date
  donor : PriorHalf
  otherUnder2513 : Option PriorHalf
  estateMarital : Bool
  estateCharitable : Bool
  taxAfter2010 : Nat
  grossAfterCharityAndMarital : Nat
  periodAndReductionsChecked : Bool
  deriving Repr, ToJson, FromJson
def halves2012 (x : OldEstateGift) := x.donor :: x.otherUnder2513.toList
def pre77Details (x : OldEstateGift) : Succession.PreGift :=
  let parts := halves2012 x
  ⟨x.date,(parts.map taxForHalf).sum,(parts.map PriorHalf.giftValueInGrossNetOfExclusion).sum,
   (parts.map PriorHalf.deathValueInGrossNetOfExclusion).sum,x.estateMarital || x.estateCharitable⟩
def validOldCredit (x : OldEstateGift) :=
  x.includedAtDeath && x.date.valid && x.grossAfterCharityAndMarital > 0 && x.periodAndReductionsChecked &&
    (halves2012 x).all (fun p => halfGiftAmount p ≤ p.beforeSpecificExemption)
def pre77Rows (x : OldEstateGift) : List EstimateLine :=
  let v := pre77Details x
  let valid := validOldCredit x
  let old := valid && x.date.year ≤ 1976
  let split := old && x.otherUnder2513.isSome
  let included := if v.maritalOrCharity then 0 else min v.giftNetInGross v.deathNetInGross
  [installmentLine valid (Succession.olderCredit v x.taxAfter2010 x.grossAfterCharityAndMarital) ++
     missingEstimate (x.includedAtDeath && !valid) "Confirm both periods, attributable tax and exclusions.",
   baseLine old included,baseLine old v.giftNetInGross ++ baseLine old v.deathNetInGross,
   baseLine (old && x.estateMarital) 0,baseLine (old && x.estateCharitable) 0,
   taxLine split "Both halves under §2513.",
   installmentLine split v.attributableGiftTaxPaidCentsIncludingBothHalves,
   baseLine split included,
   taxLine old (if x.date.year < 1971 then "Use annual paid tax." else "Use quarterly paid tax.") ++
     (halves2012 x).flatMap (fun p => installmentLine old (taxForHalf p)),
   baseLine old ((halves2012 x).map halfGiftAmount).sum,
   taxUnless valid (x.date.year > 1976) "Paid gift tax may qualify for §2012."]

structure TransferredInterest where
  key : Nat
  died : Date
  specialSpouse2056d3 : Bool
  valueOnFormerReturn : Nat
  adjustedFormerBase : Nat
  paidIncludingEligibleCreditsCents : Nat
  burdenOfDeathTaxes : Nat
  encumbrances : Nat
  spousalDeduction : Nat
  recapture2032A : Option Date
  valueWithout2032A : Nat
  adjustedBaseWithout2032A : Nat
  additional2032ACents : Nat
  deriving Repr, ToJson, FromJson
def recomputeFarm (death : Date) (p : TransferredInterest) :=
  p.recapture2032A.any fun d => d.valid && d.stamp < (Succession.later death 24).stamp
def priorTransfer (death : Date) (p : TransferredInterest) : Succession.PriorEstate :=
  let redo := recomputeFarm death p
  let value := if redo then p.valueWithout2032A else p.valueOnFormerReturn
  let denom := if redo then p.adjustedBaseWithout2032A else p.adjustedFormerBase
  let net := value-p.burdenOfDeathTaxes-p.encumbrances-p.spousalDeduction
  ⟨p.died,p.specialSpouse2056d3,
   p.paidIncludingEligibleCreditsCents+(if redo then p.additional2032ACents else 0),denom,net,0⟩

structure PriorTransfers where
  death : Date
  afterOtherCreditsCents : Nat
  taxWithoutAllQualifyingTransfersCents : Nat
  charity : Nat
  grossAfterExpensesAndLosses : Nat
  adjustedDenominatorsAndCounterfactualConfirmed : Bool
  interests : List TransferredInterest
  deriving Repr, ToJson, FromJson
def recentTransfers (q : PriorTransfers) :=
  (q.interests.map (priorTransfer q.death)).filter (fun x => Succession.agePercent q.death x > 0)
def transferLimit (q : PriorTransfers) :=
  q.afterOtherCreditsCents-q.taxWithoutAllQualifyingTransfersCents
def eligibleTransferred (q : PriorTransfers) :=
  ((recentTransfers q).map Succession.PriorEstate.netTransferred).sum
def priorShare (q : PriorTransfers) (t : Succession.PriorEstate) :=
  if eligibleTransferred q = 0 then 0 else
  let share := DRD.ratio t.netTransferred (eligibleTransferred q) (transferLimit q)
  Succession.priorCredit q.death share t
def priorTotal (q : PriorTransfers) :=
  min (transferLimit q) ((recentTransfers q).map (priorShare q)).sum
def checkedTransfers (q : PriorTransfers) :=
  let names := q.interests.map TransferredInterest.key
  q.death.valid && q.adjustedDenominatorsAndCounterfactualConfirmed &&
    names.length == names.eraseDups.length && q.grossAfterExpensesAndLosses ≥ q.charity &&
    q.interests.all (fun x => x.died.valid && x.recapture2032A.all
      (fun d => d.valid && d.stamp ≥ x.died.stamp)) &&
    (recentTransfers q).all (fun x => x.adjustedTransferorBase > 0)

theorem transfer_limit_once (q : PriorTransfers) :
    priorTotal q ≤ transferLimit q ∧ priorTotal q ≤ q.afterOtherCreditsCents := by
  unfold priorTotal transferLimit
  omega

def priorEstateRows (q : PriorTransfers) : List EstimateLine :=
  let ok := checkedTransfers q
  let paid := recentTransfers q
  let retained := q.interests.filter (fun p => Succession.agePercent q.death (priorTransfer q.death p) > 0)
  let pct := fun (rate : Nat) => installmentLine ok
       ((paid.filter (fun t => Succession.agePercent q.death t == rate)).map (priorShare q)).sum
  let special := retained.filter (recomputeFarm q.death)
  [installmentLine ok (priorTotal q) ++ pct 100 ++
     missingEstimate (!ok) "Confirm the aggregate recomputation, valuations and each separate transferor.",
   pct 80,pct 60,pct 40,pct 20,
   taxLine ok "Allocate the transferor's tax including eligible §§2012 and 2013 credits." ++
    paid.flatMap (fun t => installmentLine ok
      (DRD.ratio t.netTransferred t.adjustedTransferorBase t.transferorPaidAdjustedCents)),
   installmentLine ok (transferLimit q),installmentLine ok q.afterOtherCreditsCents,
   installmentLine ok q.taxWithoutAllQualifyingTransfersCents,
   shareLine (ok && q.charity>0) (q.charity*eligibleTransferred q) q.grossAfterExpensesAndLosses,
   baseLine (ok && paid.length > 1) (eligibleTransferred q) ++
     taxLine (ok && paid.length > 1) "Allocate the single U.S. tax limit in proportion to net transferred value.",
   baseLine ok (eligibleTransferred q),
   baseLine ok (retained.map TransferredInterest.burdenOfDeathTaxes).sum,
   baseLine ok (retained.map TransferredInterest.encumbrances).sum,
   baseLine ok (retained.map TransferredInterest.spousalDeduction).sum,
   taxLine ok "Include beneficial interests and general powers of appointment.",
   numbers ok special.length,
   installmentLine (ok && !special.isEmpty) (special.map TransferredInterest.additional2032ACents).sum,
   baseLine (ok && !special.isEmpty) (special.map TransferredInterest.valueWithout2032A).sum]

def oldEstateExample : OldEstateGift :=
  let half : PriorHalf := ⟨2000000,100000,70000,0,70000,80000⟩
  ⟨true,⟨1976,12,31⟩,half,some half,false,false,105000000,21000000,true⟩
def donorInterest (i : Nat) (d : Date) : TransferredInterest :=
  ⟨i,d,false,1500000,20000000,400000000,300000,200000,0,none,0,0,0⟩
def priorExample (recent : Bool) : PriorTransfers :=
  ⟨⟨2025,3,1⟩,31000000,0,0,14990000,true,
    [donorInterest 1 (if recent then ⟨2023,3,1⟩ else ⟨2023,2,28⟩),donorInterest 2 ⟨2019,3,1⟩]⟩
theorem apportion_before_aging :
    priorTotal (priorExample true) = 24800000 ∧
    priorTotal (priorExample false) = 21700000 ∧
    Succession.olderCredit (pre77Details oldEstateExample) 105000000 21000000 = 700000 := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
