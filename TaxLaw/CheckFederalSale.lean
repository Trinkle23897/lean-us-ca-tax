import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckFederalSale
open Lean StatutoryCheck

-- Keep separate bases for gain and loss. Capitalization, prior-year
-- carryover basis and §1016 adjustments can differ between the two.
structure Basis where
  gain : Nat
  loss : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Origin where
  | cost (paidCents own164dTaxCents assumedSellerTaxNotInPriceCents : Nat)
  | statutory (basis : Basis)
  deriving Repr, ToJson, FromJson

def purchase : Origin → Basis
  | .cost c own sellers => let n := c - own + sellers; ⟨n,n⟩
  | .statutory b => b

def purchased (o : Origin) (b : Basis) : Prop :=
  match o with
  | .cost c own sellers => b.gain = b.loss ∧ b.gain = sellers + (c-own)
  | .statutory initial => b = initial

theorem initial_basis (o : Origin) (b : Basis) : purchase o = b ↔ purchased o b := by
  cases o <;> cases b <;> simp [purchase,purchased] <;> grind

structure Proceeds where
  cashCents : Nat
  noncashValueCents : Nat
  liabilitiesRelievedCents : Nat
  separateRecourseDischargeCents : Nat
  acquisitionDebtOutsideBasisCents : Nat
  buyerPaidSeller164dTaxCents : Nat
  reimbursedBuyer164dTaxCents : Nat
  portionPaidAndCapitalized266InEarlierYearCents : Nat
  sellingCostsCents : Nat
  deriving Repr, ToJson, FromJson

def realized (v : Proceeds) : Int :=
  let debts := v.liabilitiesRelievedCents - v.separateRecourseDischargeCents - v.acquisitionDebtOutsideBasisCents
  let buyer := v.reimbursedBuyer164dTaxCents - v.portionPaidAndCapitalized266InEarlierYearCents
  (v.cashCents : Int) + v.noncashValueCents + debts + v.buyerPaidSeller164dTaxCents -
    buyer - v.sellingCostsCents

def proceedsOK (v : Proceeds) :=
  v.separateRecourseDischargeCents + v.acquisitionDebtOutsideBasisCents ≤ v.liabilitiesRelievedCents &&
    v.reimbursedBuyer164dTaxCents ≤ v.cashCents + v.noncashValueCents &&
    v.portionPaidAndCapitalized266InEarlierYearCents ≤ v.reimbursedBuyer164dTaxCents

def consideration (v : Proceeds) : Int :=
  let received := v.buyerPaidSeller164dTaxCents + v.cashCents + v.noncashValueCents +
    v.liabilitiesRelievedCents + v.portionPaidAndCapitalized266InEarlierYearCents
  let offsets := v.sellingCostsCents + v.reimbursedBuyer164dTaxCents +
    v.acquisitionDebtOutsideBasisCents + v.separateRecourseDischargeCents
  (received : Int) - offsets

theorem net_receipts (v : Proceeds) (h : proceedsOK v) : realized v = consideration v := by
  simp only [proceedsOK,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [realized,consideration]
  omega

inductive Interest where
  | life | years | trustIncome | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Title where
  initial : Origin
  increases1016 : Basis
  decreases1016 : Basis
  interest : Interest
  allInterestsTransferredInTransaction : Bool
  adjustedPortionFromWhole1014or1015or1041 : Basis
  deriving Repr, ToJson, FromJson

def adjusted (t : Title) : Basis :=
  let b := purchase t.initial
  let q := if t.interest != .other && !t.allInterestsTransferredInTransaction
    then t.adjustedPortionFromWhole1014or1015or1041 else ⟨0,0⟩
  ⟨b.gain+t.increases1016.gain-t.decreases1016.gain-q.gain,
    b.loss+t.increases1016.loss-t.decreases1016.loss-q.loss⟩

def allowedBasis (t : Title) : Basis :=
  let b := purchase t.initial
  let g := t.increases1016.gain+b.gain
  let l := t.increases1016.loss+b.loss
  if t.allInterestsTransferredInTransaction = false ∧ t.interest ∈ [Interest.life,.years,.trustIncome] then
    ⟨g-(t.adjustedPortionFromWhole1014or1015or1041.gain+t.decreases1016.gain),
     l-(t.adjustedPortionFromWhole1014or1015or1041.loss+t.decreases1016.loss)⟩
  else ⟨g-t.decreases1016.gain,l-t.decreases1016.loss⟩

theorem term_and_whole (t : Title) : adjusted t = allowedBasis t := by
  cases a : t.interest <;> cases c : t.allInterestsTransferredInTransaction <;>
    simp [adjusted,allowedBasis,a,c] <;> omega

structure PartGift where
  wholeFairValueCents : Nat
  deductible170NowCents : Nat
  carryover170Cents : Nat
  postponed170a3Cents : Nat
  deriving Repr, ToJson, FromJson

def denominator (gift : Option PartGift) : Nat :=
  match gift with
  | none => 1
  | some x => if x.deductible170NowCents+x.carryover170Cents+x.postponed170a3Cents > 0 then x.wholeFairValueCents else 1

def share (gift : Option PartGift) (price : Int) : Nat :=
  if gift.any (fun x => x.deductible170NowCents+x.carryover170Cents+x.postponed170a3Cents > 0) then price.toNat else 1

def allocation (gift : Option PartGift) (price : Int) : Nat × Nat :=
  match gift with
  | none => (1,1)
  | some d => if d.deductible170NowCents = 0 ∧ d.postponed170a3Cents = 0 ∧ d.carryover170Cents = 0
      then (1,1) else (price.toNat,d.wholeFairValueCents)

theorem charitable_fraction (p : Option PartGift) (r : Int) :
    (share p r,denominator p) = allocation p r := by
  cases p <;> simp [share,denominator,allocation]
  grind

structure Fraction where
  numeratorCents : Int
  denominator : Nat
  deriving Repr, DecidableEq, ToJson, FromJson

-- Installments are principal payments, excluding interest and
-- including deemed payments. Recapture is immediate in the year
-- of sale. The §453 contract price is an external tax base.
inductive Recognition where
  | full
  | nonrecognition (gainDeferredCents lossDeferredCents : Nat)
  | installment (contractPriceCents thisYearPrincipalCents recaptureCents : Nat) (soldThisYear : Bool)
  | otherDisposition
  deriving Repr, ToJson, FromJson

def recognition (k : Recognition) (gain loss den : Nat) : Option Fraction :=
  match k with
  | .full => some ⟨(gain : Int)-loss,den⟩
  | .nonrecognition g l => some ⟨((gain-g*den : Nat) : Int) - (loss-l*den : Nat),den⟩
  | .installment contract paid recapture thisYear =>
    let prior := recapture*den
    let now := if thisYear then prior*contract else 0
    some ⟨(now+(gain-prior)*paid : Nat),den*contract⟩
  | .otherDisposition => none

def recognized (k : Recognition) (gain loss d : Nat) : Option Fraction :=
  match k with
  | .full => some ⟨- (loss : Int) + gain,d⟩
  | .nonrecognition g l => some ⟨(gain : Int) - loss + min loss (l*d) - min gain (g*d),d⟩
  | .installment total receipt ordinary year =>
    let grossProfit := gain - d*ordinary
    let due := receipt*grossProfit + if year then total*(d*ordinary) else 0
    some ⟨due,total*d⟩
  | .otherDisposition => none

theorem recognized_now (r : Recognition) (g l d : Nat) : recognition r g l d = recognized r g l d := by
  cases r with
  | full | nonrecognition => simp [recognition,recognized]; omega
  | otherDisposition => rfl
  | installment a b c h => cases h <;> simp [recognition,recognized,Nat.mul_comm,Nat.add_comm]

structure Transaction where
  title : Title
  price : Proceeds
  giftPart : Option PartGift
  recognition : Recognition
  deriving Repr, ToJson, FromJson

structure Result where
  realizedCents : Int
  gainBasisNumeratorCents : Nat
  lossBasisCents : Nat
  denominator : Nat
  gainNumeratorCents : Nat
  lossNumeratorCents : Nat
  recognized : Option Fraction
  deriving Repr, DecidableEq, ToJson

def compute (x : Transaction) : Result :=
  let r := realized x.price
  let d := denominator x.giftPart
  let b := adjusted x.title
  let cost := b.gain * share x.giftPart r
  let gain := (r*d - cost).toNat
  let loss := if x.giftPart.isSome then 0 else ((b.loss : Int)-r).toNat * d
  ⟨r,cost,b.loss,d,gain,loss,recognition x.recognition gain loss d⟩

def saleValue (x : Transaction) : Result :=
  let r := consideration x.price
  let b := allowedBasis x.title
  let (p,d) := allocation x.giftPart r
  let excess := r*d - (p*b.gain : Nat)
  let gain := if excess > 0 then excess.toNat else 0
  let loss := if x.giftPart.isNone && r < b.loss then d*((b.loss : Int)-r).toNat else 0
  ⟨r,p*b.gain,b.loss,d,gain,loss,recognized x.recognition gain loss d⟩

theorem sale_exact (x : Transaction) (h : proceedsOK x.price) : compute x = saleValue x := by
  have g (v : Int) : (if v > 0 then v.toNat else 0) = v.toNat := by split <;> omega
  have l (r : Int) (a b : Nat) (p : Option PartGift) :
      (if p.isNone && r < b then a*((b : Int)-r).toNat else 0) =
      (if p.isSome then 0 else ((b : Int)-r).toNat*a) := by
    by_cases low : r < b
    · cases p <;> simp [low,Nat.mul_comm]
    have z : ((b : Int)-r).toNat = 0 := by omega
    cases p <;> simp [low,z]
  simp only [compute,saleValue,← charitable_fraction,term_and_whole,net_receipts x.price h,recognized_now,l,g]
  rw [Nat.mul_comm (allowedBasis x.title).gain]

def originOK : Origin → Bool
  | .cost c tax _ => decide (tax ≤ c)
  | .statutory _ => true

def supported (x : Transaction) :=
  let v := compute x
  let b := purchase x.title.initial
  originOK x.title.initial && proceedsOK x.price &&
    x.title.decreases1016.gain+x.title.adjustedPortionFromWhole1014or1015or1041.gain ≤ b.gain+x.title.increases1016.gain &&
    x.title.decreases1016.loss+x.title.adjustedPortionFromWhole1014or1015or1041.loss ≤ b.loss+x.title.increases1016.loss &&
    (adjusted x.title).loss ≤ (adjusted x.title).gain &&
    x.giftPart.all (fun d => d.wholeFairValueCents > 0 && 0 ≤ v.realizedCents && v.realizedCents ≤ d.wholeFairValueCents) &&
    match x.recognition with
    | .installment c p now _ => c > 0 && p ≤ c && v.lossNumeratorCents == 0 && now*v.denominator ≤ v.gainNumeratorCents
    | .nonrecognition g l => g*v.denominator ≤ v.gainNumeratorCents && l*v.denominator ≤ v.lossNumeratorCents
    | _ => true

inductive Facts where
  | continuingOwnership | disposition (event : Transaction)
  deriving Repr, ToJson, FromJson

def missing := "Reconcile cost, allocated basis, tax and debt relief, gift valuation and the special recognition figures"

def run : Facts → Outcome Result
  | .continuingOwnership => .outside
  | .disposition t => if supported t then .ordinary (compute t) else .needs missing

def law : Facts → Outcome Result → Prop
  | .continuingOwnership,y => y = .outside
  | .disposition t,y => supported t = false ∧ y = .needs missing ∨
        supported t = true ∧ y = .ordinary (saleValue t)

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ law x y := by
  cases x with
  | continuingOwnership => exact eq_comm
  | disposition t =>
    by_cases h : supported t
    · have p : proceedsOK t.price := by simp only [supported,Bool.and_eq_true] at h; grind
      simp [run,law,h,sale_exact t p,eq_comm]
    · simp [run,law,h,eq_comm]

def charity : Transaction :=
  ⟨⟨.cost 420000 20000 0,⟨20000,20000⟩,⟨20000,20000⟩,.other,true,⟨0,0⟩⟩,
    ⟨625000,0,0,0,0,0,25000,0,0⟩,some ⟨1000000,0,400000,0⟩,.full⟩

theorem sale_and_donation :
    (compute charity).recognized = some ⟨360000000000,1000000⟩ ∧
    (compute {charity with giftPart := some ⟨1000000,0,0,0⟩}).recognized = some ⟨200000,1⟩ ∧
    recognition (.installment 1000000 250000 20000 true) 220000 0 1 = some ⟨70000000000,1000000⟩ ∧
    recognition (.installment 1000000 250000 20000 false) 220000 0 1 = some ⟨50000000000,1000000⟩ :=
  by decide +kernel

def sale := rule law run agrees (.disposition charity)

end TaxLaw.CheckFederalSale
