import TaxLaw.ReviewedAssetsFamily
import TaxLaw.CheckFederalSale

namespace TaxLaw.CheckFederalUniformBasis
open StatutoryCheck CheckFederalSale

/-- Only amounts *additional* to the shares identified by §§1014, 1015
    and 1041 on the original record. All figures are adjusted cents. -/
inductive Estate where
  | noAdditionalShare
  | sourceUnresolved
  | fromDecedent (deathYear : Nat) (verifiedExecutorElection : Bool) (additional1022 : Basis)
  deriving Repr, Lean.ToJson, Lean.FromJson

structure Supplemental where
  transaction : Transaction
  estateBasis : Estate
  stockOrSecurityTradedOnEstablishedMarket : Option Bool
  deriving Repr, Lean.ToJson, Lean.FromJson

def extra : Estate → Basis
  | .fromDecedent _ _ q => q
  | _ => ⟨0,0⟩

def verified : Estate → Bool
  | .fromDecedent yr election _ => yr == 2010 && election
  | .sourceUnresolved => false
  | .noAdditionalShare => true

def inBounds (t : Title) (q : Basis) : Bool :=
  let limit := purchase t.initial
  let known := t.adjustedPortionFromWhole1014or1015or1041
  originOK t.initial &&
    t.decreases1016.gain + known.gain + q.gain ≤ limit.gain + t.increases1016.gain &&
    t.decreases1016.loss + known.loss + q.loss ≤ limit.loss + t.increases1016.loss

def electionQuestion := "Verify the 2010 death, valid executor election and section 1022 source, or establish the applicable basis without that election"

def question (x : Supplemental) : Option String :=
  if !verified x.estateBasis then some electionQuestion
  else if !inBounds x.transaction.title (extra x.estateBasis) then
    some "Reconcile both adjusted bases and the distinct shares from sections 1014/1015/1041 and 1022"
  else
    match x.transaction.recognition, x.stockOrSecurityTradedOnEstablishedMarket with
    | .installment .., none => some "Determine whether this stock or security trades on an established securities market"
    | .installment _ _ _ false, some true =>
      some "Check the earlier sale year and the deemed payments already recognized under section 453(k)(2)"
    | .installment contract paid _ true, some true =>
      if contract = 0 ∨ contract < paid then some "Check the contract price and principal received"
      else none
    | _, _ => none

def applicableBasis (t : Title) (q : Basis) : Basis :=
  let b := adjusted t
  if t.interest == .other || t.allInterestsTransferredInTransaction then b
  else ⟨b.gain-q.gain, b.loss-q.loss⟩

/-- Single uniform-basis allocation under §§1.1001-1(f), 1.1014-5
    and §1001(e), including the express statutory §1041 source. -/
def allocationBasis (t : Title) (q : Basis) : Basis :=
  let b := purchase t.initial
  let known := t.adjustedPortionFromWhole1014or1015or1041
  let disregard := !t.allInterestsTransferredInTransaction &&
    [Interest.life, .trustIncome, .years].contains t.interest
  let remove : Basis := if disregard then ⟨known.gain+q.gain, known.loss+q.loss⟩ else ⟨0,0⟩
  ⟨b.gain + t.increases1016.gain - (remove.gain + t.decreases1016.gain),
   b.loss + t.increases1016.loss - (remove.loss + t.decreases1016.loss)⟩

theorem both_uniform_sources (t : Title) (q : Basis) :
    applicableBasis t q = allocationBasis t q := by
  cases k : t.interest <;> cases w : t.allInterestsTransferredInTransaction <;>
    simp [applicableBasis, adjusted, allocationBasis, k, w] <;> omega

def saleTiming (x : Supplemental) : Recognition :=
  match x.transaction.recognition, x.stockOrSecurityTradedOnEstablishedMarket with
  | .installment _ _ _ true, some true => .full
  | r, _ => r

theorem listed_obligation (x : Supplemental) (c p v : Nat)
    (h : x.transaction.recognition = .installment c p v true)
    (market : x.stockOrSecurityTradedOnEstablishedMarket = some true) :
    saleTiming x = .full := by simp [saleTiming, h, market]

/-- The §1016 adjustments and §1001(e) exclusions have already been
    made here. Keep the original transaction intact in Supplemental. -/
def withNetBasis (x : Supplemental) (b : Basis) : Facts :=
  let t := x.transaction
  .disposition { t with
    title := ⟨.statutory b, ⟨0,0⟩, ⟨0,0⟩, t.title.interest,
      t.title.allInterestsTransferredInTransaction, ⟨0,0⟩⟩
    recognition := saleTiming x }

def evaluate (x : Supplemental) : Outcome Result :=
  match question x with
  | some m => .needs m
  | none =>
    let b := applicableBasis x.transaction.title (extra x.estateBasis)
    CheckFederalSale.run (withNetBasis x b)

def prescribes (x : Supplemental) (y : Outcome Result) : Prop :=
  match question x with
  | some m => y = .needs m
  | none =>
    let b := allocationBasis x.transaction.title (extra x.estateBasis)
    CheckFederalSale.law (withNetBasis x b) y

theorem agrees (x : Supplemental) (y : Outcome Result) :
    evaluate x = y ↔ prescribes x y := by
  cases h : question x with
  | some m => simp only [evaluate, prescribes, h]; exact eq_comm
  | none => simp only [evaluate, prescribes, h, both_uniform_sources, CheckFederalSale.agrees]

def isolated : Supplemental :=
  ⟨⟨⟨.statutory ⟨700000,700000⟩, ⟨0,0⟩, ⟨0,0⟩, .life, false, ⟨0,0⟩⟩,
     ⟨1000000,0,0,0,0,0,0,0,0⟩, none, .full⟩, .fromDecedent 2010 true ⟨450000,450000⟩, some false⟩

def estateSale : Rule := rule prescribes evaluate agrees isolated

/-- Apply the independently reconstructed worksheet after combining the two
    uniform-basis sources. The two calculations share the validity checks. -/
def predict (x : Supplemental) : Outcome Result :=
  match question x with
  | some m => .needs m
  | none =>
    let b := allocationBasis x.transaction.title (extra x.estateBasis)
    ReviewedAssetsFamily.Sale.predict (withNetBasis x b)

theorem supplemental_agrees (x : Supplemental) : estateSale.run x = predict x := by
  change evaluate x = predict x
  cases h : question x with
  | some m => simp only [evaluate, predict, h]
  | none =>
    simp only [evaluate, predict, h, both_uniform_sources]
    exact ReviewedAssetsFamily.Sale.proved
      (withNetBasis x (allocationBasis x.transaction.title (extra x.estateBasis)))

def amount : Outcome Result → Option Fraction
  | .ordinary r => r.recognized
  | _ => none

theorem election_requires_2010 (x : Supplemental) (year : Nat) (verifiedElection : Bool) (q : Basis)
    (h : year ≠ 2010 ∨ verifiedElection = false) :
    estateSale.run {x with estateBasis := .fromDecedent year verifiedElection q} =
      .needs electionQuestion := by
  change evaluate _ = (Outcome.needs electionQuestion : Outcome Result)
  cases h <;> simp_all [evaluate, question, verified]

theorem transferred_whole (t : Title) (q : Basis)
    (h : t.allInterestsTransferredInTransaction = true) :
    applicableBasis t q = adjusted t := by simp [applicableBasis, h]

theorem direct_term_or_entire_property :
    let t := isolated.transaction
    let whole := {t.title with allInterestsTransferredInTransaction := true}
    let statutory := {t.title with adjustedPortionFromWhole1014or1015or1041 := ⟨450000,450000⟩}
    let originalShare := {isolated with transaction := {t with title := statutory}, estateBasis := .noAdditionalShare}
    amount (sale.run (.disposition t)) = some ⟨300000,1⟩ ∧
    amount (estateSale.run isolated) = some ⟨750000,1⟩ ∧
    amount (estateSale.run {isolated with transaction := {t with title := whole}}) = some ⟨300000,1⟩ ∧
    amount (estateSale.run originalShare) = some ⟨750000,1⟩ := by decide +kernel

def traded : Supplemental :=
  ⟨⟨⟨.cost 800000 0 0, ⟨0,0⟩, ⟨0,0⟩, .other, true, ⟨0,0⟩⟩,
     ⟨0,1000000,0,0,0,0,0,0,0⟩, none, .installment 1000000 0 0 true⟩,
   .noAdditionalShare, some true⟩

theorem traded_stock_and_deferred_payment :
    amount (estateSale.run traded) = some ⟨200000,1⟩ ∧
    amount (estateSale.run {traded with stockOrSecurityTradedOnEstablishedMarket := some false}) =
      some ⟨0,1000000⟩ := by decide +kernel

end TaxLaw.CheckFederalUniformBasis
