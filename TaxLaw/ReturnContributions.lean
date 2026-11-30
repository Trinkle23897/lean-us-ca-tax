import TaxLaw.FederalRateYears
import TaxLaw.FundAllocation

namespace TaxLaw.IncomeDeductionsLaw
open Lean Checkoff CodeConstructionLaw

/-- Keep each signature until the individual §18771 credit test is finished.
    An election of an excess amount fails in full, including the first dollar. -/
structure Signer where
  choices : List Gift
  eligibleSenior : Bool
  reportedSenior : Nat
  deriving Repr, ToJson, FromJson

def uniqueChoices (s : Signer) :=
  (s.choices.map Gift.selected).eraseDups.length == s.choices.length &&
  s.choices.all (fun g => g.designated > 0)

def personalCeiling (s : Signer) : Nat := if s.eligibleSenior then 153 else 0

def invalidSenior (s : Signer) :=
  let asked := aggregateFor .seniors s.choices
  asked > personalCeiling s || asked > s.reportedSenior

structure GiftAccount where
  primary : Signer
  secondary : Option Signer
  paymentsOverLiability : Int
  individualOriginal : Bool
  passReceived : Bool
  deriving Repr, ToJson, FromJson

def allGifts (x : GiftAccount) := x.primary.choices ++ (x.secondary.map Signer.choices).getD []
def seniorDenied (x : GiftAccount) :=
  invalidSenior x.primary || x.secondary.any invalidSenior ||
  aggregateFor .seniors (allGifts x) > x.paymentsOverLiability.toNat

def competingSeniorClaims (x : GiftAccount) :=
  x.secondary.any fun other =>
    aggregateFor .seniors x.primary.choices > 0 && aggregateFor .seniors other.choices > 0 &&
    invalidSenior x.primary != invalidSenior other

def combinedGifts (x : GiftAccount) : List Gift :=
  let selected := (allGifts x).filter fun g => g.selected != .seniors || !seniorDenied x
  (selected.map Gift.selected).eraseDups.map fun f => ⟨f,aggregateFor f selected⟩

/-- The numerator of every share uses the same denominator. Discrete posting
    is left open when the statute yields a fraction of a dollar. -/
structure Allocation where
  accepted : List Gift
  totalPaid : Nat
  denominator : Nat
  numerators : List Nat
  integral : Bool
  seniorRejected : Bool
  parkEntitled : Bool
  candidateDeduction : Nat
  cashLeft : Int
  deriving Repr, ToJson, DecidableEq

def payGifts (x : GiftAccount) : Option Allocation :=
  let gs := combinedGifts x
  let intended := total gs
  let available := x.paymentsOverLiability.toNat
  -- Section 18871(c)(2) specifies two or more distinct accounts.
  let singlePartial := available > 0 && available < intended && gs.length == 1
  let paid := min available intended
  let den := max 1 intended
  let ns := proportional available gs
  let parks := aggregateFor .parks gs * paid
  let parkEntitled := parks ≥ passCost * den
  if x.individualOriginal && uniqueChoices x.primary && x.secondary.all uniqueChoices && !competingSeniorClaims x &&
      !singlePartial && (!x.passReceived || parkEntitled) then
    some ⟨gs,paid,den,ns,ns.all (fun n => n%den == 0),seniorDenied x,
      parkEntitled,applyPass x.passReceived paid,x.paymentsOverLiability-paid⟩
  else none

theorem distribution_conserves (x : GiftAccount) (s : Allocation) (h : payGifts x = some s) :
    s.numerators.sum = s.denominator * s.totalPaid ∧
    s.cashLeft + s.totalPaid = x.paymentsOverLiability ∧
    s.totalPaid ≤ x.paymentsOverLiability.toNat := by
  unfold payGifts at h
  dsimp only at h
  split at h <;> cases h
  simp only [pro_rata_exact]
  constructor
  · by_cases no : total (combinedGifts x) = 0
    · simp [no]
    · rw [Nat.max_eq_right (by omega : 1 ≤ total (combinedGifts x))]
  · omega

structure GiftYear where
  form : ReturnChoices
  spouseAmounts : List Gift
  spouseSeniorCredit : Nat
  electedNextEstimate98 : Nat
  eligibleFederalBoxes : Bool
  passReceived : Bool
  deriving Repr, ToJson, FromJson

structure FundBalances where
  federalTax : Int
  stateTax : Int
  electionFund : Nat
  federalRefundOrNegativeDue : Int
  stateNetBeforeDesignations : Int
  requested110 : Nat
  amountDue111 : Nat
  appliedToNextYear : Nat
  settlement : Allocation
  deriving Repr, ToJson, DecidableEq

def checkBothForms (q : GiftYear) : Option FundBalances := do
  let p := q.form
  let h := p.taxpayer.base.household
  let joint := h.filing == .mfj
  guard (joint || (q.spouseAmounts.isEmpty && q.spouseSeniorCredit == 0))
  let first := Signer.mk p.designated (h.head.age ≥ 65) p.reportedSeniorCredit
  let spouse := if joint then h.spouse.map (fun t => Signer.mk q.spouseAmounts (t.age ≥ 65) q.spouseSeniorCredit)
                else none
  guard (!joint || spouse.isSome)
  let b ← (donated {p with designated := [], usSelectedBy := if q.eligibleFederalBoxes then p.usSelectedBy else 0}).toOption
  let before := b.stateOriginalRefundOrNegativeIncludingRequest
  guard (q.electedNextEstimate98 ≤ before.toNat)
  let balance := before - q.electedNextEstimate98
  let x : GiftAccount := ⟨first,spouse,balance + p.furtherCAPaymentAtFiling,true,q.passReceived⟩
  let v ← payGifts x
  let request := total (allGifts x)
  return ⟨b.federalNetTax,b.stateNetTax,b.usDesignation,b.usRefundOrNegativeBalance,
          balance,request,((request:Int)-balance).toNat,q.electedNextEstimate98,v⟩

def onePark (n : Nat) (received : Bool) : GiftAccount :=
  ⟨⟨[⟨.parks,n⟩],false,0⟩,none,195,true,received⟩

theorem pass_price_and_receipt :
    (payGifts (onePark 194 false)).map (fun v => (v.parkEntitled,v.candidateDeduction)) = some (false,194) ∧
    (payGifts (onePark 195 true)).map (fun v => (v.parkEntitled,v.candidateDeduction)) = some (true,0) ∧
    payGifts (onePark 194 true) = none := by decide +kernel

def seniorElection (s t : Nat) : GiftAccount :=
  ⟨⟨[⟨.seniors,s⟩],true,153⟩,some ⟨[⟨.seniors,t⟩],true,153⟩,306,true,false⟩
theorem joint_signatures_required :
    (payGifts (seniorElection 153 153)).map Allocation.totalPaid = some 306 ∧
    payGifts (seniorElection 154 152) = none ∧
    (payGifts (seniorElection 154 154)).map Allocation.totalPaid = some 0 := by decide +kernel

def passAndWildlife (estimate : Nat) (received : Bool) : GiftYear :=
  ⟨checkboxes [⟨.parks,260⟩,⟨.wildlife,140⟩] 6400 1 0,[],0,estimate,true,received⟩

def accountLines (q : GiftYear) :=
  (checkBothForms q).map fun b =>
    let a := b.settlement
    ((b.federalRefundOrNegativeDue,b.amountDue111,a.totalPaid),
      (a.integral,a.numerators,a.denominator),(a.parkEntitled,a.candidateDeduction))

set_option maxRecDepth 95000 in
theorem split_and_park_boundary :
    accountLines (passAndWildlife 1044 true)  = some ((4545,100,300),(true,[78000,42000],400),(true,105)) ∧
    accountLines (passAndWildlife 1045 false) = some ((4545,101,299),(false,[77740,41860],400),(false,299)) ∧
    accountLines (passAndWildlife 1064 false) = some ((4545,120,280),(true,[72800,39200],400),(false,280)) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.IncomeDeductionsLaw
