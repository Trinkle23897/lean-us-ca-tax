import TaxLaw.DispositionOrder
namespace TaxLaw.GoodsLaw
open Lean
theorem givesOption {α : Type} (r v : Option α) (p : α → Prop)
    (h : ∀ a, r = some a ↔ p a) : some r = some v ↔ ∀ a, v = some a ↔ p a := by
  rw [Option.some.injEq]
  constructor
  · intro hv; subst v; exact h
  · intro all
    cases er : r with
    | some b => exact ((all b).2 ((h b).1 er)).symm
    | none => cases ev : v with
      | none => rfl
      | some b => have bad := (h b).2 ((all b).1 ev); simp [er] at bad

structure Auction where
  soldGoodsToSuccessfulBidder : Bool
  understandingAtSaleOfNoDelivery : Bool
  understandingAtSaleOfRepayment : Bool
  successfulBid : Nat
  deriving Repr,ToJson,FromJson
def atAuction (x : Auction) :=
  if x.soldGoodsToSuccessfulBidder && (x.understandingAtSaleOfNoDelivery || x.understandingAtSaleOfRepayment)
  then some x.successfulBid else none
theorem levy_on_bid (x : Auction) (v : Option Nat) :
  some (atAuction x) = some v ↔
  (∀ n, v = some n ↔ x.soldGoodsToSuccessfulBidder ∧
    (x.understandingAtSaleOfNoDelivery ∨ x.understandingAtSaleOfRepayment) ∧ n = x.successfulBid) := by
  apply givesOption; intro n; simp [atAuction,and_assoc];grind
inductive Service where
  | army | navy | airForce | marines | other
  deriving Repr,ToJson,FromJson,DecidableEq
structure Vending where
  installation : Service
  taxableMerchandise : Bool
  ownsOrPossesses : Bool
  controlsAndHasAccess : Bool
  paidAtLeastInPartOnReceipts : Bool
  leasedToExchange : Option Service
  exchangeTakesTitleAndSellsToAuthorizedBuyers : Bool
  receipts : Nat
  deriving Repr,ToJson,FromJson
def listedPlace : List Service := [.army,.navy,.airForce]
def armed (x : Vending) :=
    let operator := x.ownsOrPossesses && x.controlsAndHasAccess && x.paidAtLeastInPartOnReceipts
    let relief := x.exchangeTakesTitleAndSellsToAuthorizedBuyers &&
       x.leasedToExchange.any (.marines :: listedPlace).contains
    if operator && listedPlace.contains x.installation && x.taxableMerchandise && !relief
    then some x.receipts else none
def ExchangeReceipts (x : Vending) (n : Nat) :=
    x.ownsOrPossesses ∧ x.controlsAndHasAccess ∧ x.paidAtLeastInPartOnReceipts ∧
    x.installation ∈ listedPlace ∧ x.taxableMerchandise ∧
    (x.exchangeTakesTitleAndSellsToAuthorizedBuyers → ∀ s, x.leasedToExchange = some s →
                                s ≠ .marines ∧ s ∉ listedPlace) ∧ n = x.receipts
theorem named_exchange (x : Vending) (v : Option Nat) :
    some (armed x) = some v ↔ (∀ n, v = some n ↔ ExchangeReceipts x n) := by
   have e (n : Nat) : armed x = some n ↔ ExchangeReceipts x n := by
     cases a : x.leasedToExchange <;> simp [armed,ExchangeReceipts,a,and_assoc] <;> grind
   exact givesOption _ _ _ e
end TaxLaw.GoodsLaw
