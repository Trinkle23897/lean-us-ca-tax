import TaxLaw.Installment

namespace TaxLaw.Accounts
open SourceReading Lean

/-- One positive fixed-price nondealer land sale, no exclusions, secured
    debt receipts before December close, later resale or pledge AFTER
    the cash received in the year. New note has market value equal to
    face, not tradable. No other sale series, deduction or adjustment. -/
structure Land where
  price : Nat
  mortgageAssumed : Nat
  federalCostWithSelling : Nat
  stateCostWithSelling : Nat
  principalThisYear : Nat
  optOutBoth : Bool
  proceedsOfPledge : Nat
  relatedResale : Option Later
  actualInterestIncome : Nat
  wages : Nat
  soleRegularLTCGAndTimingChecked : Bool
  deriving Repr, ToJson, FromJson

structure AnnualNote where
  contractPrice : Nat
  mortgagePayment : Nat
  extraDeemed : Nat
  effectivePayments : Nat
  currentGain : Nat
  unrecognized : Nat
  principalAlreadyReported : Nat
  additionalTax : Nat
  deriving Repr, ToJson, DecidableEq

def noteYear (ca : Bool) (x : Land) :=
  let basis := if ca then x.stateCostWithSelling else x.federalCostWithSelling
  let sale := Deal.mk x.price x.mortgageAssumed basis 0 0 0
  let outstanding := x.price - x.mortgageAssumed - x.principalThisYear
  let large := Large.mk sale.price false false false true outstanding 0
  let total := contract sale
  let first := assumedPayment sale
  let cash := x.principalThisYear + first
  let more := match x.relatedResale with
    | none => securityPayment large 1 2 2 (total-cash) x.proceedsOfPledge
    | some s => secondary s total cash
  let deemed := if x.optOutBoth then total else cash+more
  let gain := if x.optOutBoth then profit sale else paidGain sale deemed
  let unpaid := profit sale-gain
  AnnualNote.mk total first (if x.optOutBoth then 0 else more) deemed gain unpaid
    (deemed-cash) (surcharge {large with unrecognizedNow := unpaid} (if ca then 1230 else 2000) 700)

structure PaymentReturn where
  us : AnnualNote
  state : AnnualNote
  owner : Personal.Output
  totalIncludingInterestCharge : Int
  deriving Repr, ToJson

def report (x : Land) : Except String PaymentReturn := do
  if !x.soleRegularLTCGAndTimingChecked || x.price ≤ max x.federalCostWithSelling x.stateCostWithSelling ||
     x.price ≤ x.mortgageAssumed+x.principalThisYear || x.wages < 60000 ||
     (x.relatedResale.isSome && (x.proceedsOfPledge > 0 || x.mortgageAssumed > 0)) then
    throw "Confirm one taxable 2025 fixed-price land sale with eligible non-tradable note, adequate interest and no other transactions"
  let u := noteYear false x
  let c := noteYear true x
  let r := Payout.ordinaryOwner x.wages true u.currentGain ((c.currentGain:Int)-u.currentGain)
  let h := {r.base.household with taxableInterest := x.actualInterestIncome}
  let owner ← Personal.calculate {r with base := {r.base with household := h}}
  return ⟨u,c,owner,owner.netTax+u.additionalTax+c.additionalTax⟩

def land (advance : Nat) (pledge := 0) (alternative := false) : Land :=
  ⟨7000000,0,2800000,3500000,advance,alternative,pledge,none,0,120000,true⟩

def smallResale (accept : Bool) : Land :=
  {land 80000 with
    price := 400000, federalCostWithSelling := 100000,
    stateCostWithSelling := 125000,
    relatedResale := some ⟨true,true,false,false,false,false,accept,280000⟩}

theorem land_tax :
    (noteYear false (land 1000000)).additionalTax = 8400 ∧
    (noteYear true (land 1000000)).additionalTax = 4305 ∧
    (noteYear false (land 2000000 500000)).additionalTax = 0 ∧
    (noteYear false (land 2000000 500000)).extraDeemed = 500000 := by decide +kernel

/-- Payments up to the credit are excluded from later principal. -/
def nextPrincipal (credit collected : Nat) :=
  (collected-credit,credit-collected)

theorem not_taxed_again (credit cash : Nat) :
    let q := nextPrincipal credit cash
    q.1+credit = cash+q.2 ∧ min q.1 q.2 = 0 := by simp only [nextPrincipal]; omega

end TaxLaw.Accounts
