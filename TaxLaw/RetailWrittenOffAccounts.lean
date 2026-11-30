import TaxLaw.StateRetailTaxLayers
import TaxLaw.ChargedOffGoods

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive AccountSource where
  | purchasedFromReportingRetailer | contractedWithReportingRetailer | other
  deriving Repr, ToJson, FromJson, DecidableEq
inductive HoldingChain where
  | direct | affiliate1504 | assignee | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure LenderAccount where
  source : AccountSource
  chain : HoldingChain
  election : GoodsLaw.ChangeElection
  relinquishedAllRightsIrrevocably : Bool
  deductionClaimedOrAllowedPreviously : Bool
  prescribedClaimByElectee : Bool
  deriving Repr, ToJson, FromJson
def accountElection (p : LenderAccount) : SalesAct.Election :=
  let payee := (GoodsLaw.inEffect p.election).bind id
  ⟨p.source != .other && p.chain != .other,payee.isSome,p.relinquishedAllRightsIrrevocably,
    !p.deductionClaimedOrAllowedPreviously,payee == some .lender,p.prescribedClaimByElectee⟩

structure RetailChargeOff where
  claimed : Date
  chargeOff : Date
  foundWorthless : Bool
  mustFileIncomeReturn : Bool
  chargedForIncomeTax : Bool
  chargedUnderGAAP : Bool
  reportedAndPaid : Option Date
  heldBy : SalesAct.Payee
  lender : Option LenderAccount
  taxableWorthlessBase : Nat
  recoveredOnTaxableBase : Nat
  originalPPM : Nat
  deriving Repr, ToJson, FromJson
def accountDebt (p : RetailChargeOff) : SalesAct.Debt :=
  ⟨p.claimed,p.chargeOff,p.foundWorthless && (p.chargedForIncomeTax || (!p.mustFileIncomeReturn && p.chargedUnderGAAP)),
    p.reportedAndPaid,p.heldBy,p.lender.map accountElection,p.taxableWorthlessBase,p.recoveredOnTaxableBase,p.originalPPM⟩
def accountPeriod (next : Bool) (p : RetailChargeOff) : Bool :=
  p.claimed.valid && p.claimed.stamp ≥ 20240627 && next == decide (p.claimed.year ≥ 2028) &&
    p.chargeOff.valid && p.chargeOff.stamp ≤ p.claimed.stamp &&
    p.reportedAndPaid.all (fun d => d.valid && d.stamp ≤ p.claimed.stamp) &&
    (p.heldBy == .lender || p.lender.isNone) && p.recoveredOnTaxableBase ≤ p.taxableWorthlessBase &&
    p.originalPPM ≤ 1000000
def deductionOnDebt (later : Bool) (p : RetailChargeOff) :=
  if accountPeriod later p then some (SalesAct.deduction (accountDebt p)) else none

/-- CDTFA L-951 describes relief for affiliates on earlier charge-offs.
    Retain the textual claimant rule and surface this issue independently. -/
def historicAffiliateIssue (p : RetailChargeOff) :=
  accountPeriod false p && p.heldBy == .affiliate && p.claimed.year ≥ 2025 && p.chargeOff.year < 2025 &&
    (accountDebt p).worthlessIncomeReturnOrNonfilerGAAP && p.reportedAndPaid.isSome

def retailChargeOffRows (src : String) (purchase later : Bool) (p : RetailChargeOff) : Plan RegionalEffect :=
  let x := accountDebt p
  let a := deductionOnDebt later p
  let r := a.getD ⟨none,0,0,0,0,false,false⟩
  let b := a.isSome && r.who.isSome
  let lender := x.heldBy == .lender
  let direct := b && !lender
  let row := fun c => regionalRow (a.isSome && c)
  let restore := fun c => regionalAmount c x.laterCollectionOnSameBaseCents ++ regionalAmount c r.dueOnLaterCollectionCents
  let recovered := b && x.laterCollectionOnSameBaseCents > 0
  let first := row direct (if purchase then "Retailer relieved of use tax collection liability."
      else "Retailer relieved of sales tax liability.") ++
    regionalAmount direct r.unpaidTaxReliefCents ++ row (direct && x.retailerTaxReportedPaid.isSome)
      "Previously paid. May deduct charge-off under department rules." ++
    regionalAmount direct r.claimBaseAlreadyPaidCents ++ regionalAmount direct r.reliefOnPaidCents ++
    row (direct && recovered) "Include recovery and pay tax on first return filed after collection." ++
    restore (direct && recovered) ++ seek a.isNone "Check edition, dates, ownership, original tax and recoveries."
  if later then ⟨src,[first,startsOn true ⟨2028,1,1⟩]⟩
  else
    let account := p.lender.getD ⟨.other,.other,⟨none,none,false⟩,false,false,false⟩
    let elect := accountElection account
    let condition := fun c => row (lender && c)
    let assigned := b && lender
    let deadline := Procedure.months p.chargeOff 36
    let affiliate := historicAffiliateIssue p
    let bankRecovers := assigned && recovered && r.who == some .lender
    let shopRecovers := assigned && recovered && r.who == some .retailer
    ⟨src,[first,row (p.heldBy == .affiliate && p.claimed.year < 2025) "§1504 retailer affiliate included.",
      row (p.heldBy == .affiliate && p.claimed.year ≥ 2025) "Affiliate deduction cut off by text." ++
        seek affiliate "CDTFA L-951 permits earlier charge-offs. Verify deduction, refund remedy and three-year limit." ++
        dueOn affiliate deadline ++ regionalAmount affiliate (California.ppm p.taxableWorthlessBase p.originalPPM),
      row assigned "Tax previously reported and paid eligible for elected deduction or refund, subject to limitations." ++
        regionalAmount assigned r.claimBaseAlreadyPaidCents ++ regionalAmount assigned r.reliefOnPaidCents ++
        dueOn assigned deadline ++ seek (assigned && p.claimed.stamp > deadline.stamp) "Check time bar before allowing refund.",
      condition elect.noDeductionClaimedOrAllowed "No previous deduction in whole or part.",
      condition (x.worthlessIncomeReturnOrNonfilerGAAP && p.chargeOff.year < 2025) "Eligible lender charge-off.",
      condition elect.irrevocablyTransferred "Account rights fully and irrevocably transferred.",
      condition (p.reportedAndPaid.any (fun d => d.year ≥ 2000)) "Remitted from 2000 onward.",
      condition elect.validClaim "Electee claims as prescribed.",
      row (assigned && recovered) "Partial or full collection by either party taxable to electee.",
      row shopRecovers "Retailer includes and pays in first return after collection." ++ restore shopRecovers,
      row bankRecovers "Lender pays under §6451." ++ restore bankRecovers,
      condition elect.recognizedDirectHolderAffiliateOrAssignee "Lender.",
      condition (account.source == .purchasedFromReportingRetailer) "Direct purchase.",
      condition (account.source == .contractedWithReportingRetailer) "Direct contract.",
      condition (elect.recognizedDirectHolderAffiliateOrAssignee && account.chain != .direct) "Affiliate or assignee of direct holder.",
      condition elect.retainedElectionBothSigned "Designation, change or revocation requires form prepared, retained and signed by both." ++
        row (assigned && r.who == some .lender) "Lender entitled." ++ row (assigned && r.who == some .retailer) "Retailer entitled.",
      dueOn true ⟨2027,12,31⟩]⟩

def financedReceivable : RetailChargeOff :=
  ⟨⟨2025,2,4⟩,⟨2024,12,31⟩,true,true,true,false,some ⟨2024,1,1⟩,.lender,
    some ⟨.purchasedFromReportingRetailer,.assignee,⟨some .lender,some .retailer,false⟩,true,false,true⟩,
    1000000,100000,72500⟩
def retailerIn2028 : RetailChargeOff :=
  {financedReceivable with
   heldBy := .retailer, lender := none, claimed := ⟨2028,1,1⟩, chargeOff := ⟨2027,12,31⟩}
theorem charge_off_and_recovery :
    (deductionOnDebt false financedReceivable).bind (·.who) = some .lender ∧
    (deductionOnDebt false financedReceivable).map (·.dueOnLaterCollectionCents) = some 7250 ∧
    (deductionOnDebt false {financedReceivable with chargeOff := ⟨2025,1,1⟩}).bind (·.who) = none ∧
    historicAffiliateIssue {financedReceivable with heldBy := .affiliate,lender := none} = true ∧
    (deductionOnDebt true retailerIn2028).bind (·.who) = some .retailer ∧
    (deductionOnDebt true {financedReceivable with claimed := ⟨2028,1,1⟩}).bind (·.who) = none := by decide +kernel
end TaxLaw.StateProcedureLaw
