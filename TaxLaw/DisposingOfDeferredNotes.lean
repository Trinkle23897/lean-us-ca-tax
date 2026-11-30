import TaxLaw.LargeSalesInBothLedgers
import TaxLaw.CivilAwardTaxLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts EntityIncomeLaw

structure AssignmentOfNote where
  note : Note
  liquidatingS : Option LiquidatingNote := none
  subchapterSTax : Bool := false
  otherNonrecognition : Bool := false
  transferFromNonlifeToLifeOrPartnership : Bool := false
  insurerElectsSeparateInstallmentIncome : Bool := false
  deriving Repr, ToJson, FromJson

def insurerOverride (p : AssignmentOfNote) :=
  p.transferFromNonlifeToLifeOrPartnership && !p.insurerElectsSeparateInstallmentIncome

def sDistributionExempt (p : AssignmentOfNote) :=
  !p.subchapterSTax && p.liquidatingS.any noteAsStockPayment

def transferResult453B (p : AssignmentOfNote) : Option Int := do
  let ordinary ← noteDisposed p.note
  if insurerOverride p then
    let recognized := if p.note.disposition == .sold then ordinary else
      (p.note.market : Int) - (p.note.face-p.note.gainIfPaid : Nat)
    if recognized > 0 then return recognized
  return if sDistributionExempt p || p.otherNonrecognition then 0 else ordinary

def noteDispositionRules (p : AssignmentOfNote) : List Finding :=
  let n := p.note
  let gain := transferResult453B p
  let valid := gain.isSome
  let sale := n.disposition == .sold
  let canceled := n.disposition == .cancel true || n.disposition == .cancel false
  let life := p.transferFromNonlifeToLifeOrPartnership
  let elect := life && p.insurerElectsSeparateInstallmentIncome
  let exemption := sDistributionExempt p && !insurerOverride p
  let rule := instructionIf true
  [balanceIf valid (gain.getD 0) ++ reviewIf (!valid) "Verify face and income basis.",
   amountIf sale n.realized ++ instructionIf sale "Sale, exchange or satisfaction other than at face.",
   amountIf (!sale) n.market,
   rule "Use underlying property's sale character.",
   amountIf valid (n.face-n.gainIfPaid),
   instructionIf (n.disposition == .deathNot691) "Death transmission exception subject to §691.",
   instructionIf (n.disposition == .liquidation337) "Except §337(a) distribution subject to insurer rule.",
   instructionIf (insurerOverride p) "Gain mandatory on transfer to life insurer or its partnership. Status change or insurer admission deemed transfer on preceding year-end.",
   instructionIf elect "Insurer election removes mandatory override.",
   instructionIf elect "Return income on installment method.",
   instructionIf elect "Treat as noninsurance business.",
   rule "Use business other than insurance.",
   rule "Extend insurance classification to qualifying activities.",
   rule "Traditional life-company investment activity. Exclude active business other than real estate.",
   rule "Administration of insurance, pension, accident or health plans.",
   instructionIf canceled "Cancellation or unenforceability.",
   instructionIf canceled "Non-sale disposition.",
   amountIf (n.disposition == .cancel true) (max n.face n.market),
   instructionIf (n.disposition == .spousalNotTrust) "§1041(a) transfer other than in trust.",
   amountIf (n.disposition == .spousalNotTrust) 0,
   rule "Spouse succeeds to tax treatment.",
   rule "Test S corporation liquidation exception.",
   instructionIf p.liquidatingS.isSome "Distribution on complete liquidation.",
   instructionIf (p.liquidatingS.any noteAsStockPayment) "Shareholder receipt deferred under §453(h).",
   instructionIf exemption "No corporate gain or loss except subchapter S tax. Apply §1366(b) character to shareholder."]

def relatedCancellation (related : Bool) : AssignmentOfNote :=
  { note := ⟨.cancel related,0,4300,19000,8000⟩ }

theorem related_cancellation_reverses_low_market_loss :
    transferResult453B (relatedCancellation true) = some 8000 ∧
    transferResult453B (relatedCancellation false) = some (-6700) := by decide +kernel

structure SaleWithoutInterest where
  terms : ContractPrice
  proper1272ShareCurrent : Nat
  afrSemiannualBP : Nat
  deriving Repr, ToJson, FromJson

def interestInPurchasePrice (p : SaleWithoutInterest) : List Finding :=
  let x := p.terms
  let (interest,limited) := missingInterest x
  let applies := interest > 0
  let rule := instructionIf true
  [amountIf true interest,
   rule "Sale or exchange contract.",
   instructionIf applies "Covered delayed payment.",
   amountIf (applies && p.proper1272ShareCurrent ≤ interest) p.proper1272ShareCurrent ++ reviewIf (p.proper1272ShareCurrent > interest) "Recompute §1272 constant-yield allocation.",
   amountIf true interest,
   amountIf applies x.salesPaymentsAfterSixMonths,
   amountIf applies x.presentValueCoveredPaymentsPlusInterest,
   ratioIf applies p.afrSemiannualBP 10000,
   rule "Apply to price payments due more than six months after sale.",
   instructionIf x.moreThanOneYear "Some payments later than one year.",
   instructionIf applies "Positive unstated interest.",
   rule "Count payments when due under instrument rather than receipt of buyer instrument.",
   rule "Use §1275(a)(1).",
   instructionIf x.otherPricing1273or4 "§1273(b) outside paragraph (4) or §1274 issue price controls.",
   instructionIf x.priceKnownAtMost3000 "Maximum possible sales price at sale at most $3,000.",
   instructionIf x.purchaser163b "§163(b) controls purchaser.",
   instructionIf x.patentContingent "§1235 productivity, use or disposition contingency excluded.",
   ratioIf (limited > 0) (min 600 p.afrSemiannualBP) 10000,
   instructionIf x.landWithinFamily "Individual land sale within §267(c)(4) family.",
   amountIf true limited,
   instructionIf x.nonresidentAlien "No family cap with nonresident alien party.",
   rule "Implement Treasury rules for contingencies and changes.",
   rule "Include contingency of payment or amount.",
   rule "Recompute for change in liability, payment amount or due date.",
   rule "Apply §1274(c)(4) assumptions.",
   rule "Apply §1274A for qualifying small principal.",
   rule "Apply §1275(b) borrower personal-use limitations."]

def farmToDaughter (foreign : Bool) : SaleWithoutInterest :=
  ⟨⟨true,false,false,false,false,100000,90120,true,foreign,490000,100000⟩,3300,710⟩

theorem family_rate_cap_limited_by_prior_sales :
    (missingInterest (farmToDaughter false).terms).2 = 10000 ∧
    (missingInterest (farmToDaughter true).terms).2 = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
