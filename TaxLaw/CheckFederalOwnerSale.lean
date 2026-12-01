import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalPersonalRates
import TaxLaw.CheckFederalRollover
import TaxLaw.CheckFederalCapital
import TaxLaw.CheckFederalInvestment

namespace TaxLaw.CheckFederalOwnerSale
open Lean StatutoryCheck

open CheckFederalCapitalCharacter (Ledger)
open CheckFederalStartupGains (Lot Rates realized)
open CheckFederalStockExclusion (Annual)
open CheckFederalReplacements (Purchase)
open TaxCode.Individual (Filing)

-- Direct, long-term investment in one C corporation, sold at a
-- nonnegative capital gain. The preparer supplies all other income
-- and income-sensitive deductions at their post-transaction values.
structure Facts where
  individual : CheckFederalStandard.Return
  stock : Lot
  priorUseHalfCents : Nat
  gainAllocationHalfCents : Option Rates
  election1045 : CheckFederalRollover.Election
  replacementDeadline : Option California.Date
  replacements : List Purchase
  otherGainsDollars : Ledger
  otherNetInvestmentItemsCents : CheckFederalInvestment.Items
  deriving Repr, ToJson, FromJson

def replacing (x : Facts) : CheckFederalRollover.Facts :=
  ⟨.individual x.individual.persons,x.stock,x.election1045,0,none,x.replacementDeadline,x.replacements⟩

def excluding (x : Facts) (amount : Nat) : CheckFederalStockExclusion.Facts :=
  .sale ⟨.individual x.individual.persons,[{x.stock with deferredElsewhereCents := amount}],
    x.priorUseHalfCents,x.gainAllocationHalfCents⟩

-- These transfers preserve both a direct shareholder and the
-- investor's issuer. Use the recipient's documented basis history.
def sameIssuer : CheckFederalShareHistory.Transfer → Bool
  | .gift | .inherited | .solelyConvertedWithinIssuer | .dividend305OrRecap1244d2 => true
  | _ => false

def valid (x : Facts) :=
  let p := x.individual.persons
  let s := x.stock.stock
  CheckFederalStandard.documented x.individual && !x.individual.shortDueToAccountingChange443a1 &&
    p.residence == .resident && x.individual.income.section911AdjustmentCents == 0 &&
    x.otherGainsDollars.dividends.all CheckFederalCapitalCharacter.documented &&
    CheckFederalStartupGains.lotOK p.household.firstDay p.household.lastDay x.stock &&
    x.stock.deferredElsewhereCents == 0 && x.stock.proceedsCents ≥ CheckFederalShareHistory.trueBasis x.stock.basis &&
    s.passThrough.isNone && s.transfersInOrder.all sameIssuer && s.positions.isEmpty &&
    s.issued.corporation.cCorporation && s.issued.corporation.domestic &&
    s.issued.origin != .secondary && s.issued.origin != .exchangedStock &&
    CheckFederalShareHistory.overYears s x.stock.sold 1

structure StockAmounts where
  deferredCents : Nat
  excluded200thsOfCent : Nat
  recognizedLongDollars : Nat
  rate28Dollars : Nat
  preference20000thsOfCent : Nat
  deriving Repr, DecidableEq, ToJson

def stockAmounts (x : Facts) (d : Nat) (result : Option Annual) : StockAmounts :=
  let exempt := result.map Annual.excluded200ths |>.getD 0
  let high := result.map Annual.taxable28Rate200ths |>.getD 0
  let preference := result.map Annual.amtPreference20000ths |>.getD 0
  let kept := 200*(realized x.stock-d)-exempt
  ⟨d,exempt,(kept+10000)/20000,(high+10000)/20000,preference⟩

-- A stock sale can use losses that previously exceeded §1211.
-- Add only the change in the Schedule D amount entering AGI.
def addToAGI (f : Filing) (before : Int) (gain : Nat) :=
  let limit := (CheckFederalCapital.Recipient.individual f).cap / 100
  max (-(limit:Int)) (before+gain)-max (-(limit:Int)) before

def unlocked (f : Filing) (before : Int) (gain : Nat) :=
  let unavailable := (-before).toNat - (if f == .mfs then 1500 else 3000)
  (gain - unavailable : Nat)

theorem previously_capped_losses (f : Filing) (before : Int) (gain : Nat) :
    addToAGI f before gain = (unlocked f before gain : Int) := by
  cases f <;> simp [addToAGI,unlocked,CheckFederalCapital.Recipient.cap] <;> omega

def combined (x : Facts) (s : StockAmounts) :=
  {x.otherGainsDollars with
    longBefore1059 := x.otherGainsDollars.longBefore1059+s.recognizedLongDollars,
    percentageLimited1202 := x.otherGainsDollars.percentageLimited1202+s.rate28Dollars}

def reported (x : Facts) (added : Int) :=
  let r := x.individual
  {r with income := {r.income with grossCents := r.income.grossCents + 100*added}}

def investment (x : Facts) (r : CheckFederalStandard.Return) (added : Int) : CheckFederalInvestment.Person :=
  let n := x.otherNetInvestmentItemsCents
  let led := {n.ordinary with entries := ⟨.disposition (100*added) .investment,false⟩ :: n.ordinary.entries}
  ⟨.resident r.persons.filing,CheckFederalSenior.agi r.income,0,0,0,{n with ordinary := led}⟩

structure Tax where
  rollover : Option CheckFederalRollover.Bill
  stock : StockAmounts
  changeToIncomeDollars : Int
  section1 : CheckFederalRateBands.Tax
  section1411 : CheckFederalInvestment.Tax
  regularPlusNIITDollars : Nat
  deriving Repr, DecidableEq, ToJson

def compute (x : Facts) (old : Option CheckFederalRollover.Bill) (s : StockAmounts) : Tax :=
  let gains := x.otherGainsDollars
  let increase := addToAGI x.individual.persons.filing (gains.shortBefore1059+gains.longBefore1059) s.recognizedLongDollars
  let r := reported x increase
  let tax := CheckFederalOrdinary.fromReturn r (CheckFederalStandard.assess r).signedTaxableHundredths
  let pref := CheckFederalCapitalCharacter.character (combined x s)
  let base := CheckFederalRateBands.assess tax.owner tax.taxable pref
  let niit := CheckFederalInvestment.personal 12 (investment x r increase)
  ⟨old,s,increase,base,niit,base.taxFormDollars+(niit.tax12000thsOfCent+600000)/1200000⟩

def due (x : Facts) (old : Option CheckFederalRollover.Bill) (s : StockAmounts) (out : Tax) : Prop :=
  let gains := x.otherGainsDollars
  let d := unlocked x.individual.persons.filing (gains.shortBefore1059+gains.longBefore1059) s.recognizedLongDollars
  let r := reported x d
  let taxable := CheckFederalOrdinary.fromReturn r (CheckFederalStandard.assessmentDue r).signedTaxableHundredths
  let regular := CheckFederalRateBands.ruleH taxable.owner taxable.taxable
    (CheckFederalCapitalCharacter.sectionH (combined x s))
  ∃ n, CheckFederalInvestment.personalLaw 12 (investment x r d) n ∧
    out = ⟨old,s,d,regular,n,regular.taxFormDollars+(n.tax12000thsOfCent+600000)/1200000⟩

theorem regular_and_niit (x : Facts) (old : Option CheckFederalRollover.Bill) (s : StockAmounts) (t : Tax) :
    compute x old s = t ↔ due x old s t := by
  simp only [compute,due,previously_capped_losses,CheckFederalStandard.gross_and_adjusted,
    CheckFederalCapitalCharacter.rate_characters,CheckFederalRateBands.smaller_amount,
    ← CheckFederalInvestment.personal_exact,exists_eq_left']
  exact eq_comm


def evidence := "A full-year resident's long-term direct C-stock capital sale and matching investment ledger are needed"

def reconcile (x : Facts) (old : Option CheckFederalRollover.Bill)
    (a : Option Annual) : StockAmounts :=
  stockAmounts x ((old.map CheckFederalRollover.Bill.deferredCents).getD 0) a

def finish (x : Facts) (prev : Option CheckFederalRollover.Bill) :
    Outcome CheckFederalStockExclusion.Result → Outcome Tax
  | .outside => .ordinary (compute x prev (reconcile x prev none))
  | .ordinary (.exclusion a) => .ordinary (compute x prev (reconcile x prev (some a)))
  | .needs reason => .needs reason
  | _ => .needs evidence

def ownerLiability (x : Facts) (prev : Option CheckFederalRollover.Bill)
    (claim : Outcome CheckFederalStockExclusion.Result) (y : Outcome Tax) : Prop :=
  match claim with
  | .ordinary (.exclusion a) => ∃ t, due x prev (reconcile x prev (some a)) t ∧ y = .ordinary t
  | .outside => ∃ t, due x prev (reconcile x prev none) t ∧ y = .ordinary t
  | .needs reason => y = .needs reason
  | _ => y = .needs evidence

theorem assessed_claim (x : Facts) (p : Option CheckFederalRollover.Bill)
    (ans : Outcome CheckFederalStockExclusion.Result) (y : Outcome Tax) :
    finish x p ans = y ↔ ownerLiability x p ans y := by
  cases ans with
  | ordinary a => cases a <;> simp [finish,ownerLiability,← regular_and_niit,eq_comm]
  | outside | special | needs => simp [finish,ownerLiability,← regular_and_niit,eq_comm]

def transfer (x : Facts) : Outcome CheckFederalRollover.Bill → Outcome Tax
  | .outside => finish x none (CheckFederalStockExclusion.run (excluding x 0))
  | .ordinary bill | .special bill =>
    finish x (some bill) (CheckFederalStockExclusion.run (excluding x bill.deferredCents))
  | .needs reason => .needs reason

def gainLaw (x : Facts) (r : Outcome CheckFederalRollover.Bill) (y : Outcome Tax) : Prop :=
  match r with
  | .needs why => y = .needs why
  | .outside => ∃ a, CheckFederalStockExclusion.law (excluding x 0) a ∧ ownerLiability x none a y
  | .ordinary bill | .special bill =>
    ∃ a, CheckFederalStockExclusion.law (excluding x bill.deferredCents) a ∧ ownerLiability x (some bill) a y

theorem determine_deferral_first (x : Facts) (r : Outcome CheckFederalRollover.Bill) (y : Outcome Tax) :
    transfer x r = y ↔ gainLaw x r y := by
  cases r <;> simp [transfer,gainLaw,← CheckFederalStockExclusion.agrees,← assessed_claim,eq_comm]

def run (x : Facts) : Outcome Tax :=
  if valid x then transfer x (CheckFederalRollover.run (replacing x)) else .needs evidence

def law (x : Facts) (y : Outcome Tax) : Prop :=
  (valid x = false ∧ y = .needs evidence) ∨
    (valid x = true ∧ ∃ r, CheckFederalRollover.law (replacing x) r ∧ gainLaw x r y)

theorem investor_due (x : Facts) (y : Outcome Tax) : run x = y ↔ law x y := by
  simp only [run,law,← CheckFederalRollover.agrees,← determine_deferral_first,exists_eq_left']
  grind

def investor : Facts :=
  let r := CheckFederalStandard.disaster
  let income := {r.income with section911AdjustmentCents := 0}
  ⟨{r with income},CheckFederalStartupGains.founder,120000000,none,
    .none,none,[],{},⟨⟨[],0⟩,[],0⟩⟩

def reinvest : Facts :=
  let plan := CheckFederalRollover.investor
  {investor with election1045 := plan.election,replacements := plan.purchases}

def amounts (x : Facts) : Option (Int × Nat × Nat × Nat) :=
  match run x with
  | .ordinary r =>
    some (r.changeToIncomeDollars,r.section1.taxFormDollars,
      r.section1411.tax12000thsOfCent/1200000,r.regularPlusNIITDollars)
  | _ => none


theorem direct_gift_keeps_prior_period :
    let lot := investor.stock
    let transferred := {lot with stock := {lot.stock with transfersInOrder := [.gift]}}
    amounts {investor with stock := transferred} = some (3200000,642675,119662,762337) ∧
      valid {investor with stock := {lot with stock :=
        {lot.stock with transfersInOrder := [.taxableSecondary]}}} = false := by decide +kernel

-- MFJ. Ordinary taxable income of 158,700 leaves 441,350 in
-- the 15% band. Only 3,149,000 of the gain is above the NIIT
-- income threshold. The second return also recomputes §151.
theorem investor_sale_or_reinvestment :
    amounts investor = some (3200000,642675,119662,762337) ∧
    amounts reinvest = some (0,23396,0,23396) ∧
    addToAGI .mfj (-8000) 4200 = 0 ∧
    addToAGI .mfs (-8000) 7000 = 500 := by decide +kernel

end TaxLaw.CheckFederalOwnerSale
