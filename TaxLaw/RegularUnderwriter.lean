import TaxLaw.NonlifePremiumMethod
import TaxLaw.NonlifeDividends
import TaxLaw.GuarantyInsurance
import TaxLaw.NonlifeInvestmentBook

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
deriving instance DecidableEq for Insurers.Investment

structure NonlifeStatement where
  book : Insurers.PropertyBook
  investment : InvestmentSchedule
  proration : NonlifeProration
  method : EarnedBasis := .ordinary
  firstRegularYearAndDelayedTransitionCents : Option (Nat × Nat) := none
  interestDividendsRentReceived : Nat
  investmentAccruedOpen : Nat := 0
  investmentAccruedClose : Nat := 0
  propertyDisposalGain : Nat := 0
  otherIncomeExcludingSingleDeposits : Nat := 0
  lifeContractUnpaidOpen : Nat := 0
  lifeContractUnpaidClose : Nat := 0
  additionalTaxDeductionCents : Nat := 0
  agencyBadDebts : Nat := 0
  charitable : Nat := 0
  otherPartVIorPension : Nat := 0
  deductiblePolicyholderDividends : Nat := 0
  taxableExcludingCapitalGainsAndLosses : Nat := 0
  savingsPromptlyPayableAndTimelyCredited : Option (Nat × Nat) := none
  guaranty : Option GuarantyLedger := none
  consolidated : Bool := false
  regularCompanySeparateItemsAndSpecialBasesChecked : Bool
  deriving Repr, ToJson, FromJson
def investmentAccrual832 (x : NonlifeStatement) :=
  (x.interestDividendsRentReceived:Int)+x.investmentAccruedClose-x.investmentAccruedOpen
def savingsChange (x : NonlifeStatement) :=
  ((x.savingsPromptlyPayableAndTimelyCredited.map (fun p => (p.2:Int)-p.1)).getD 0)
def underwritingEarned (x : NonlifeStatement) :=
  earnedNonlife x.book x.method+(x.firstRegularYearAndDelayedTransitionCents.getD (0,0)).2
def summary832 (x : NonlifeStatement) : Option (Int × Int × Int × Int) := do
  let t := x.book
  let i := t.investment
  let z := x.proration
  let income := investmentAccrual832 x
  let g := x.guaranty.bind closeGuaranty
  guard (x.regularCompanySeparateItemsAndSpecialBasesChecked && investmentReady x.investment &&
    i == x.investment.costs && prorationComplete z && z.taxableYearExemptInterest == i.exempt103 &&
    z.ordinary243And245+z.hundredPctDividend ≤ i.specialDRDAdjusted &&
    income+x.propertyDisposalGain+x.otherIncomeExcludingSingleDeposits == i.grossIncluding103AndOtherBusiness &&
    income ≥ i.exempt103 && x.guaranty.isSome == g.isSome &&
    x.firstRegularYearAndDelayedTransitionCents.all (fun s =>
      s.1 ≤ 2025 && 2025 < s.1+7 && earningPct x.method > 0 && earningPct x.method < 100) &&
    ((singleDeposits x.method).isNone || x.deductiblePolicyholderDividends == 0) &&
    (mutualRefund x.method).getD 0 ≤ x.deductiblePolicyholderDividends &&
    (pvTitle x.method).all (fun p => p.1 ≤ 100*t.unearnedOpen && p.2 ≤ 100*t.unearnedClose))
  let u ← (Insurers.pcIncome t false).toOption
  let losses := u.lossCents + 25*t.amountsForLossProrationAfterExceptions -
    reducedLoss832 z + 100*((x.lifeContractUnpaidClose:Int)-x.lifeContractUnpaidOpen)
  let earned := underwritingEarned x
  let underwriting := earned-losses-u.expenseCents
  let incomeAdded := extraFireInclusion x.method earned.toNat + ((g.map (·.included)).getD 0) +
    100*(-savingsChange x).toNat
  let additional := x.additionalTaxDeductionCents + ((g.map (·.allowed)).getD 0) +
    100*(x.agencyBadDebts+x.charitable+x.otherPartVIorPension+x.deductiblePolicyholderDividends+(savingsChange x).toNat)
  let gross := underwriting+100*i.grossIncluding103AndOtherBusiness+incomeAdded
  let tIncome := underwriting+Insurers.netInvestment i false+incomeAdded-additional
  return (losses,underwriting,gross,tIncome)

def ordinaryNonlifeRows (x : NonlifeStatement) : List Finding :=
  let t := x.book
  let m := x.method
  let s := x.investment
  let g := x.guaranty.bind closeGuaranty
  let r := summary832 x
  let ok := r.isSome
  let (loss,underwriting,gross,taxable) := r.getD (0,0,0,0)
  let ends := (Insurers.lossTables t.closingAccidents).toOption.getD []
  let f := ok && (mutualRefund m).isSome
  let earned := underwritingEarned x
  let late := x.firstRegularYearAndDelayedTransitionCents
  let sav := ok && x.savingsPromptlyPayableAndTimelyCredited.isSome
  let capLoss := s.allLossesOnCapitalAssets - (s.capitalGainsSubchapterP+
    min x.taxableExcludingCapitalGainsAndLosses s.extraQualifyingLoss)
  let money := fun (n : Int) => insuranceAmount ok ((n:Rat)/100)
  let dollars := amountIf ok
  let tell := instructionIf ok
  [money taxable ++
     reviewIf (!ok) "Reconcile regular taxable classification, statement, special bases, delayed transitions and deductions without duplication.",
   tell "Regular §831(a) computation.",money gross,money (underwriting+100*investmentAccrual832 x),
   dollars x.propertyDisposalGain,dollars x.otherIncomeExcludingSingleDeposits ++
     amountIf (ok && (singleDeposits m).isSome) ((singleDeposits m).getD 0),
   instructionIf f "Qualifying mutual fire or flood policies are principal business.",
   instructionIf f "Premium deposit independent of term.",amountIf f ((mutualRefund m).getD 0),
   centsIf f (extraFireInclusion m earned.toNat),centsIf (ok && g.isSome) ((g.map (·.included)).getD 0),
   balanceIf ok (investmentAccrual832 x),money underwriting,money earned,dollars (Insurers.written t),
   ratioIf (ok && (pvTitle m).isNone) (earningPct m) 100,
   centsIf (ok && late.isSome) (late.getD (0,0)).2,
   dollars t.unearnedClose ++ tell "Include §807 life reserves or refundable deposits where applicable.",
   money (loss+reducedLoss832 x.proration),balanceIf ok t.paidLossesNetRecoveries,
   money ((100*((x.lifeContractUnpaidClose:Int)-x.lifeContractUnpaidOpen)) +
     (ends.map Insurers.Reserves.discountedLossCents).sum-t.openingDiscountedLossesCents),
   money (100*((t.reinsuranceRecoverableOpen:Int)-t.reinsuranceRecoverableClose)+t.openingDiscountedSalvageCents-
     (ends.map Insurers.Reserves.discountedSalvageCents).sum),
   centsIf ok (ends.map Insurers.Reserves.discountedSalvageCents).sum] ++
  lossProrationRows ok x.proration ++ [money (Insurers.accruedCost t)] ++ additionalPremiumRows ok t m late ++
  [tell "Apply §832(c) without duplicating underwriting amounts.",money (Insurers.accruedCost t),
   dollars s.interestExcludingWhollyExemptCarry,centsIf ok x.additionalTaxDeductionCents,money loss,
   dollars capLoss ++ dollars (emergencyReceiptsLimit s),dollars x.taxableExcludingCapitalGainsAndLosses,
   dollars s.extraQualifyingLoss,dollars x.agencyBadDebts,dollars t.investment.exempt103,
   dollars (eligibleRentExpense s s.buildingDepreciation+s.otherDepreciation+s.depletion611),
   dollars x.charitable,dollars x.otherPartVIorPension,dollars x.deductiblePolicyholderDividends,
   dollars t.investment.specialDRDAdjusted,centsIf (ok && g.isSome) ((g.map (·.allowed)).getD 0),
   tell "No item deducted twice."] ++ account832Rows x.guaranty ++
  [instructionIf sav "Mutual reciprocal or interinsurer.",amountIf sav (savingsChange x).toNat,
   amountIf sav (-savingsChange x).toNat,instructionIf sav
     "Individual credits before March 16 must be promptly payable on termination. Subscriber treats credit as dividend.",
   instructionIf (ok && x.consolidated) "Apply dividend rules to member distributions as on separate returns."]

def pcStatement : NonlifeStatement :=
  {book := (Insurers.propertyExample 2850001).propertyBook,investment := pooledInterest,
   proration := {taxableYearExemptInterest := 8000,ordinary243And245 := 0},
   interestDividendsRentReceived := 95000,investmentAccruedClose := 5000,
   additionalTaxDeductionCents := 2350000,regularCompanySeparateItemsAndSpecialBasesChecked := true}
def guarantorStatement (carry : Bool) : NonlifeStatement :=
  {pcStatement with guaranty := some (mortgageCompany carry)}
def taxablePC (x : NonlifeStatement) := (summary832 x).map fun r => r.2.2.2.toNat
set_option maxRecDepth 60000 in
theorem nonlife_statement_matches_annual :
    taxablePC pcStatement = (Insurers.casualty (Insurers.propertyExample 2850001)).toOption.map (·.taxableUSCents) ∧
    (taxablePC pcStatement).isSome ∧
    taxablePC (guarantorStatement false) = (taxablePC (guarantorStatement true)).map (· + 17000000) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
