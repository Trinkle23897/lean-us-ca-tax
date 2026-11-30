import TaxLaw.DeferredExportAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def owner995Current (x : OwnershipOfDISC) : List Finding :=
  let r := exportAccounts x
  let ok := r.isSome
  let now := ok && x.current
  let n := amountIf now
  let report := fun f => optionalAmount (r.map f)
  let t := x.income
  let s := determineDISCIncome t x.currentPositive x.corporation
  let residual := balanceAfterItems s
  let exit := x.priorFailure
  [report (fun v => dividendsFromDISC v + (v.beforeActual.normal-v.afterActual.normal)) ++
     reviewIf (!ok) "Check post-1984 balances, owned shares, deficit and accelerated exit amounts.",
   report (fun v => v.primary+v.foreignInvestment),n s.loansInterest,n (t.gains.map ordinaryNonexportGain).sum,
   n (t.gains.map otherInheritedGain).sum,shareIf now s.militaryIncome 2,n s.allocatedAboveTenMillion,
   n residual,shareIf (now && x.corporation) residual 17,
   shareIf now (16*t.boycott.owned*residual) (17*t.boycott.total),n t.governmentPaymentsBarred,
   report ChangesOfDISC.foreignInvestment,
   instructionIf now "Last day of DISC year. Producer-loan test can use accumulated E&P.",
   report ChangesOfDISC.disqualification,
   countIf exit.isSome ((exit.map (fun e => Overseas.installmentsOnExit e.consecutiveYears)).getD 0) ++
     report ChangesOfDISC.scheduledAfterDistributions,
   n s.militaryIncome,n t.militaryPropertyGross,n t.militaryCost,
   instructionIf (now && t.militaryPropertyGross > 0) "Apply the designated military-property rules.",
   n (exportAnnualRoom t),n (t.exportReceipts-exportAnnualRoom t),
   report ChangesOfDISC.saleDividend,amountIf ok x.recognizedDispositionGain,report ChangesOfDISC.additionalSaleRecognition,
   amountIf ok x.attributableAccumulatedWhileHeld]
def owner995Interest (x : OwnershipOfDISC) : List Finding :=
  let r := exportAccounts x
  let ok := r.isSome
  let n := amountIf ok
  let report := fun f => optionalAmount (r.map f)
  let paid := fun (w : ChangesOfDISC) => w.beforeActual.second-w.afterActual.second
  let annual := fun (w : ChangesOfDISC) => if x.current then x.currentPositive-w.primary else 0
  let yes := fun p => instructionIf (ok && p)
  let delta := n (x.taxIfDeferredIncluded-x.taxWithoutCarrybacks)
  let rate := ratioIf ok 41641381 1000000000
  let deferred := report ChangesOfDISC.deferred
  let u := ok && x.subject511
  let unrelated := fun f => amountIf u ((r.map f).getD 0)
  [yes (combinedReorganization995 x) "Qualifying coordinated transfer.",
   yes x.ownsAllSubsidiaryAndDISC "Common company owns both in full.",
   yes x.activeFiveYearsAndAfter "Active subsidiary for five years and continuing.",
   yes x.qualifiedReceiptsCurrentAndPrior "Qualified receipts for both prior and transfer year.",
   yes (combinedReorganization995 x) "Apply authorized §368, §355 or §351 treatment to preserve business ownership.",
   centsIf ok ((r.map (·.ownerInterestCents)).getD 0),delta,rate,n x.taxWithoutCarrybacks,
   delta,n x.taxIfDeferredIncluded,n x.taxWithoutCarrybacks,
   yes true "Ignore carrybacks in the tax comparison.",
   yes true "Adjust relevant accounts under the regulations.",deferred,
   yes true "Check shareholder carryover and carryback adjustments.",
   yes true "Account for losses and credit limitations.",yes true "Exclude §§31, 32 and 34 credits from both tax computations.",
   deferred,deferred,n (x.opening.second-x.before1985),report (fun a => paid a-annual a),
   countIf ok 2024,report (fun a => paid a-annual a),report paid,report annual,
   rate,reviewIf (!x.soleShareClass365DayUntilSaleWithEstablishedSourcesAndTax) "Use the rate for actual shareholder year length.",
   yes true "Pay §6601 interest by the income tax due date.",yes (!x.current) "Interest also applies to former DISC.",
   yes x.subject511 "Taxable under §511.",unrelated deemedDividendsOnDISC,unrelated accumulatedCashTaxed,
   unrelated ChangesOfDISC.saleDividend,unrelated dividendsFromDISC]
def shareholder995Rows (x : OwnershipOfDISC) :=
  owner995Current x ++ investment995Rows x.income.investments (x.current && (exportAccounts x).isSome) ++ owner995Interest x
def distributions996Rows (x : OwnershipOfDISC) : List Finding :=
  let r := exportAccounts x
  let ok := r.isSome
  let n := amountIf ok
  let doPart := fun f => optionalAmount (r.map f)
  let normal := fun (f : Overseas.Pools → Nat) => doPart (fun s => f s.afterSpecial-f s.afterActual)
  let special := fun (f : Overseas.Pools → Nat) => doPart (fun s => f s.beforeActual-f s.afterSpecial)
  let loss := fun (f : Overseas.Pools → Nat) => doPart (fun s => f x.opening-f s.afterDeficit)
  [n (x.ordinaryPayout+ordinaryReceiptCure x) ++ reviewIf (!ok) "Check all E&P classes, prior gains, deficit and basis.",
   normal (·.first),normal (·.second),normal (·.normal),
   n (x.cureForAssets+x.cureForReceipts-ordinaryReceiptCure x),
   special (·.second) ++ doPart ChangesOfDISC.foreignInvestment,special (·.normal),special (·.first),
   n (ordinaryReceiptCure x),doPart ChangesOfDISC.cashExcluded,
   n x.deficit,loss (·.normal),loss (·.second),loss (·.first) ++ n (installmentsReserved x),
   doPart (·.beforeActual.total) ++ doPart (·.afterSpecial.total) ++ doPart (·.afterActual.total),
   n x.priorDividendOnThisStockUncredited,n x.priorDividendOnThisStockUncredited,
   doPart ChangesOfDISC.taxedOnPreviousTransfers ++ doPart ChangesOfDISC.cashAsPriorGain,
   doPart (fun s => x.priorDividendOnThisStockUncredited-s.taxedOnPreviousTransfers-s.cashAsPriorGain),
   doPart ChangesOfDISC.redemptionAdjustment ++ doPart (fun s => s.redemptionAdjustment-x.redemptionEPCharged),
   doPart ChangesOfDISC.basisAfterDeemed,doPart ChangesOfDISC.basisRemaining ++ doPart ChangesOfDISC.gainBeyondBasis,
   doPart (·.afterActual.total),doPart (·.afterActual.second),doPart (·.afterActual.first),doPart (·.afterActual.normal),
   amountIf (ok && x.foreignHolder) ((r.map dividendsFromDISC).getD 0)]
structure DISCPropertyPayment where
  company : OwnershipOfDISC
  fairValue : Nat
  assumedOrAttachedDebtOnce : Nat
  allActualPaymentOneProperty : Bool
  deriving Repr, ToJson, FromJson
def receivedFromDISC (q : DISCPropertyPayment) : Option Nat := do
  let c := q.company
  let a ← exportAccounts c
  let value := q.fairValue-q.assumedOrAttachedDebtOnce
  guard (c.corporation && q.allActualPaymentOneProperty && value == discPayments c &&
    a.beforeActual.normal == a.afterActual.normal && q.assumedOrAttachedDebtOnce ≤ q.fairValue)
  return value
def basis997Rows (q : DISCPropertyPayment) : List Finding :=
  let r := receivedFromDISC q
  [instructionIf r.isSome "Corporate recipient of property from accumulated or previously taxed DISC income." ++
     reviewIf r.isNone "Check recipient, distribution amount and E&P allocation.",optionalAmount r,optionalAmount r]
def equipmentFromDISC : DISCPropertyPayment :=
  let x := {corporateExportStock with cureForReceipts := 0,ordinaryPayout := 22000}
  ⟨x,26000,4000,true⟩
theorem net_property_value_and_gain :
    receivedFromDISC equipmentFromDISC = some 22000 ∧
    receivedFromDISC {equipmentFromDISC with fairValue := 26001} = none ∧
    specialSale995 12000 1000 4000 true = 4000 ∧ specialSale995 12000 1000 4000 false = 1000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
