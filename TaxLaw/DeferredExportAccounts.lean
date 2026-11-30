import TaxLaw.CumulativeExportInvestment

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Overseas (Pools)
structure Disqualification where
  firstFailedYear : Nat
  consecutiveYears : Nat
  atFailure : Nat
  previouslyDistributedOnRun : Nat
  deriving Repr, ToJson, FromJson
def installmentsLeft (v : Disqualification) := v.atFailure-v.previouslyDistributedOnRun
def payableOnDisqualification (v : Disqualification) :=
  let n := Overseas.installmentsOnExit v.consecutiveYears
  let k := 2025-v.firstFailedYear
  -- Prepayments reduce the last installment first. Use cumulative
  -- rounding to preserve the total over the life of the schedule.
  if k == 0 || k > n then 0 else min (installmentsLeft v)
    (DRD.ratio k n v.atFailure - DRD.ratio (k-1) n v.atFailure)
def specialSale995 (realized recognized attributable : Nat) (corporateEnd : Bool) :=
  min attributable (if corporateEnd then realized else recognized)
structure OwnershipOfDISC where
  current : Bool
  corporation : Bool
  foreignHolder : Bool
  subject511 : Bool
  opening : Pools
  currentPositive : Nat
  deficit : Nat
  income : DISCComponents
  before1985 : Nat
  priorDividendOnThisStockUncredited : Nat
  cost : Nat
  priorFailure : Option Disqualification
  cureForAssets : Nat
  cureForReceipts : Nat
  ordinaryPayout : Nat
  actualDuring2032Interval : Bool
  realizedDispositionGain : Nat
  recognizedDispositionGain : Nat
  attributableAccumulatedWhileHeld : Nat
  endsEntityOtherThanRelocation : Bool
  redemption : Bool
  redemptionEPCharged : Nat
  ownsAllSubsidiaryAndDISC : Bool := false
  activeFiveYearsAndAfter : Bool := false
  qualifiedReceiptsCurrentAndPrior : Bool := false
  jointOwnershipPreservationWithRegulatoryAuthority : Bool := false
  taxWithoutCarrybacks : Nat
  taxIfDeferredIncluded : Nat
  soleShareClass365DayUntilSaleWithEstablishedSourcesAndTax : Bool
  deriving Repr, ToJson, FromJson
def combinedReorganization995 (x : OwnershipOfDISC) :=
  x.ownsAllSubsidiaryAndDISC && x.activeFiveYearsAndAfter &&
    x.qualifiedReceiptsCurrentAndPrior && x.jointOwnershipPreservationWithRegulatoryAuthority
def installmentsReserved (x : OwnershipOfDISC) := (x.priorFailure.map installmentsLeft).getD 0
def unprotectedEarnings (p : Pools) (reserved deficit : Nat) : Pools :=
  let remainder := deficit-p.normal
  let exposed := p.second-reserved
  ⟨p.first-(remainder-exposed),p.second-min remainder exposed,p.normal-deficit⟩
def discPayments (x : OwnershipOfDISC) := x.cureForAssets+x.cureForReceipts+x.ordinaryPayout
def ordinaryReceiptCure (x : OwnershipOfDISC) := if x.corporation then DRD.ratio 1 17 x.cureForReceipts else 0
structure ChangesOfDISC where
  primary : Nat
  disqualification : Nat
  taxedOnPreviousTransfers : Nat
  foreignInvestment : Nat
  afterDeficit : Pools
  beforeActual : Pools
  afterSpecial : Pools
  afterActual : Pools
  cashAsPriorGain : Nat
  cashExcluded : Nat
  basisAfterDeemed : Nat
  basisRemaining : Nat
  gainBeyondBasis : Nat
  saleDividend : Nat
  additionalSaleRecognition : Nat
  redemptionAdjustment : Nat
  scheduledAfterDistributions : Nat
  deferred : Nat
  ownerInterestCents : Nat
  deriving Repr, DecidableEq, ToJson
def exportAccountReady (x : OwnershipOfDISC) :=
  let n := installmentsReserved x
  x.soleShareClass365DayUntilSaleWithEstablishedSourcesAndTax && exportComponentsValid x.income &&
    (x.deficit == 0 || (x.currentPositive == 0 && discPayments x == 0)) &&
    n ≤ x.opening.second && x.deficit ≤ x.opening.total-n &&
    x.before1985 ≤ x.opening.second && x.recognizedDispositionGain ≤ x.realizedDispositionGain &&
    x.priorFailure.all (fun v =>
      let yrs := Overseas.installmentsOnExit v.consecutiveYears
      let historical := min yrs (2024-v.firstFailedYear)
      0 < yrs && v.firstFailedYear ≤ 2025 && v.previouslyDistributedOnRun ≤ v.atFailure &&
       DRD.ratio historical yrs v.atFailure ≤ v.previouslyDistributedOnRun)
def exportAccounts (x : OwnershipOfDISC) : Option ChangesOfDISC := do
  guard (exportAccountReady x)
  let main := if x.current then Overseas.deemedExport (determineDISCIncome x.income x.currentPositive x.corporation) else 0
  let inst := (x.priorFailure.map payableOnDisqualification).getD 0
  let old := unprotectedEarnings x.opening (installmentsReserved x) x.deficit
  let current := if x.current then x.currentPositive-main else 0
  let acc := old.second-inst+current
  let special := if x.current then min acc (foreignOnProducerLoans x.income.investments) else 0
  let deemed := main+inst+special
  let p : Pools := ⟨old.first+deemed,acc-special,old.normal + if x.current then 0 else x.currentPositive⟩
  guard (discPayments x ≤ p.total)
  let q := Overseas.afterPayment p (x.cureForAssets+x.cureForReceipts-ordinaryReceiptCure x) true
  let endPools := Overseas.afterPayment q (ordinaryReceiptCure x+x.ordinaryPayout) false
  let shareHistory := x.priorDividendOnThisStockUncredited
  let paidAgain := min inst shareHistory
  let actualDisc := p.second-endPools.second
  let specialCash := min actualDisc (shareHistory-paidAgain)
  let excluded := p.first-endPools.first+specialCash
  let basis := x.cost+deemed
  let decrease := if x.actualDuring2032Interval then 0 else excluded
  guard (x.attributableAccumulatedWhileHeld ≤ endPools.second)
  let sale := specialSale995 x.realizedDispositionGain x.recognizedDispositionGain
              x.attributableAccumulatedWhileHeld x.endsEntityOtherThanRelocation
  let adjustment := if x.redemption then sale+(shareHistory-paidAgain-specialCash) else 0
  guard (adjustment ≤ endPools.second && x.redemptionEPCharged ≤ endPools.total)
  let remainder := installmentsReserved x-inst-special-actualDisc
  let deferred := x.opening.second-x.before1985-(actualDisc-current)
  let interest := Overseas.deferralInterestCents x.taxIfDeferredIncluded x.taxWithoutCarrybacks
  guard (deferred != 0 || x.taxIfDeferredIncluded == x.taxWithoutCarrybacks)
  return ⟨main,inst,paidAgain,special,old,p,q,endPools,specialCash,excluded,basis,basis-decrease,
    decrease-basis,sale,sale-x.recognizedDispositionGain,adjustment,remainder,deferred,interest⟩
def deemedDividendsOnDISC (v : ChangesOfDISC) :=
  v.primary+v.foreignInvestment+v.disqualification-v.taxedOnPreviousTransfers
def accumulatedCashTaxed (v : ChangesOfDISC) := v.beforeActual.second-v.afterActual.second-v.cashAsPriorGain
def dividendsFromDISC (v : ChangesOfDISC) :=
  deemedDividendsOnDISC v + accumulatedCashTaxed v + v.saleDividend
def corporateExportStock : OwnershipOfDISC :=
  {current := true,corporation := true,foreignHolder := false,subject511 := false,
   opening := ⟨2000,12000,0⟩,currentPositive := 35000,deficit := 0,
   income := {exportReceipts := 415000,producerInterest := 1000,taxable := 35000,investments := fundedExporter},
   before1985 := 0,priorDividendOnThisStockUncredited := 0,cost := 3000,priorFailure := none,
   cureForAssets := 0,cureForReceipts := 17000,ordinaryPayout := 3600,actualDuring2032Interval := false,
   realizedDispositionGain := 0,recognizedDispositionGain := 0,attributableAccumulatedWhileHeld := 0,
   endsEntityOtherThanRelocation := false,redemption := false,redemptionEPCharged := 0,
   taxWithoutCarrybacks := 40000,taxIfDeferredIncluded := 42520,soleShareClass365DayUntilSaleWithEstablishedSourcesAndTax := true}
theorem deficit_and_early_payment :
    unprotectedEarnings ⟨7000,13000,3000⟩ 11000 8000 = ⟨4000,11000,0⟩ ∧
    payableOnDisqualification ⟨2021,2,8000,7200⟩ = 800 ∧
    payableOnDisqualification ⟨2025,2,8000,0⟩ = 0 := by decide +kernel
theorem corporate_cure_uses_both_orders :
    (exportAccounts corporateExportStock).map (fun r =>
      (r.primary,r.foreignInvestment,r.cashExcluded,r.basisRemaining,r.afterActual)) =
    some (3000,16000,4600,17400,⟨16400,12000,0⟩) ∧
    (exportAccounts {corporateExportStock with cureForAssets := 17000,cureForReceipts := 0}).map
      (·.cashExcluded) = some 3600 := by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
