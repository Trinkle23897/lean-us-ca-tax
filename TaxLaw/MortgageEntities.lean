import TaxLaw.EstateTrustTax

namespace TaxLaw.Funds
open Lean SourceReading

structure Conduit where
  electionEveryYear : Bool
  solelyRegularAndResidual : Bool
  residualClasses : Nat
  proRata : Bool
  substantiallyEligibleAssetsFromDeadlineContinuously : Bool
  calendarYear : Bool
  responsibleArrangementsAndInformation : Bool
  ceasedDuringThisOrPriorYear : Bool
  secretaryDeterminedInadvertentAndContinued : Bool
  timelyCorrected : Bool
  allAffectedAgree : Bool
  deriving Repr, ToJson, FromJson

def recognized (r : Conduit) :=
  r.electionEveryYear && r.solelyRegularAndResidual && r.residualClasses == 1 && r.proRata &&
    r.substantiallyEligibleAssetsFromDeadlineContinuously && r.calendarYear &&
    r.responsibleArrangementsAndInformation && (!r.ceasedDuringThisOrPriorYear ||
      (r.secretaryDeterminedInadvertentAndContinued && r.timelyCorrected && r.allAffectedAgree))
def conduitElection : Article "US:860D" := ⟨direct (fun _ => true) recognized⟩
def conduitRouting : Article "US:860A" :=
  ⟨direct recognized (fun _ => "tax holders, not an ordinary taxable corporation, partnership or trust; special taxes retained")⟩
def remicMinimum : Article "CA:24874" :=
  ⟨direct recognized (fun _ => "liable to §23153 minimum subject to its exceptions")⟩
def legacyMinimum : Article "CA:24875" :=
  ⟨direct (fun qualifiedLegacyFASIT : Bool => qualifiedLegacyFASIT)
    (fun _ => "§23153 minimum, deficiency procedures")⟩

structure Windup where
  completePlan : Bool
  lastSaleAfterPlan : Nat
  lastDistributedOrCreditedAfterPlan : Nat
  allNoncashSoldAndAllProceedsLessClaims : Bool
  deriving Repr, ToJson, FromJson
def inLiquidation (l : Windup) :=
  l.completePlan && l.lastSaleAfterPlan ≤ 90 && l.lastDistributedOrCreditedAfterPlan ≤ 90 &&
    l.allNoncashSoldAndAllProceedsLessClaims
inductive Receipt where
  | loanDisposal (qualifiedReplacementOrDefectBuyback defaultOrBankruptcy
                   preventRegularDefaultOrCleanUp pursuantToPlan : Bool)
  | cashFlowGain (preventRegularDefaultOrCleanUp pursuantToPlan : Bool)
  | service | other (permittedAsset : Bool)
  deriving Repr, ToJson, FromJson

def chargeable (qualifiedLiquidation : Bool) : Receipt → Bool
  | .loanDisposal replacement failed cleanup plan =>
    !(replacement || failed || cleanup || (plan && qualifiedLiquidation))
  | .cashFlowGain cleanup plan => !(cleanup || (plan && qualifiedLiquidation))
  | .service => true
  | .other permitted => !permitted

structure ReceiptAmount where
  nature : Receipt
  gross : Nat
  connectedCosts : Nat
  deriving Repr, ToJson, FromJson
def subjectTo100 (wind : Bool) (rs : List ReceiptAmount) :=
  (rs.map (fun m => if chargeable wind m.nature then m.gross-m.connectedCosts else 0)).sum

structure Funding where
  afterStartup : Bool
  cash : Bool
  qualifiedCleanUpOrLiquidation : Bool
  guarantee : Bool
  withinThreeMonths : Bool
  residualHolderQualifiedReserveOrOtherAllowed : Bool
  value : Nat
  deriving Repr, FromJson, ToJson
def postStartup (s : Funding) :=
  if s.afterStartup && !(s.cash && (s.qualifiedCleanUpOrLiquidation || s.guarantee ||
    s.withinThreeMonths || s.residualHolderQualifiedReserveOrOtherAllowed)) then s.value else 0

structure ConduitReturn where
  tests : Conduit
  windup : Windup
  proceeds : List ReceiptAmount
  contributions : List Funding
  netForeclosureIncome : Nat
  minimumApplies : Bool
  allSpecialAmountsAndStatusConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure Excise where
  treatedREMIC : Bool
  federalProhibited : Nat
  federalForeclosure : Nat
  federalPostStartup : Nat
  specifiedFederal : Option Nat
  caMinimum : Option Nat
  jointEntityOnly : Option Nat
  deriving Repr, ToJson, DecidableEq

def conduitTax (x : ConduitReturn) : Excise :=
  if !recognized x.tests then ⟨false,0,0,0,none,none,none⟩ else
  let a := subjectTo100 (inLiquidation x.windup) x.proceeds
  let b := regular false x.netForeclosureIncome
  let c := (x.contributions.map postStartup).sum
  let m := if x.minimumApplies then 800 else 0
  ⟨true,a,b,c,some (a+b+c),some m,if x.netForeclosureIncome+c > 0 then none else some (a+m)⟩
def taxLoanSales : Article "US:860F" :=
  ⟨direct (fun q : ConduitReturn => recognized q.tests) (fun q => (conduitTax q).federalProhibited)⟩
def newMoney : Article "US:860G" := ⟨direct Funding.afterStartup postStartup⟩
def loanRoll (r : ConduitReturn) : Except String Excise := do
  if !r.allSpecialAmountsAndStatusConfirmed then
    throw "Verify continuing §860D election, contracts, startup, windup, losses and item classification. Any §860G tax requires separate California analysis."
  return conduitTax r

def ninetyDays (last : Nat) (cash := true) : ConduitReturn :=
  let q : Conduit := ⟨true,true,1,true,true,true,true,false,false,false,false⟩
  ⟨q,⟨true,82,last,true⟩,[⟨.loanDisposal false false false true,55000,5000⟩,
      ⟨.service,7000,1500⟩,⟨.service,1000,2000⟩],
    [⟨true,cash,false,true,false,false,18000⟩],0,true,true⟩

theorem noncash_increase (d : Funding) (late : d.afterStartup) (asset : !d.cash) :
    postStartup d = d.value := by simp_all [postStartup]
theorem liquidation_exceptions :
    (conduitTax (ninetyDays 90)).jointEntityOnly = some 6300 ∧
    (conduitTax (ninetyDays 91)).jointEntityOnly = some 56300 ∧
    (conduitTax (ninetyDays 90 false)).jointEntityOnly = none := by decide +kernel
end TaxLaw.Funds
