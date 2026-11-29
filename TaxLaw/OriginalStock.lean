import TaxLaw.SubdividedLots
namespace TaxLaw.Markets
open SourceReading Lean

-- §1244 case of a continuously owning original individual. Check
-- ordinary-loss eligibility separately from basis for total loss.
structure Issuance where
  domesticOriginalForCashOrNonSecurityProperty : Bool
  paidInThroughIssuance : Nat
  countedActiveReceipts : Nat
  totalCountedReceipts : Nat
  grossIncome : Nat
  deductionsWithout172243245 : Nat
  activeBusinessAndAllHoldingTests : Bool
  deriving Repr, ToJson, FromJson
def qualifyingIssuer (p : Issuance) :=
  p.domesticOriginalForCashOrNonSecurityProperty && p.activeBusinessAndAllHoldingTests &&
    p.paidInThroughIssuance ≤ 1000000 &&
    (2*p.countedActiveReceipts > p.totalCountedReceipts || p.deductionsWithout172243245 > p.grossIncome)
structure StockLoss where
  issue : Issuance
  initialBasis : Nat
  carriedOverExcessOfCostOverMarket : Nat
  laterCapital : Nat
  netSale : Nat
  earlierOrdinary1244 : Nat
  longTerm : Bool
  deriving Repr, ToJson, FromJson
def ordinaryLimit (joint : Bool) := if joint then 100000 else 50000
def totalStockLoss (p : StockLoss) := p.initialBasis+p.laterCapital-p.netSale
def eligibleLoss (p : StockLoss) :=
  if !qualifyingIssuer p.issue then 0 else
    if p.laterCapital == 0 then totalStockLoss p-p.carriedOverExcessOfCostOverMarket else
      let d := p.initialBasis+p.laterCapital
      (2*p.initialBasis*totalStockLoss p+d)/(2*d)
def ordinaryShare (joint : Bool) (p : StockLoss) :=
  min (ordinaryLimit joint-p.earlierOrdinary1244) (min (eligibleLoss p) (totalStockLoss p))
def restLoss (joint : Bool) (p : StockLoss) : Entry :=
  let o := ordinaryShare joint p
  {categorized p.longTerm ((o:Int)-totalStockLoss p) with ordinary := -(o:Int)}
def admissible (q : StockLoss) :=
  q.issue.countedActiveReceipts ≤ q.issue.totalCountedReceipts && totalStockLoss q > 0 &&
    (q.laterCapital == 0 || q.carriedOverExcessOfCostOverMarket == 0) &&
    q.carriedOverExcessOfCostOverMarket ≤ q.initialBasis
def initialStock : Article "US:1244" :=
  ⟨direct (fun i : Bool × StockLoss => admissible i.2) (fun i => restLoss i.1 i.2)⟩
theorem increased_basis_respected (joint : Bool) (p : StockLoss) :
    (restLoss joint p).net = -(totalStockLoss p:Int) ∧
    ordinaryShare joint p ≤ ordinaryLimit joint := by
  simp only [restLoss,Entry.net,categorized,ordinaryShare]; grind

-- §§1242,1243 distinguish the investor in an operating SBIC
-- from a loss of the SBIC on conversion of a §304 debenture.
def ordinaryLossEffect (amount : Nat) : Entry := {ordinary := -(amount:Int)}
def investorLoss : Article "US:1242" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.1 && x.2.1) (fun x => (ordinaryLossEffect x.2.2,true))⟩
def lenderLoss : Article "US:1243" :=
  ⟨direct (fun x : Bool × Bool × Bool × Nat => x.1 && x.2.1 && x.2.2.1) (fun x => ordinaryLossEffect x.2.2.2)⟩

structure Investor where
  beforeSale : Personal.Input
  stock : Four StockLoss
  verifiedOriginalOrOtherwiseCapitalNoOtherOrdinaryRules : Bool
  deriving Repr, ToJson, FromJson
structure EquityLoss where
  issuerQualifies : Bool
  results : Four Entry
  owner : Personal.Output
  deriving Repr, ToJson
def sellOriginal (q : Investor) : Except String EquityLoss := do
  let joint := q.beforeSale.base.household.filing == .mfj
  if !q.verifiedOriginalOrOtherwiseCapitalNoOtherOrdinaryRules || !q.stock.all admissible ||
      !q.stock.all (fun t => t.earlierOrdinary1244 ≤ ordinaryLimit joint) then
    throw "Establish §1244 issuance, active business, securities net gains, basis and annual losses. Exclude NOL, mixed capital increases or other overrides."
  let e := q.stock.map (restLoss joint)
  return ⟨qualifyingIssuer q.stock.federal.issue,e,← passive q.beforeSale e⟩

def smallIssuer : Issuance := ⟨true,1000000,6500,10000,10000,9999,true⟩
def contributionLoss (late : Bool) : Investor :=
  let x : StockLoss := if late then ⟨smallIssuer,10000,0,2000,9000,0,true⟩
                        else ⟨smallIssuer,1000,750,0,200,0,true⟩
  ⟨pay 130000,dual x x,true⟩
def ventureLoss (above : Bool) : Investor :=
  let f := {smallIssuer with paidInThroughIssuance := if above then 1000001 else 1000000}
  let loss : StockLoss := ⟨f,85000,0,0,1000,0,true⟩
  ⟨pay 130000,dual loss loss,true⟩

theorem two_basis_examples :
    restLoss false (contributionLoss false).stock.federal = {ordinary := -50,capital := ⟨0,-750⟩} ∧
    restLoss false (contributionLoss true).stock.federal = {ordinary := -2500,capital := ⟨0,-500⟩} :=
  by decide +kernel
end TaxLaw.Markets
