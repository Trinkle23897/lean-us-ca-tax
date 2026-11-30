import TaxLaw.ReplacementOwnership
namespace TaxLaw.IncomeDeductionsLaw
open StockExclusionLaw Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Statutory gain test. Gross qualifying purchase cost and amounts
    used in earlier elections are counted individually. Deferred
    gain is charged to new bases only once, in acquisition order. -/
def rolloverRows (x : Assets.GeneralRoll) : List EstimateLine :=
  let n := deferred false x
  let ok := n.isSome
  let qualified := claims false x
  let pool := x.purchases.filter (fun p =>
      Roll.window x.date p.date && p.qsbsFirstSixAndRedemptions == some true)
  let total := (pool.map Roll.Replacement.cost).sum
  let usedCost := (pool.map Roll.Replacement.previouslyUsedCost).sum
  let eligibleCost := Roll.costTotal x.date x.purchases
  let bills := inOrder x
  let active := qualified && ok
  [baseLine ok (x.gain-n.getD 0) ++ baseLine active (n.getD 0) ++
     missingEstimate (!ok) "Check the sale and purchase costs, issuance and statutory windows.",
   baseLine active total,baseLine active usedCost ++ baseLine active eligibleCost,
   taxUnless (x.noncorporate && x.soldQSBS && x.validElection) x.ordinaryIncome "Capital gain eligible for deferral.",
   taxLine true "Test original and replacement stock separately.",
   taxLine x.soldQSBS "Original qualifies under §1202(c).",
   numbers active pool.length ++ taxLine active "Verify §1012 cost before §1045 reduction.",
   missingEstimate (active && bills.isNone) "Resolve acquisition order and prior basis reductions." ++
      ((bills.getD []).flatMap fun p => baseLine active p.deferred ++ baseLine active p.federalBasis),
   taxLine (x.noncorporate && x.validElection && x.holdingOverSixActualMonths) "More than six actual months.",
   taxLine active "Disregard §1223 for this test.",
   numbers active pool.length ++ taxLine active "First six months only for replacement operating status. Verify other windows separately.",
   taxLine x.similar1202RulesSatisfied "Apply analogous §1202(f)–(k) rules."]

structure ReplacementPool where
  original : QSBS.Stock
  buys : List Bought
  elect : Bool
  wages : Nat
  verifiedDirectSameBasisAndCompleteFirstPeriods : Bool
  deriving Repr, ToJson, FromJson

def purchaseLots (p : ReplacementPool) : List Roll.Replacement :=
  p.buys.map (fun b => ⟨b.day,b.cost,0,StockExclusionLaw.qualified true (issuedStock b)⟩)

def poolSale (p : ReplacementPool) : Roll.Sale :=
  ⟨p.original,p.original.issueBasisForLimit+p.original.gain,p.elect,
   p.verifiedDirectSameBasisAndCompleteFirstPeriods,purchaseLots p⟩

structure ReplacementComparison where
  lots : Roll.Result
  federalNIIT : Int
  federalTax : Int
  stateTax : Int
  total : Int
  deriving Repr, ToJson, DecidableEq

def buyAndFile (p : ReplacementPool) : Option ReplacementComparison := do
  let sale := poolSale p
  guard (p.verifiedDirectSameBasisAndCompleteFirstPeriods && p.original.acquisition == .money &&
    p.buys.all (fun b => b.day.valid && b.cost>0 && b.day.year ≤ 2026))
  let lots ← (Roll.calculate sale).toOption
  let out ← (Personal.calculate {worker p.wages with rollover? := some sale}).toOption
  guard (StockExclusionLaw.checked p.wages lots.federalGain lots.californiaGain out)
  return ⟨lots,out.federal.line.niit,out.federal.line.netTax,out.california.netTax,out.netTax⟩

def newStockTwice (augustDay : Nat) : ReplacementPool :=
  let s := renewed 5
  let first := {s.next with cost := 60000, groupMaximumBefore := 59940000}
  let last := {s.next with day := ⟨2025,8,augustDay⟩, cost := 120000, groupMaximumBefore := 59880000}
  ⟨s.original,[first,last],true,170000,true⟩

def rolloverSignal (day : Nat) :=
  (buyAndFile (newStockTwice day)).map fun r => (r.lots.postponed,
     r.lots.bases.map Roll.LotBasis.federalBasis,r.federalNIIT,r.federalTax,r.stateTax)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 14000000 in
theorem sixtieth_purchase_day :
    rolloverSignal 3 = some (140000,[0,40000],0,29867,24585) ∧
    rolloverSignal 4 = some (20000,[40000,120000],3420,51287,24681) := by decide +kernel

inductive StockReviewTask where
  | shares1202 (facts : BusinessReview)
  | state18152 (facts : BusinessReview)
  | repurchase1045 (facts : Assets.GeneralRoll)
  | state18038 (facts : Assets.GeneralRoll)
  deriving Repr, ToJson, FromJson

def stockExclusionPlan : StockReviewTask → Plan Effect
  | .shares1202 x => ⟨"US:1202",capRows x ++ stockRows x ++ ownerRows x⟩
  | .state18152 x =>
    let us := examinedShare x
    ⟨"18152",[taxLine true "California disallows the §1202 exclusion." ++
      baseLine us.isSome ((us.map ExclusionLedger.excluded).getD 0) ++
      missingEstimate us.isNone "Verify any federal exclusion before computing the addback."]⟩
  | .repurchase1045 x => ⟨"US:1045",rolloverRows x⟩
  | .state18038 x =>
    let us := deferred false x
    ⟨"18038.4",[taxLine true "California disallows the §1045 rollover." ++
      baseLine us.isSome (us.getD 0) ++
      missingEstimate us.isNone "Verify the federal deferral and both bases."]⟩

def stockChainRule := readPlan stockExclusionPlan
theorem stockChain_cases (k : String) (q : StockReviewTask) (v : Judgments Effect) :
    resolve (stockChainRule k) q = some v ↔ permits (stockChainRule k) q v :=
  prescribed_effect _ _ _

def transfersTaxRule (k : String) (x : ExchangeWages) : Option (Resolution HolderComparison) := do
  guard (k == "US:1202" || k == "18152")
  let y ← transferAndFile x
  return .onlyWhen true y y

theorem transfersTax_cases (k : String) (q : ExchangeWages) (v : HolderComparison) :
    resolve (transfersTaxRule k) q = some v ↔ permits (transfersTaxRule k) q v :=
  prescribed_effect _ _ _

def newStockTaxRule (k : String) (x : ReplacementPool) : Option (Resolution ReplacementComparison) := do
  guard (k == "US:1045" || k == "18038.4")
  let y ← buyAndFile x
  return .onlyWhen true y y

theorem newStockTax_cases (k : String) (q : ReplacementPool) (v : ReplacementComparison) :
    resolve (newStockTaxRule k) q = some v ↔ permits (newStockTaxRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.IncomeDeductionsLaw
