import TaxLaw.SpecialSaleCharacter
import TaxLaw.FiveEarlierLosses

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Extraction (BusinessAsset Pool on4797)
open Markets (ordinaryLimit ordinaryShare StockLoss qualifyingIssuer admissible)

structure TradeDisposition where
  asset : BusinessAsset
  compulsoryOrInvoluntary : Bool
  casualtyOrTheft : Bool
  businessOrProfitCapitalHeldOverYear : Bool
  amountIncludedAfterRecapture : Int
  -- Individual subdivisions of the exclusion in an ordinaryTrade finding.
  inventory : Bool := false
  customers : Bool := false
  creation : Bool := false
  usPublication : Bool := false
  deriving Repr, ToJson, FromJson

def TradeDisposition.type1231 (x : TradeDisposition) :=
  on4797 x.asset || ((x.compulsoryOrInvoluntary || x.casualtyOrTheft) && x.businessOrProfitCapitalHeldOverYear)

structure Balance1231 where
  dispositions : List TradeDisposition
  index : Nat
  originalLossesOldestFirst : List Nat
  usedBefore : List Nat
  deriving Repr, ToJson, FromJson

namespace Balance1231
def amounts (x : Balance1231) (casualty : Bool) : List Int :=
  (x.dispositions.filter (fun s=>s.type1231 && s.casualtyOrTheft==casualty)).map (·.amountIncludedAfterRecapture)
def pool (x : Balance1231) : Pool :=
  let c := x.amounts true
  ⟨(c.map Int.toNat).sum,(c.map (fun g=>(-g).toNat)).sum,(x.amounts false).sum,
   x.originalLossesOldestFirst.zipWith (·-·) x.usedBefore⟩
def result (x : Balance1231) := do
  guard (x.originalLossesOldestFirst.length==5 && x.usedBefore.length==5 &&
    (x.originalLossesOldestFirst.zip x.usedBefore).all (fun v=>v.2≤v.1))
  AssetCharacterLaw.history x.pool

def lines (x : Balance1231) : List EstimateLine :=
  let selected := x.dispositions[x.index]?
  let s := selected.getD ⟨.ordinaryTrade false false true,false,false,false,0,false,false,false,false⟩
  let trade := selected.isSome && on4797 s.asset
  let conversion := s.casualtyOrTheft || s.compulsoryOrInvoluntary
  let q := selected.isSome && s.type1231
  let casualty := q && s.casualtyOrTheft
  let growth := s.amountIncludedAfterRecapture.toNat
  let loss := (-s.amountIncludedAfterRecapture).toNat
  let kind := match s.asset with
    | .ordinaryTrade .. => 0 | .qualified631 => 33 | .cropWithLand .. => 38
    | .livestock large poultry _ _ => if poultry then 37 else if large then 35 else 36
  let r := x.result
  let ok := r.isSome
  let y := (r.getD (AssetCharacterLaw.currentYear x.pool)).year
  let values := x.amounts false ++ if y.dropsCasualty then [] else x.amounts true
  let gs := (values.map Int.toNat).sum
  let ls := (values.map (fun v=>(-v).toNat)).sum
  let pos := ok && gs>ls
  let neg := ok && gs≤ls
  let t := metTest
  [t pos ++ missingEstimate (!ok) "Reconcile the five-year loss history.",baseLine pos gs,baseLine pos ls,baseLine pos y.longTerm,
   t neg,baseLine neg gs,baseLine neg ls,signedLine neg y.recognizedPool,t q,baseLine q growth,
   baseLine (q && !conversion) growth,baseLine (q && conversion) growth,t trade,t s.businessOrProfitCapitalHeldOverYear,
   baseLine q loss,t q,t ok,baseLine ok gs,baseLine ok ls,t (casualty && loss>0),t (casualty && trade),
   t (casualty && s.businessOrProfitCapitalHeldOverYear),baseLine casualty loss,t casualty,t (casualty && trade),
   t (casualty && s.businessOrProfitCapitalHeldOverYear),
   signedLine (ok && y.dropsCasualty) ((x.pool.casualtyGains:Int)-x.pool.casualtyLosses),
   t trade,t (trade && kind==0),t s.inventory,t s.customers,t s.creation,t s.usPublication,t (kind==33),
   t (trade && (kind==35 || kind==36)),t (trade && kind==35),t (trade && kind==36),t (kind==37),t (trade && kind==38),
   baseLine ok y.recharacterized,baseLine ok x.pool.priorRemainingOldestFirst.sum,baseLine ok x.originalLossesOldestFirst.sum,
   baseLine ok x.usedBefore.sum,baseLine ok y.recognizedPool.toNat,baseLine ok gs,baseLine ok ls,
   baseLine ok (-y.recognizedPool).toNat,baseLine ok ls,baseLine ok gs,taxLine ok "Apply the includibility and casualty netting rules."]
end Balance1231

structure SmallStock where
  shares : StockLoss
  individualOriginalOrPartner : Bool
  trustOrEstate : Bool
  sbicStock : Bool
  sbicExercisedQualifyingConversion : Bool
  otherwiseCapital : Bool
  joint : Bool
  priorClosedYears : Nat
  propertyBasisAtContribution : Nat := 0
  liabilities : Nat := 0
  transferredBasis : Bool := false
  predecessorQualified : Bool := false
  deriving Repr, ToJson, FromJson

namespace SmallStock
def sbic (company : Bool) (x : SmallStock) :=
  let form := if company then x.sbicExercisedQualifyingConversion else x.sbicStock
  let n := Markets.totalStockLoss x.shares
  let ok := form && x.otherwiseCapital && n>0
  [metTest ok,metTest form,metTest x.otherwiseCapital,
   baseLine ok n ++ taxLine (ok && !company) "Ordinary trade or business loss for §172."]

def ordinary (x : SmallStock) : Option Nat := do
  guard (x.otherwiseCapital && admissible x.shares && x.shares.earlierOrdinary1244≤ordinaryLimit x.joint)
  return if x.individualOriginalOrPartner && !x.trustOrEstate then ordinaryShare x.joint x.shares else 0

def lines (x : SmallStock) : List EstimateLine :=
  let s := x.shares
  let i := s.issue
  let y := x.ordinary
  let limit := ordinaryLimit x.joint
  let short := x.priorClosedYears<5
  let carry := x.transferredBasis && s.carriedOverExcessOfCostOverMarket>0
  let qualifies := qualifyingIssuer i
  let t := metTest
  [knownDollars y ++ missingEstimate y.isNone "Check capital loss, annual claims and basis adjustments.",
   baseLine y.isSome (limit-s.earlierOrdinary1244),baseLine (!x.joint) limit,baseLine x.joint limit,
   t qualifies,t (i.paidInThroughIssuance≤1000000),t i.domesticOriginalForCashOrNonSecurityProperty,
   t (i.countedActiveReceipts*2>i.totalCountedReceipts),t short,numbers (short && x.priorClosedYears>0) x.priorClosedYears,
   taxLine (x.priorClosedYears==0) "Use period of existence ending on the loss date.",
   taxLine qualifies "Count securities dispositions only to the extent of gains.",
   t (i.deductionsWithout172243245>i.grossIncome),baseLine true i.paidInThroughIssuance,
   signedLine x.transferredBasis ((x.propertyBasisAtContribution:Int)-x.liabilities),t carry,t x.transferredBasis,
   t x.transferredBasis,t (s.carriedOverExcessOfCostOverMarket>0),baseLine carry s.carriedOverExcessOfCostOverMarket,
   baseLine (s.laterCapital>0) s.laterCapital,t x.predecessorQualified,
   taxLine (y.any (·>0)) "Ordinary portion is attributable to a trade or business under §172.",
   t x.trustOrEstate,taxLine qualifies "Apply recordkeeping regulations."]
end SmallStock

def businessHistory (months : Nat) : Balance1231 :=
  ⟨[{asset:= .livestock true false true months, compulsoryOrInvoluntary:=false, casualtyOrTheft:=false,
     businessOrProfitCapitalHeldOverYear:=false,amountIncludedAfterRecapture:=13000},
    {asset:= .ordinaryTrade true true false, compulsoryOrInvoluntary:=true, casualtyOrTheft:=true,
     businessOrProfitCapitalHeldOverYear:=false,amountIncludedAfterRecapture:= -4000}],
   0,[5000,0,4000,0,0],[1000,0,0,0,0]⟩
def losingShares (joint : Bool) : SmallStock :=
  {shares:=(Markets.ventureLoss false).stock.federal,individualOriginalOrPartner:=true,
   trustOrEstate:=false,sbicStock:=false,sbicExercisedQualifyingConversion:=false,
   otherwiseCapital:=true,joint,priorClosedYears:=3}

theorem business_casualty_and_reclassification :
    ((businessHistory 24).result.map fun v=>(v.year.ordinary,v.year.longTerm))=some (4000,5000) ∧
    ((businessHistory 23).result.map (·.year.longTerm))=some 0 ∧
    (losingShares true).ordinary=some 84000 ∧ (losingShares false).ordinary=some 50000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
