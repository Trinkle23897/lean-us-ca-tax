import TaxLaw.BusinessDispositionPool
import TaxLaw.RecaptureOfLand

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open AssetCharacterLaw (Machinery Collation Field)
open Markets (Conveyance Depreciable Terrain DepletionCost)

structure DistributionGain where
  immediateFairValueRecapture : Nat
  attributed751b : Nat
  deriving Repr, ToJson, FromJson
def DistributionGain.attributed (x : DistributionGain) :=
  AssetCharacterLaw.received (x.immediateFairValueRecapture,x.attributed751b,0)

def transferredLimit : Conveyance → Option Nat
  | .carry332_351_361_721_731 a .. => some a
  | _ => none
def unrelatedBusinessAfter : Conveyance → Bool
  | .carry332_351_361_721_731 _ a b => a && b
  | _ => false

structure Recovery1245 where
  property : Machinery
  facts : Depreciable
  research : Bool := false
  bulk : Bool := false
  currentProductionProperty : Bool := true
  saleExchangeConversion : Bool := true
  distributedByPartnership : Option DistributionGain := none
  amortizationSection : String := ""
  intangibles : Option Collation := none
  exemptUseCeased : Bool := false
  deriving Repr, ToJson, FromJson

namespace Recovery1245
-- Periods exclude pre-distribution adjustments if the partnership supplies
-- a §1245(b)(5) amount. A group of intangibles has a separate combined cap.
def depreciable (x : Recovery1245) : Option Depreciable := do
  let mut p := x.facts
  if let some d := x.distributedByPartnership then
    let prior ← d.attributed
    p:={p with periods:=⟨prior,prior,true,false⟩::p.periods}
  return {p with section1245:=AssetCharacterLaw.machinery x.currentProductionProperty x.property}

def recovered (x : Recovery1245) := x.depreciable.map AssetCharacterLaw.recapture
def toPool (x : Recovery1245) (q : TradeDisposition) : Option TradeDisposition := do
  let p ← x.depreciable
  guard (!Markets.exceptional1245 p)
  let rest := (p.realizedOrOtherDispositionFMV:Int)-p.adjustedBasis-AssetCharacterLaw.recapture p
  return {q with amountIncludedAfterRecapture:=rest}

def lines (x : Recovery1245) : List EstimateLine :=
  let s := x.property
  let p := x.depreciable.getD x.facts
  let ok := x.depreciable.isSome && p.section1245
  let y := p.realizedOrOtherDispositionFMV
  let f := s.tangibleNonbuildingBasisReflectsIntegralResearchOrBulkUse
  let mode := p.transfer
  let gift := match mode with | .gift => true | _ => false
  let death := match mode with | .death i => !i | _ => false
  let like := match mode with | .replaced1031_1033 a b => some (a,b) | _ => none
  let prior := x.distributedByPartnership
  let logo := x.intangibles
  let b := baseLine ok
  let t := metTest
  [t ok ++ missingEstimate x.depreciable.isNone "Check partnership recapture and §751(b).",
   b (Markets.recompute p.periods p.adjustedBasis),baseLine (ok && x.saleExchangeConversion) y,baseLine (ok && !x.saleExchangeConversion) y,
   knownDollars x.recovered,t ok,b (p.periods.map Markets.addBack).sum,t (p.periods.any (·.substantiated)),
   t (AssetCharacterLaw.treatAsAmortization .us x.amortizationSection),t ok,t s.personal,t f,
   t (f && !x.bulk && !x.research),t (f && x.research),t (f && x.bulk),t s.realPropertyQualifiedAmortization,
   t s.singlePurpose168i13,t s.nonbuildingPetroleumStorage,t s.railroadGradeOrTunnel,t (s.qualifiedProduction168n && x.currentProductionProperty),
   t gift,t death,knownDollars (transferredLimit mode),knownDollars (like.map fun n => n.1+n.2),
   knownDollars (like.map Prod.fst),knownDollars (like.map Prod.snd),t prior.isSome,knownDollars (prior.bind DistributionGain.attributed),
   knownDollars (prior.map (·.immediateFairValueRecapture)),knownDollars (prior.map (·.attributed751b)),
   t (unrelatedBusinessAfter mode),taxLine x.exemptUseCeased "Deemed disposition when unrelated use ends.",
   t (p.periods.any (·.from194BasisBeforeTenthPriorYear)),
   knownDollars (logo.map fun l=>(AssetCharacterLaw.together .us l).2),
   t (logo.any (fun l=>l.list197.any (fun a=>a.basis>a.saleAtFMV))),
   taxLine ok "Adjust basis under regulations.",taxLine ok "Recognize ordinary income despite other nonrecognition rules."]
end Recovery1245

structure ExtractionLoss where
  sale : Field
  terrain : Terrain
  mineral : Option DepletionCost
  priceInsteadOfFMV : Bool
  exceptionsAndPriorAmountsVerified : Bool
  sShares : Bool := false
  deriving Repr, ToJson, FromJson

namespace ExtractionLoss
def first (x : ExtractionLoss) := (AssetCharacterLaw.land false x.sale).map Prod.snd
def share (x : ExtractionLoss) := do
  let u ← x.first
  guard x.exceptionsAndPriorAmountsVerified
  (AssetCharacterLaw.land true {x.sale with previouslyOrdinary:=u}).map Prod.snd
def landRows (x : ExtractionLoss) :=
  let q := x.sale
  let ok := x.first.isSome && q.terms.taxpayer175>0
  let n := AssetCharacterLaw.scheduled false q
  let b := baseLine ok
  [metTest ok,b (Markets.percentDollars q.terms.taxpayer175 n),b (AssetCharacterLaw.fieldGain q),
   b q.valueOrProceeds,b q.adjustedBasis,knownDollars (if x.exceptionsAndPriorAmountsVerified then x.first else none),
   metTest (q.terms.taxpayer175>0),rateAtRow ok n 100,
   missingEstimate (!x.exceptionsAndPriorAmountsVerified) "Check exceptions analogous to §1245."]
def costRows (x : ExtractionLoss) :=
  let q := x.sale
  let ok := x.share.isSome && q.terms.excluded126>0
  let n := AssetCharacterLaw.scheduled true q
  let b := baseLine ok
  [metTest ok,b (Markets.percentDollars q.terms.excluded126 n),b (AssetCharacterLaw.fieldGain q),
   b q.valueOrProceeds,b q.adjustedBasis,knownDollars x.share,metTest (q.terms.excluded126>0),rateAtRow ok n 100,
   missingEstimate x.share.isNone "Check §1245 exceptions, gain already ordinary, and the exact ten-year boundary.",
   numbers ok 1245,taxLine ok "Treat as §1245 for §§170(e) and 751(c)."]
def mineralRows (x : ExtractionLoss) :=
  let m := x.mineral.getD ⟨0,0,0,0,none⟩
  let g := AssetCharacterLaw.fieldGain x.sale
  let ok := x.mineral.isSome && Markets.validMinerals m && x.sale.coveredSale
  let a := Markets.mineralCost m
  let b := baseLine ok
  let t := metTest
  [t ok,b a,b m.qualifying263616617,b m.depletionReducingBasis,b g,t ok,
   baseLine (ok && x.priceInsteadOfFMV) x.sale.valueOrProceeds,baseLine (ok && !x.priceInsteadOfFMV) x.sale.valueOrProceeds,
   b x.sale.adjustedBasis,baseLine (ok && x.exceptionsAndPriorAmountsVerified) (min g a),t ok,
   baseLine (ok && m.fractionalInterest.isNone) a,baseLine (ok && m.fractionalInterest.isSome) a,b m.provedUnrelated,
   t ok,t (m.qualifying263616617>0),t (m.depletionReducingBasis>0),b m.previouslyRecaptured617,
   missingEstimate (x.mineral.isSome && (!ok || !x.exceptionsAndPriorAmountsVerified)) "Check cost attribution and regulations.",
   numbers ok 1245,numbers (ok && x.sShares) 751]
def wetRows (x : ExtractionLoss) :=
  let p := x.terrain
  let wet := p.convertedWetland
  let farm := p.farmedBeyondGrazing || p.farmedIncludingGrazing
  let gain := (x.sale.valueOrProceeds:Int)-x.sale.adjustedBasis
  let s := AssetCharacterLaw.wetland (p,gain,x.sale.previouslyOrdinary)
  let ok := s.isSome && x.sale.coveredSale && x.exceptionsAndPriorAmountsVerified
  [baseLine (ok && gain>0) (gain.toNat-x.sale.previouslyOrdinary),
   signedLine (ok && gain<0) gain ++ taxLine (ok && gain<0) "Long-term capital loss.",
   metTest (Markets.restricted p),metTest (wet && (p.convertedByOwner || farm)),metTest (wet && p.convertedByOwner),
   metTest (wet && farm),metTest (p.highlyErodibleCropland && p.farmedBeyondGrazing),metTest p.carriedBasisFromTaintedLand,
   missingEstimate (Markets.restricted p && !ok) "Confirm recognized loss, prior ordinary gain and regulatory exceptions."]
end ExtractionLoss

def recaptureMachine : Recovery1245 :=
  {facts:=AssetCharacterLaw.machine,property:={AssetCharacterLaw.production with personal:=true,qualifiedProduction168n:=false}}
def fieldOnSale : ExtractionLoss :=
  ⟨AssetCharacterLaw.conservation,{},none,true,true,false⟩
def depositsSold : ExtractionLoss :=
  {fieldOnSale with mineral:=some (AssetCharacterLaw.mineralShare true).2.1}
def wetAfterChange : ExtractionLoss :=
  {fieldOnSale with terrain:={convertedWetland:=true,farmedIncludingGrazing:=true},sale:={fieldOnSale.sale with previouslyOrdinary:=12800}}

def toPriorYears : Option AssetCharacterLaw.Recaptured := do
  let basis := businessHistory 24
  let m ← recaptureMachine.toPool ⟨.ordinaryTrade true true false,false,false,false,0,false,false,false,false⟩
  ({basis with dispositions:=m::basis.dispositions} : Balance1231).result

theorem recapture_before_other_disposition_rules :
    recaptureMachine.recovered=some 8200 ∧ (toPriorYears.map (·.year.longTerm))=some 11800 ∧
    fieldOnSale.first=some 5600 ∧ fieldOnSale.share=some 7200 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
