import TaxLaw.BuildingRecoveryByPeriod
import TaxLaw.ForeignStockDistributed

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open AssetCharacterLaw (Foreign Earnings)

structure StockAbroad where
  sale : Foreign
  saleGain : Nat
  alreadyDividend : Nat := 0
  alreadyOrdinary : Nat := 0
  alreadyShort : Nat := 0
  -- Pro rata amounts after allocation to the disposed block. Absence
  -- invokes the statutory burden-of-proof rule in §1248(h).
  earnings : Option (List (Earnings × Int)) := none
  selected : Nat := 0
  proRataUSAndForeignTax : Option (Nat × Nat) := none
  taxOnResidualLongTermAmount : Option Nat := none
  domesticStockSaleByUSPerson : Bool := false
  principalForeignStockHolding : Bool := false
  regulationExceptsHoldingSale : Bool := false
  nonExemptOnly923a4 : Bool := false
  distribution : Option AssetCharacterLaw.Distribution := none
  exchangedThroughCompanyQualifyingPreviousDay : Bool := false
  companyGain : Nat := 0
  deriving Repr, ToJson, FromJson

namespace StockAbroad
def counted (x : StockAbroad) :=
  x.earnings.map (fun entries => ((entries.filter (fun y=>AssetCharacterLaw.included y.1)).map Prod.snd).sum.toNat)
def lookThrough (x : StockAbroad) := x.domesticStockSaleByUSPerson && x.principalForeignStockHolding && !x.regulationExceptsHoldingSale
def other (x : StockAbroad) := x.alreadyDividend+x.alreadyOrdinary+x.alreadyShort
def dividend (x : StockAbroad) (ca : Bool) := do
  guard (x.other≤x.saleGain)
  let p := x.sale.shares
  let amounts := {p with usSellsForeign:=p.usSellsForeign || x.lookThrough,
                         gainAfter1248g2Exclusions:=x.saleGain-x.other, provenAttributableEP:=x.counted,
                         provenProRataHypotheticalLessForeignTax:=x.proRataUSAndForeignTax.map (fun (t : Nat × Nat) => t.1-t.2)}
  AssetCharacterLaw.foreign ca {x.sale with shares:=amounts}
def distributed (x : StockAbroad) := x.distribution.map fun q =>
  (AssetCharacterLaw.transfer {q with establishedCoveredEarnings:=x.counted}).1
def lines (x : StockAbroad) : List EstimateLine :=
  let y := x.dividend false
  let ok := y.any (·.activeSection)
  let c := y.bind (·.components)
  let n := (y.map (·.taxableDividend)).getD 0
  let cap := c.bind (fun v => x.taxOnResidualLongTermAmount.map (v.1+·))
  let d := x.distribution
  let de := d.any AssetCharacterLaw.appliesToStock
  let vote := x.sale.shares.maximumVoteWhileControlledInFiveYears
  let w := x.earnings.bind fun s=>s[x.selected]?
  let e := (w.map Prod.fst).getD (AssetCharacterLaw.treaty false)
  let included := w.isSome && AssetCharacterLaw.included e
  let tier := (ok || de) && e.lowerTier && included
  let t := metTest
  let k := fun a=>t (w.isSome && a)
  let swap := x.exchangedThroughCompanyQualifyingPreviousDay
  let recognized := AssetCharacterLaw.limitForRedemption (swap,x.companyGain,x.distributed.getD 0)
  [t ok ++ missingEstimate y.isNone "Check shares, gain, taxpayer type and dates.",
   t (x.sale.shares.usSellsForeign || x.lookThrough),t (vote.valid && vote.total≤10*vote.owned),baseLine ok n,
   knownDollars cap ++ missingEstimate (c.isSome && cap.isNone) "Compute tax on the residual as long-term gain.",
   knownDollars (c.map Prod.fst),knownDollars (x.proRataUSAndForeignTax.map Prod.fst),knownDollars (x.proRataUSAndForeignTax.map Prod.snd),
   knownDollars (c.map Prod.snd),knownDollars x.counted,t tier,t (ok || de),k e.tenPercentWhileControlledInFiveYears,
   signedLine tier ((w.map Prod.snd).getD 0),k included,k (e.firstDayOfYear>19621231),
   k e.attributableWhileHeldAndControlled,k e.owned958a2ThroughSoldStock,k (AssetCharacterLaw.eExcluded e),k e.prior951NetOf959,
   taxLine true "Paragraph repealed.",k (e.historicalLessDeveloped && e.firstDayOfYear<19760101),
   k (!e.treatyExemptOrReduced && if e.firstDayOfYear<19670101 then e.taxableUSSourceAndTrade else e.taxableECI),
   k (e.firstDayOfYear<19670101 && e.taxableUSSourceAndTrade),k (e.firstDayOfYear≥19670101 && e.taxableECI),
   k e.treatyExemptOrReduced,k (e.foreignTradeFSC && !e.nonexempt923a2OrExemptOnlyUnder923a4),
   k (e.nonexempt923a2OrExemptOnlyUnder923a4 && !x.nonExemptOnly923a4),k (e.nonexempt923a2OrExemptOnlyUnder923a4 && x.nonExemptOnly923a4),
   k e.foreignTradeFSC,k e.prior1293NetOf1293c,t x.lookThrough,t x.domesticStockSaleByUSPerson,t x.principalForeignStockHolding,
   taxLine x.lookThrough "Treat as exchange of underlying foreign stock.",t de,t de,t (d.any (·.coveredDomesticTenPercentHolder)),
   t (d.any (·.designatedDistribution)),knownDollars x.distributed,
   t (d.any (fun a=>a.toDomesticCorporation && a.periodCarries && a.immediateOwnershipTest)),
   t (d.any (·.periodCarries)),t (d.any (·.immediateOwnershipTest)),knownDollars x.distributed,
   t (x.sale.shares.redemption303 || x.other>0),t x.sale.shares.redemption303,baseLine true x.other,
   baseLine true x.alreadyDividend,baseLine true x.alreadyOrdinary,baseLine true x.alreadyShort,
   taxLine ((ok || de) && x.counted.isNone) "Treat the whole gain as a dividend."
     ++ taxLine (ok && x.proRataUSAndForeignTax.isNone) "Individual ceiling unavailable.",
   t swap,taxLine swap "Deem issued to the domestic company.",taxLine swap "Deem a distribution in redemption.",
   baseLine (swap && d.isSome) recognized ++ missingEstimate (swap && d.isNone) "Supply the deemed distribution.",
   t swap,knownDollars (y.map (·.treatedAsDividendFor245A)),numbers (ok || de) 959]
end StockAbroad

def stockSaleOverseas (proved : Bool) : StockAbroad :=
  {sale:=AssetCharacterLaw.actualSale 100,saleGain:=40000,alreadyOrdinary:=4000,
   earnings:=if proved then some [(AssetCharacterLaw.treaty false,12000),(AssetCharacterLaw.treaty true,9000)] else none,
   selected:=1}

theorem foreign_earnings_and_character :
    ((stockSaleOverseas true).dividend false).map (·.taxableDividend)=some 9000 ∧
    ((stockSaleOverseas false).dividend false).map (·.taxableDividend)=some 36000 ∧
    ((stockSaleOverseas true).dividend true).map (·.taxableDividend)=some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
