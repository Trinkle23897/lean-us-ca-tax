import TaxLaw.FederalGainClasses
import TaxLaw.RatesOnMinors

namespace TaxLaw.IncomeDeductionsLaw
open Taxable Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- §1(h)(11). Detail amounts in (B) and (C) are totals within
    each classification. They can overlap. Only preferential amounts
    count in (A). Extraordinary losses grouped by share are inputs. -/
def dividendRows (q : FederalRateFacts) : List EstimateLine :=
  let ds := q.dividends.getD []
  let ok := quantifiedGains q
  let items := ok && q.dividends.isSome
  let x := q.amounts
  let domestic := fun d : DividendReview => d.item.company.domesticOrTreated7874b
  let foreign := fun d => !domestic d
  let risk := fun d : DividendReview => counted d.item.holding ≤ radius d.item.holding
  let costs := fun (test : DividendReview → Bool) =>
    baseLine (items && ds.any test) ((ds.filter test).map (fun d => d.item.amount)).sum
  let foreignCompany := fun d => foreign d && eligibleCompany d.item.company
  let surrogate := fun d => foreign d && d.item.company.surrogateAfterStatutoryDate
  let foreignPool := fun d => foreign d && d.item.company.pficThisOrPreviousYear
  [baseLine ok (x.netCapitalWithoutDividends-x.electedGainAsInvestmentIncome+x.qd),
   baseLine ok x.qd ++ missingEstimate (ok && !items && x.qd > 0)
     "Supply individual dividend tranches to examine qualification.",
   baseLine items (ds.map (fun d => preferential d.item)).sum,
   costs domestic,
   costs foreignCompany,
   costs (fun d => d.item.company.exempt501or521ThisOrPreviousYear || d.mutualSavings591 || d.employerSecurity404k),
   costs (fun d => d.item.company.exempt501or521ThisOrPreviousYear),
   costs (fun d => d.mutualSavings591),
   costs (fun d => d.employerSecurity404k),
   costs (fun d => risk d || d.relatedPayments),
   costs (fun d => risk d) ++
     taxLine items "Count the day of sale, exclude the day acquired and risk-reduced days in the applicable window.",
   costs (fun d => d.relatedPayments),
   costs foreignCompany,
   costs (fun d => foreign d && d.usPossession),
   costs (fun d => foreign d && d.qualifyingTreaty),
   costs (fun d => foreign d && !d.usPossession && !d.qualifyingTreaty && d.item.company.readilyTradableOnUSMarket),
   costs (fun d => foreignPool d || surrogate d),
   costs foreignPool,
   costs surrogate,
   taxLine (ok && x.qd > 0) "Apply §904(b)(2)(B)-type adjustments for the dividend rate differential.",
   baseLine items (ds.map (fun d => d.item.takenAsInvestmentIncome)).sum,
   baseLine items (ds.map (fun d => longLoss d.shareLoss d.aggregateExtraordinaryQualified)).sum,
   baseLine items ((ds.filter (fun d => d.passThroughFund)).map (fun d => d.item.eligibleAfter854and857)).sum]

inductive IncomeTaxQuestion where
  | rateOne (q : FederalRateFacts)
  deriving Repr, ToJson, FromJson

def taxableRatesPlan : IncomeTaxQuestion → Plan Effect
  | .rateOne q => ⟨"US:1", bracketRows q ++ childRows q ++ gainRows q ++ dividendRows q ++ replacementTables q⟩

def taxableRatesRule := readPlan taxableRatesPlan

theorem taxableRates_cases (k : String) (x : IncomeTaxQuestion) (v : Judgments Effect) :
    resolve (taxableRatesRule k) x = some v ↔ permits (taxableRatesRule k) x v :=
  prescribed_effect _ _ _

def ordinaryStockSale : FederalRateFacts :=
  ⟨.person .single,⟨224250,10000,145000,0,0,0⟩,none,none,
    some [⟨(exampleLot true).item,false,false,false,false,false,false,0,0⟩],true⟩

def studentReturn : FederalRateFacts :=
  ⟨.person .single,⟨8450,6000,0,0,0,0⟩,some studentInvestment,none,none,true⟩

def trustGainSale : FederalRateFacts :=
  let facts : GainsSource := ⟨⟨1700,4000,2000,100,400,200,3900,2000,1100⟩,some .trust,500,0⟩
  ⟨.trust,⟨70000,0,42000,0,3000,3000⟩,none,some facts,some [],true⟩

theorem trust_special_rates :
    quantifiedGains trustGainSale = true ∧
    gainBands trustGainSale = ⟨28000,0,0,36000,3000,3000⟩ ∧
    effectiveCents trustGainSale = 1713650 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
