import TaxLaw.HistoricTransitionPools
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def transitionRatio (ok : Bool) (r : Rat) := ratioIf ok r.num.toNat r.den
def unitIncome965 (x : TransitionPool) : List Finding :=
  let r := transitionRollup x
  let t := x.exampleUnit
  let ok := transitionRollupValid x
  let eligible := ok && specified965 t && !t.noncorporateDeemedForCashOnly
  let d := positive965 t > 0
  let negative := negative965 t > 0
  let n := insuranceAmount ok
  let add := take965 t positive965
  let designation := ok && r.deficit > r.before && negative
  let affiliated := ok && !x.affiliates.isEmpty
  let group := insuranceAmount affiliated
  let fraction := transitionRatio affiliated (groupShare965 x)
  [amountIf (eligible && d) (positive965 t) ++ reviewIf (!ok) "Verify §958 ownership, last pre-2018 year, deficits and contemporaneous valuations.",
   balanceIf eligible (historicalDeferred t.cfc t.november),
   balanceIf eligible (historicalDeferred t.cfc t.december),
   n (add-r.unitLocalReduction),
   n r.unitLocalReduction,
   n add,
   n r.before,
   n r.deficit,
   n r.localUsed,
   n r.deficit,
   n r.before,
   instructionIf designation "Identify deficit amounts by corporation on the shareholder designation.",
   insuranceAmount designation r.unitDesignation,
   amountIf designation x.qualifiedDesignatedUnitDeficit ++ instructionIf designation "Identify the qualified activity under §952.",
   amountIf (eligible && negative) (negative965 t),
   balanceIf eligible (post1986EP t.november),
   instructionIf (eligible && t.asOfNovemberSFCAndUSOwner) "Specified on November 2, 2017.",
   instructionIf (eligible && t.asOfNovemberSFCAndUSOwner) "U.S. shareholder on November 2, 2017.",
   n (take965 t negative965),
   n (r.unitLocalReduction+r.unitGroupReduction) ++ instructionIf (eligible && d) "Record §965(b) previously taxed E&P separately.",
   n r.unitDesignation ++ instructionIf (eligible && negative) "Restore E&P for designated deficits to the same activity and coordinate group adjustments.",
   group r.net,
   group (r.before-r.localUsed),
   group (r.deficit-r.localUsed),
   group r.deficit,
   group r.before,
   fraction,
   group (min r.groupExcess r.groupWeights),
   group r.groupExcess,
   group r.groupWeights,
   group ((r.deficit-r.localUsed)*groupShare965 x),
   group r.groupUsed,
   group r.weight,
   fraction,
   group (r.before-r.localUsed),
   group r.groupWeights,
   fraction]
structure TransitionRate where
  pool : TransitionPool
  daysThrough2017 : Nat
  daysFollowing : Nat
  allocableDirectTaxes : Nat
  allocableDeemedTaxes : Nat
  electCorporateForeignTaxCredits : Bool
  deriving Repr, ToJson, FromJson
def highestCorporateRate (x : TransitionRate) : Rat :=
  (35*(x.daysThrough2017 : Rat)+21*x.daysFollowing)/(100*(x.daysThrough2017+x.daysFollowing))
structure DeferredTaxComputation where
  gross : Rat
  liquid : Rat
  other : Rat
  deductionCashPct : Rat
  deductionOtherPct : Rat
  deduction : Rat
  barredPct : Rat
  grossUp : Rat
  deriving Repr, DecidableEq
def historicTaxAmounts (x : TransitionRate) : DeferredTaxComputation :=
  let s := transitionRollup x.pool
  let highest := highestCorporateRate x
  let cash := min s.net s.cash
  let other := s.net-cash
  let a := 1 - 155/(1000*highest)
  let b := 1 - 8/(100*highest)
  let d := a*cash+b*other
  let pct := if s.net > 0 then (771*other+557*cash)/(1000*s.net) else 0
  let extra := if x.electCorporateForeignTaxCredits && s.net > 0
    then x.allocableDeemedTaxes*(s.net-d)/s.net else 0
  ⟨s.net,cash,other,a,b,d,pct,extra⟩
def taxYearsVerified (x : TransitionRate) :=
  let y := x.daysThrough2017+x.daysFollowing
  transitionRollupValid x.pool && 0 < y && y ≤ 366 &&
    (x.electCorporateForeignTaxCredits || x.allocableDeemedTaxes == 0) &&
    ((transitionRollup x.pool).net > 0 || x.allocableDeemedTaxes+x.allocableDirectTaxes == 0)
def transitionCashRows (x : TransitionRate) : List Finding :=
  let ok := taxYearsVerified x
  let r := historicTaxAmounts x
  let g := transitionRollup x.pool
  let t := x.pool.exampleUnit
  let cash := t.finalCash
  let n := insuranceAmount ok
  let usable := ok && specified965 t
  let q := amountIf usable
  let ratio := transitionRatio ok
  [n r.deduction ++ reviewIf (!ok) "Verify inclusion year rate under §15 and foreign taxes.",
   n (r.other*r.deductionOtherPct),
   n r.gross,
   n g.cash,
   n (r.liquid*r.deductionCashPct),
   ratio (highestCorporateRate x),
   ratio r.deductionOtherPct,
   ratio r.deductionCashPct,
   n g.cash,
   n g.cash,
   n g.last,
   n ((g.middle+g.first)/2),
   n g.middle,
   n g.first,
   q (foreignLiquidity cash),
   q cash.money,
   q (netReceivables965 cash),
   q (liquidAssets965 cash),
   q cash.activeMarket,
   q cash.paperDepositsAndGovernment,
   q cash.foreignCurrency,
   q cash.underOneYear,
   q cash.equivalentAsset,
   q (netReceivables965 cash),
   q cash.receivables,
   q cash.payables,
   q cash.duplicateDemonstrated,
   amountIf (usable && t.noncorporateDeemedForCashOnly) (foreignLiquidity cash),
   q cash.disregardedReduction]
def transitionTaxRows (x : TransitionRate) : List Finding :=
  let ok := taxYearsVerified x
  let r := historicTaxAmounts x
  let n := insuranceAmount ok
  let t := x.pool.exampleUnit
  let c := ok && specified965 t && !t.noncorporateDeemedForCashOnly
  let dates := [t.november,t.december]
  let e := if historicalDeferred t.cfc t.november ≥ historicalDeferred t.cfc t.december then t.november else t.december
  let barred := r.barredPct*(x.allocableDirectTaxes+x.allocableDeemedTaxes : Nat)
  let part := fun (w : Rat) => transitionRatio (ok && r.gross > 0) (w/r.gross)
  [instructionIf c "Specified corporation for the transition computation.",
   amountIf c (positive965 t),
   balanceIf c (historicalDeferred t.cfc e),
   amountIf c e.usTaxableECI,
   amountIf (c && t.cfc) e.previouslyIncluded959,
   amountIf (c && t.cfc) e.otherOwnersRegulatoryAdjustment,
   balanceIf c (post1986EP e),
   balanceIf c (doubleDate965 t) ++ countIf c dates.length,
   amountIf c e.distributionsToAddBack,
   instructionIf c "Specified foreign corporation.",
   instructionIf (c && t.cfc) "Controlled foreign corporation.",
   instructionIf (c && t.domesticCompanyShareholder) "At least one domestic corporate U.S. shareholder.",
   instructionIf (c && !t.cfc) "Limited CFC treatment for §§951, 961 and the pro rata share.",
   instructionIf (ok && t.pfic && !t.cfc) "PFIC excluded for this holder.",
   transitionRatio c (share965 t.share),
   n r.deduction,
   instructionIf ok "Treat deduction as tax-exempt income under §§705 and 1367.",
   instructionIf ok "Deduction is outside tax-exempt income for §1368(e) AAA adjustments.",
   n barred,
   transitionRatio ok r.barredPct,
   part (771*r.other/1000),
   n r.other,
   n r.gross,
   part (557*r.liquid/1000),
   n r.liquid,
   n r.gross,
   n barred ++ instructionIf ok "Bar deduction of the ineligible credit portion even when credit was waived.",
   n r.grossUp,
   n (r.gross-r.deduction),
   n r.gross,
   n r.deduction,
   n r.gross]
def estimatedTransition : TransitionRate := ⟨closingGroup965,0,365,0,0,false⟩
set_option maxRecDepth 60000 in
theorem old_and_new_rate_deductions :
    (historicTaxAmounts estimatedTransition).deduction * 35/100 = 19000 ∧
    (historicTaxAmounts {estimatedTransition with daysThrough2017 := 365,daysFollowing := 0}).deduction *
      35/100 = 26100 ∧
    (historicTaxAmounts estimatedTransition).barredPct * 105000 = 74535 :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
