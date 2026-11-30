import TaxLaw.OriginalIssueTests
namespace TaxLaw.IncomeDeductionsLaw
open StockExclusionLaw Lean

/-- §1202(f)–(k). Ownership history retains the first binding
    exchange limit. Counts are by event, amounts by issuer. -/
def ownerRows (x : BusinessReview) : List EstimateLine :=
  let q := x.history
  let result := examinedShare x
  let r := result.getD noExclusionDetail
  let ok := result.isSome
  let prior := ok && r.meetsStockTests
  let chain := followTransfers none q.history
  let qualifying := prior && chain.isSome
  let seen := fun (test : Event → Bool) => q.history.any (fun a => test a.event)
  let converted := qualifying && seen (fun e => match e with | .conversion v => v | _ => false)
  let transfer := fun (a : StockLink) => match a.event with
    | .giftOrDeath => true | .partner t => t | _ => false
  let transferred := qualifying && q.history.any transfer
  let exchange := qualifying && seen (fun e => match e with | .replacement .. => true | _ => false)
  let bound := exchange && chain.join.isSome
  let number := chain.join.getD 0
  let p := q.handoff.getD ⟨.other,false,false,0,0,0⟩
  let pass := prior && q.handoff.isSome
  let namedEntity := pass && p.entity != .other
  let attributed := namedEntity && r.eligibleGain>0
  let holder := q.hedge.getD (firstDay 4)
  let bar := prior && q.hedge.any facesBar
  let hedged := bar && r.shortBarLifted
  [taxLine converted "Conversion solely of qualified stock of the same issuer.",
   taxLine converted "Treat converted stock as qualified.", quarterDate converted q.firstHolding,
   baseLine attributed p.attributableGrossGain, baseLine attributed r.taken,
   baseLine attributed p.proportionateBasis,
   taxLine attributed "Pass-through eligible.",
   numbers (pass && p.qsbsSaleWithHoldingAsIndividual) r.ordinaryPercentage,
   taxLine (pass && p.heldContinuouslyFromAcquisition) "Interest held from acquisition until disposition.",
   baseLine (pass && named p) (min p.attributableGrossGain p.asIfOriginalInterest),
   taxLine namedEntity "Include a statutory pass-through entity.",
   taxLine (pass && p.entity == .partnership) "Partnership.",
   taxLine (pass && p.entity == .sCorp) "S corporation.",
   taxLine (pass && p.entity == .ric) "Regulated investment company.",
   taxLine (pass && p.entity == .commonTrust) "Common trust fund.",
   numbers (prior && !q.history.isEmpty) q.history.length,
   taxLine transferred "Qualified transfer.",
   taxLine transferred "Carry the manner of acquisition.",quarterDate transferred q.firstHolding,
   numbers transferred (q.history.filter transfer).length,
   taxLine (transferred && q.history.any (fun a => match a.event with | .giftOrDeath => !a.atDeath | _ => false))
      "Lifetime gift.",
   taxLine (transferred && q.history.any (·.atDeath)) "At death.",
   taxLine (transferred && seen (fun e => match e with | .partner t => t | _ => false))
      "Partner distribution meeting the special §1202(g) test.",
   taxLine prior "Apply rules similar to §1244(d)(2) at capital changes.",
   quarterDate exchange q.firstHolding,
   baseLine bound number ++ taxLine (exchange && !bound)
      "No built-in gain limit from an exchange into a qualifying small business.",
   baseLine bound number,
   taxLine (prior && seen (fun e => match e with
      | .replacement _ c => c.stockExchange351 && c.controlsImmediately368c | _ => false))
      "Transferee issuer controls the exchanged-stock corporation immediately after the §351 transfer.",
   baseLine ok (gainForExclusion q),
   baseLine (ok && q.issuePropertyMarketValue.isSome) (q.issuePropertyMarketValue.getD 0),
   quarterDate (ok && q.issuePropertyMarketValue.isSome) q.original.issued,
   baseLine (ok && q.issuePropertyMarketValue.isSome) (basisForLimit q),
   baseLine ok (q.postIssueProperty.map (fun a => max a.1 a.2)).sum,
   taxUnless bar hedged "Offsetting position bars exclusion.",
   numbers bar (rate true holder.firstHedge),
   quarterDate hedged holder.firstHedge.disposed ++ baseLine hedged q.original.gain,
   taxLine bar "Substantially reduced risk in the stock.",
   taxLine (bar && holder.shortSubstantiallyIdentical) "Short sale.",
   taxLine (bar && holder.putAtFixedPriceSubstantiallyIdentical) "Fixed-price put.",
   taxLine (bar && holder.otherRegulatedSubstantialRiskReduction) "Other regulated transaction.",
   taxLine bar "Include related persons under §§267(b) and 707(b).",
   taxLine true "Treasury prescribes necessary implementing and anti-avoidance rules."]

/-- State income starts with federal AGI. An ordinary-rate gain taxed
    only by California is added on Schedule CA. The paired calculation
    is restricted to a domestic single resident with wages, one investment,
    equal actual basis, regular long-term gain and no residual 28% class,
    separate AMT basis, installment sale or prior loss. -/
structure ExchangeWages where
  facts : BusinessReview
  wages : Nat
  soleInvestmentAndSameBasisResident : Bool
  deriving Repr, ToJson, FromJson

structure HolderComparison where
  stock : ExclusionLedger
  federalAGI : Int
  stateAGI : Int
  federalNIIT : Int
  federalAMT : Int
  stateSurtax : Int
  federalTax : Int
  stateTax : Int
  total : Int
  deriving DecidableEq, Repr, ToJson

def transferAndFile (x : ExchangeWages) : Option HolderComparison := do
  let p := x.facts.history
  let s ← examinedShare x.facts
  guard (x.soleInvestmentAndSameBasisResident && p.filing == .single && p.holderNotCorporation &&
    p.yearStart.stamp == 20250101 && p.original.sold.year == 2025 &&
    p.original.sold.stamp > p.firstHolding.stamp + 10000 && p.hedge.isNone &&
    s.gainAt28 == 0 && s.amtPreference == 0)
  let w := worker x.wages
  let h := {w.base.household with longTermGains := s.otherGain}
  let ca := w.base.california
  let ca := {ca with adjustments := {ca.adjustments with otherAdditions := s.excluded}}
  let r ← (Personal.calculate {w with base := {w.base with household := h, california := ca}}).toOption
  guard (StockExclusionLaw.checked x.wages s.otherGain s.stateGain r)
  return ⟨s,r.federal.line.agi,r.california.worldAGI,r.federal.line.niit,r.federal.line.amt,
          r.california.behavioralHealthTax,r.federal.line.netTax,r.california.netTax,r.netTax⟩

def mergerSale (firstQualified : Bool) : ExchangeWages :=
  ⟨⟨twiceExchanged firstQualified,none,none,[],false⟩,120000,true⟩

def indicator (p : ExchangeWages) :=
  (transferAndFile p).map fun b => (b.stock.excluded,b.federalNIIT,b.stateSurtax,b.federalTax,b.stateTax)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 14000000 in
theorem two_reorganizations_two_returns :
    indicator (mergerSale true) = some (500000,14060,643,100470,112388) ∧
    indicator (mergerSale false) = some (270000,22800,643,156924,112388) := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
