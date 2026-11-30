import TaxLaw.CrossBorderPaymentTests

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def liabilityLines59A (q : PaymentSurvey) : List EstimateLine :=
  let e := groupPayments59A q
  let v := yearAmount59A q
  let ok := paymentScope q
  let b := ok && v.subject
  let degree := fun a => [clause (b && a) False (Effect.rate v.rateBps 10000)]
  let f := baseLine b
  let protectedPart := q.research41+v.protected42_45_48
  [baseLine ok v.tax ++ missingEstimate (!ok) "Check taxable years, aggregation, gross receipts, rates and credits.",
   f v.tax,f v.tax,degree true ++ f v.minimum,
   f (q.regular26 - (q.creditsNetOf33_37_53-protectedPart)),f q.creditsNetOf33_37_53,
   f protectedPart,f q.research41,f v.protected42_45_48,
   degree e.bankDealerRulesAfterExceptions,degree e.bankDealerRulesAfterExceptions,
   degree (e.bankDealerRulesAfterExceptions && q.bank),
   degree (e.bankDealerRulesAfterExceptions && q.registeredDealer),
   f e.applicable42_45_48,f q.housing42,f q.generation45,f q.investment48,
   f v.modified,f v.modified,f v.companyAmount,f (relevantNOL59A q)]

def benefitLines59A (q : PaymentSurvey) : List EstimateLine :=
  let r := yearAmount59A q
  let p := q.selected
  let e := relatedLine p
  let n := Alt.counted59A e
  let valid := paymentScope q
  let paid := valid && e.foreignRelatedOrInversion && !Alt.notEroding e.kind
  let benefit := fun on => baseLine (paid && on) n
  let was := fun k => benefit (p.payment==k)
  let withheld := paid && p.withheldBps>0
  let relief := baseLine withheld (p.deducted-n)
  let normal := p.payment == .deductible || p.payment == .costOfService || p.payment == .derivative
  let ins := p.payment == .reinsure803 || p.payment == .reinsure832
  let pct := [clause (valid && r.denominator>0) False (Effect.rate r.groupAmount r.denominator)]
  let gross := (((groupPayments59A q).classifiedGroupPayments.filter
     (fun l => Alt.grossReduction l.kind)).map Alt.denominator59A).sum
  let share := Alt.interest163j q.related163j q.other163j q.suspendedInterest
  let skipped := fun a => baseLine (valid && a) p.deducted
  [benefit true,benefit normal,was .depreciable,benefit ins,was .reinsure803,was .reinsure832,
   was .inversion,relief,relief,relief,relief,[clause withheld False (.rate p.withheldBps 3000)],
   baseLine valid share.1 ++ baseLine valid share.2,pct,pct,
   baseLine valid r.groupAmount,baseLine valid r.denominator,baseLine valid (r.denominator-gross),
   baseLine valid gross,skipped (Alt.notEroding e.kind),skipped (p.payment == .excluded172or245Aor250),
   skipped (serviceExempt59A p),skipped (Alt.qualifiedDerivative (derivativeTests p))]

def taxpayerLines59A (q : PaymentSurvey) : List EstimateLine :=
  let p := q.selected
  let r := yearAmount59A q
  let line := relatedLine p
  let valid := paymentScope q
  let payment := valid && line.foreignRelatedOrInversion && !Alt.notEroding line.kind
  let count := fun b => taxLine (payment && b) "Base erosion payment."
  let k := p.payment
  let foreign := p.foreignRecipient
  let invert := k == .inversion
  let service := fun b => taxLine (k == .costOfService && b) "Apply the services cost method exclusion."
  let related := fun b => taxLine (valid && b) "Related party for §59A."
  let owner := 2500≤p.voteAfter318 || 2500≤p.valueAfter318
  let guidance := taxLine valid
  [count true,count (k == .deductible || k == .derivative || k == .costOfService),
   count (k == .depreciable),count (k == .reinsure803 || k == .reinsure832),
   count invert,count invert,count (invert && lateSurrogate p),
   count (invert && p.sameExpandedGroupAsEligibleSurrogate),
   taxLine invert "Use §7874 definitions.",taxUnless (invert && p.relatedSurrogateAfter7874)
      p.domesticUnder7874b "Treat as a surrogate foreign corporation.",
   taxLine invert "Use the expanded group under §7874(c)(1).",
   service (serviceExempt59A p), service (p.serviceMethodWithoutSignificanceTest && p.chargeEqualsServiceCost),
   service (serviceExempt59A p),baseLine valid r.tax,taxLine (valid && r.subject) "Applicable taxpayer.",
   taxLine (valid && q.eligibleCorporation) "Corporation outside the RIC, REIT and S corporation exceptions.",
   fractionLine valid (annualGross59A q.preceding) (27720*q.preceding.length),
   [clause valid False (.rate r.thresholdPercent 100)],
   baseLine valid (q.preceding.map GrossYear59A.foreignEffectivelyConnected).sum,
   guidance "Annualize short years using §448(c)(3) after returns and allowances, including predecessors.",
   guidance "Use §52(a), including foreign corporations.",taxLine foreign "Foreign person under §6038A(c)(3).",
   related (related59A p),related (related59A p),related owner,related p.related267or707ToCompanyOrOwner,
   related p.related482,related owner,related (p.voteAfter318≥2500),related (p.valueAfter318≥2500),
   guidance "Apply modified §318 attribution.",[clause valid False (.rate 10 100)],
   guidance "Omit downward §318(a)(3)(A) through (C) attribution from foreign to U.S. persons."]

def instrumentLines59A (p : RelatedPayment) : List EstimateLine :=
  let d := derivativeTests p
  let exempt := Alt.qualifiedDerivative d
  let exception := taxLine exempt "Exclude this qualified derivative payment."
  let stage := fun b => taxLine (d.covered && b) "Required qualification condition met."
  let deny := fun b => taxLine (d.covered && b) "Disallow the qualified derivative exclusion."
  let ref := fun k => taxLine (d.covered && k==p.reference) "Permitted underlying."
  let delegated := taxLine true
  [exception,exception,exception,stage d.markToMarket,stage p.gainOrdinary,stage p.itemsOrdinary,
   deny (!p.reported6038A),deny (p.independentlyErodes || p.nonDerivativePart),
   deny p.independentlyErodes,deny p.nonDerivativePart,stage true,stage true,
   ref .share ++ ref .depositaryReceipt,ref .debt,ref .tradedCommodity,ref .currency,ref .rateOrIndex,
   taxLine p.underlyingItself "Exclude the underlying itself.",
   taxLine (p.reference == .depositaryReceipt) "Treat the receipt as stock, absent contrary guidance.",
   taxLine p.insuranceContract "Exclude qualifying insurance, annuity and endowment contracts.",
   delegated "The Secretary prescribes implementing rules.",delegated "Require anti-avoidance adjustments.",
   delegated "Address intermediaries and conduits.",delegated "Address designed arrangements.",
   delegated "Address characterization of payments.",delegated "Address substitution of payments.",
   delegated "Issue derivative and contract-component rules."]

def beatParagraphs (q : PaymentSurvey) :=
  liabilityLines59A q ++ benefitLines59A q ++ taxpayerLines59A q ++ instrumentLines59A q.selected

theorem erosion_groups_in_order (q : PaymentSurvey) :
    [(liabilityLines59A q).length,(benefitLines59A q).length,
      (taxpayerLines59A q).length,(instrumentLines59A q.selected).length] = [21,23,34,27] := by rfl

end TaxLaw.IncomeDeductionsLaw
