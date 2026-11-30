import TaxLaw.MerchantOperators

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

structure ShipAcquisition where
  bought : Date
  ordinaryCost : Nat
  qualifyingVessel : Bool
  deriving Repr, ToJson, FromJson

structure ReplacementPurchase where
  owner : MaritimeCompany
  disposedShip : Nat
  electedAndOtherwiseTaxable : Bool
  sale : Date
  closeFirstYear : Date
  proceeds : Nat
  depreciatedBasis : Nat
  replacements : List ShipAcquisition
  approvedExtension : Option Date
  replacementOrDecisionNotice : Option Date
  finalPurchasesAndTermsVerified : Bool
  deriving Repr, ToJson, FromJson

def priorAnniversary (p : Date) : Date :=
  let q := {p with year := p.year-1}
  if q.valid then q else {q with day := 28}

def normalShipDeadline (p : ReplacementPurchase) := ISO.afterMonths p.closeFirstYear 36

def replacementEvent (p : ReplacementPurchase) (a : ShipAcquisition) : Elections.Replacement :=
  let soldEligible := ((p.owner.ships[p.disposedShip]?).bind normalizeShip).isSome
  ⟨operatorBeforeCessation p.owner && soldEligible && a.qualifyingVessel,
   p.electedAndOtherwiseTaxable,p.sale,a.bought,p.closeFirstYear,p.approvedExtension,
   p.proceeds,p.depreciatedBasis,a.ordinaryCost⟩

def qualifyingAcquisitions (p : ReplacementPurchase) :=
  p.replacements.filter (fun a => Elections.replaced (replacementEvent p a))

structure ShipRollover where
  recognized : Nat
  deferred : Nat
  aggregateBasis : Nat
  basisByAcquisition : List (Nat × Nat)
  deadline : Date
  assessAtLeastThrough : Option Date
  deriving Repr, DecidableEq, ToJson

def rollShips (p : ReplacementPurchase) : Option ShipRollover := do
  let limit := normalShipDeadline p
  let test := replacementEvent p ⟨p.sale,0,true⟩
  guard (p.finalPurchasesAndTermsVerified && test.eligibleOperatorAndBothVessels &&
    p.electedAndOtherwiseTaxable && p.sale.valid2025 && p.closeFirstYear.valid &&
    p.sale.stamp ≤ p.closeFirstYear.stamp && limit.valid &&
    p.approvedExtension.all (fun d => d.valid && limit.stamp ≤ d.stamp) &&
    p.replacementOrDecisionNotice.all (fun d => d.valid && (ISO.afterMonths d 36).valid) &&
    p.replacements.all (fun r => r.bought.valid && r.ordinaryCost>0))
  let costs := (qualifyingAcquisitions p).map (·.ordinaryCost)
  let (recognize,basis) := Elections.vesselRoll {test with replacementCost := costs.sum}
  let shares := costs.map (fun c => (c*basis,costs.sum))
  return ⟨recognize,p.proceeds-p.depreciatedBasis-recognize,basis,shares,
    p.approvedExtension.getD limit,p.replacementOrDecisionNotice.map (fun n => ISO.afterMonths n 36)⟩

def replacementRows (x : ReplacementPurchase) : TradeRows :=
  let a := rollShips x
  let ok := a.isSome
  let date := normalShipDeadline x
  let r := a.getD ⟨0,0,0,[],date,none⟩
  let extension := ok && x.approvedExtension.isSome
  let cutoff := r.assessAtLeastThrough
  [[valueIf ok r.recognized,valueIf ok r.deferred,checkIf (!ok) "Confirm qualification, election, dates and completed replacements"],
   [dateIf ok (priorAnniversary x.sale)],[dateIf ok date],[dateIf extension r.deadline],
   [traceIf extension "Proper application and conditions for later date"],
   [traceIf (ok && !x.owner.corporation) "Noncorporate operator qualified by same criteria"],
   [traceIf ok "Operator elected §1359"],
   [dateIf cutoff.isSome (cutoff.getD date),checkIf (ok && cutoff.isNone) "Confirm date IRS notified"],
   [traceIf cutoff.isSome "May assess through protected period despite other bars"],
   valueIf ok r.aggregateBasis :: r.basisByAcquisition.map (fun p => ratioIf ok p.1 p.2)]

def twoReplacementShips : ReplacementPurchase :=
  ⟨maritimeCompany 16,0,true,⟨2025,12,2⟩,⟨2025,12,31⟩,3000000,1700000,
   [⟨⟨2024,12,1⟩,1900000,true⟩,⟨⟨2024,12,2⟩,800000,true⟩,⟨⟨2028,12,31⟩,1600000,true⟩],
   none,some ⟨2029,1,5⟩,true⟩

theorem one_year_lookback_and_basis :
    (rollShips twoReplacementShips).map (fun r =>
      (r.recognized,r.deferred,r.aggregateBasis,r.basisByAcquisition.length,r.assessAtLeastThrough)) =
        some (600000,700000,1700000,2,some ⟨2032,1,5⟩) :=
  by decide +kernel

end TaxLaw.BusinessCreditsLaw
