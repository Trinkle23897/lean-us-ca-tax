import TaxLaw.InventoryAdoption
import TaxLaw.DeferredRent

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure TransitLease where
  domesticWithValueAndDescription : Bool
  applied : Nat
  approved : Nat
  deriving Repr, ToJson, FromJson
def grandfathered (t : TransitLease) :=
  t.domesticWithValueAndDescription && 20030630 < t.applied && t.applied < 20040313 &&
    t.applied ≤ t.approved && t.approved < 20060101

structure LeaseExchange where
  exchangeOrConversionDate : Nat
  surrenderedNonqualifyingExemptLeaseDate : Option Nat
  nonqualifyingExemptLeaseOnReplacement : Bool
  otherwiseLikeKindOrInvoluntary : Bool
  marketAtStart : Nat
  withoutNonrecognitionBasis : Nat
  deriving Repr, ToJson, FromJson
def oldExemptLease (x : LeaseExchange) :=
  x.surrenderedNonqualifyingExemptLeaseDate.any (fun t => t < 20040313)
def barsExchange (x : LeaseExchange) :=
  x.exchangeOrConversionDate > 20041022 &&
    (oldExemptLease x || x.nonqualifyingExemptLeaseOnReplacement)
def useBasisOverride (x : LeaseExchange) :=
  x.exchangeOrConversionDate > 20041022 && x.otherwiseLikeKindOrInvoluntary && !barsExchange x
def exchangeLeaseBasis (x : LeaseExchange) :=
  if useBasisOverride x then some (min x.marketAtStart x.withoutNonrecognitionBasis) else none

structure FundsHeld where
  generalArrangementsPeak : Nat
  lesseeLoansIncludingDeemed : Nat
  deemed467 : Nat
  involvedLenderSupport : Nat
  noSeniorLenderClaim : Nat
  deriving Repr, ToJson, FromJson
def forbiddenSupport (f : FundsHeld) :=
  f.lesseeLoansIncludingDeemed - f.deemed467 + f.involvedLenderSupport + f.noSeniorLenderClaim

structure ExemptLetting where
  facts : Accounts.Opportunity
  leased : Bool
  leaseOrAcquisitionDate : Nat
  transit : Option TransitLease
  specifiedIntangibleLease : Bool
  partnershipRuleOnly : Bool
  exchange : Option LeaseExchange
  allocatedInterest : Nat
  funds : FundsHeld
  higherSupportAuthorized : Bool
  atRiskAtEntry : Nat
  terminalMarket : Nat
  riskTransferred : Nat
  marketValueOption : Bool
  stateOverride : Bool
  deriving Repr, ToJson, FromJson

def exemptUseWindow (x : ExemptLetting) :=
  x.leaseOrAcquisitionDate > 20040312 &&
    (!x.leased || ((!x.specifiedIntangibleLease || x.leaseOrAcquisitionDate > 20041003) &&
      !x.transit.any grandfathered)) && !x.partnershipRuleOnly

def exemptFacts (x : ExemptLetting) : Accounts.Opportunity :=
  let t := x.facts.tenancy
  { x.facts with
    tenancy := { t with
      supportAuthorizedBP := if x.higherSupportAuthorized then t.supportAuthorizedBP else 2000
      basis := (x.exchange.bind exchangeLeaseBasis).getD t.basis
      supportMaximumEver := x.funds.generalArrangementsPeak
      zeroAllowanceFunds := forbiddenSupport x.funds
      maintainedEquity := min x.atRiskAtEntry t.maintainedEquity
      residualAfterRiskShift := x.terminalMarket-x.riskTransferred }}

def useExpense (x : ExemptLetting) : Option (Nat × Nat) := do
  let q := exemptFacts x
  guard (q.confirmedStatutoryScopeAndAllLeaseDates && q.expenseIncludingAllocatedInterest ≥ x.allocatedInterest)
  if !exemptUseWindow x || q.usage == .noUse then
    guard (q.carriedLoss == 0)
    return (q.expenseIncludingAllocatedInterest,0)
  if x.leased then
    guard (Accounts.checkedLoss q && x.funds.deemed467 ≤ x.funds.lesseeLoansIncludingDeemed &&
      (!x.marketValueOption || q.tenancy.fixedOrBelowOrAboveMarketOption.isNone))
    let r := Accounts.loss q
    return (r.expenseThrough470,r.held)
  let gross := q.expenseIncludingAllocatedInterest+q.carriedLoss
  let held := if q.entireRecognizedUnrelatedSale then 0 else
    if q.usage == .former then (Accounts.loss q).held else gross-q.allocableIncome
  return (gross-held,held)

def exemptTenantRows (x : ExemptLetting) : List EstimateLine :=
  let q := exemptFacts x
  let t := q.tenancy
  let relation := useExpense x
  let (allowed,held) := relation.getD (0,0)
  let here := relation.isSome && exemptUseWindow x && q.usage != .noUse
  let current := here && q.usage == .currentlyExempt
  let former := here && q.usage == .former
  let lease := current && x.leased
  let r := Accounts.loss q
  let excepted := lease && r.leaseExcepted
  let fixed := t.fixedOrBelowOrAboveMarketOption
  let option := fixed.isSome || x.marketValueOption
  let long := lease && t.durationMonths > 60
  let limitedOption := lease && !t.aircraftFixedWingOrVessel && t.classLifeMonths > 84
  let denied := x.exchange.any barsExchange
  let basis := x.exchange.bind exchangeLeaseBasis
  let loss := q.expenseIncludingAllocatedInterest + q.carriedLoss - q.allocableIncome
  [baseLine here held ++ taxUnless current excepted "Suspend the excess under §470 before §469." ++
     missingEstimate relation.isNone "Verify the lease, costs, carry, dates and option.",
   baseLine here held ++ taxLine (here && held>0) "Carry to the next year on this property.",
   taxLine here "Test property-specific deductions.",
   baseLine current loss,
   baseLine current (q.expenseIncludingAllocatedInterest+q.carriedLoss),
   baseLine current (q.expenseIncludingAllocatedInterest-x.allocatedInterest),
   baseLine current x.allocatedInterest, baseLine current q.allocableIncome,
   taxLine current "Apply modified §168(h).",
   taxLine current "Disregard §168(h)(1)(C) and (3).",
   taxLine (current && x.specifiedIntangibleLease) "Treat the covered §197 or §167(f) property as tangible.",
   taxUnless (q.usage == .currentlyExempt) x.partnershipRuleOnly "Exclude property covered solely by §168(h)(6).",
   taxLine x.leased "Test §7701(e) partnership arrangements.",
   taxLine excepted "The lease meets all four §470(d) conditions.",
   taxLine (lease && r.supportOK) "Funds within limits throughout the term.",
   baseLine lease t.supportMaximumEver, taxLine lease "Include scheduled and expected set-asides.",
   taxLine lease "Include covered amounts for the lessor, lender or lessee.",
   taxLine lease "Trace defeasance, loans and related arrangements.",
   shareLine lease (t.basis*2000) 10000,
   shareLine (lease && x.higherSupportAuthorized) (t.supportAuthorizedBP*t.basis) 10000,
   shareLine (lease && fixed.isSome) (fixed.getD 0) 2,
   baseLine lease t.zeroAllowanceFunds ++ taxLine lease "Zero allowable for the specified arrangements.",
   baseLine lease (x.funds.lesseeLoansIncludingDeemed-x.funds.deemed467),
   baseLine lease x.funds.involvedLenderSupport,
   baseLine lease x.funds.noSeniorLenderClaim,
   baseLine lease x.funds.deemed467,
   taxLine (long && r.equityOK) "Equity and residual tests met.",
   shareLine long t.basis 5,
   baseLine long x.atRiskAtEntry, baseLine long t.maintainedEquity,
   baseLine long x.terminalMarket, baseLine long t.residualAfterRiskShift,
   taxLine (lease && !long) "Equity and residual tests waived.",
   taxLine (long && r.riskOK) "No disqualifying loss transfer.",
   taxLine (long && t.lesseeTakesLossOn25Decline) "Lessee bears some loss on a 25% decline.",
   taxLine (long && t.lesseeLossAtZeroBP > 5000) "Lessee bears over half at zero value.",
   taxLine (long && t.additionalRegulatoryDisqualifier) "Additional regulatory disqualification.",
   taxLine (lease && !long) "Loss-risk test waived.",
   taxLine (limitedOption && option) "Option price test required.",
   numbers limitedOption t.classLifeMonths, taxLine (lease && option) "Purchase option.",
   taxLine (limitedOption && option && r.optionOK) "Market value at exercise.",
   taxLine former "Former exempt use.",
   baseLine former (min q.carriedLoss (q.allocableIncome-q.expenseIncludingAllocatedInterest)),
   baseLine former held,
   taxLine former "Use changed.",
   taxLine (here && !current) "No exempt use in the current year.",
   taxLine former "Earlier exempt use.",
   baseLine (here && q.entireRecognizedUnrelatedSale) allowed ++
     taxLine (here && q.entireRecognizedUnrelatedSale) "Release subject to §469(g)-type disposal rules.",
   baseLine here allowed ++ taxLine here "Submit amount to §469 next.",
   taxLine denied "Deny §1031(a) and §1033(a).",
   taxLine (denied && x.exchange.any oldExemptLease) "Nonqualifying old lease.",
   taxLine (denied && x.exchange.any LeaseExchange.nonqualifyingExemptLeaseOnReplacement) "Nonqualifying replacement lease.",
   baseLine basis.isSome (basis.getD 0),
   baseLine basis.isSome ((x.exchange.map LeaseExchange.marketAtStart).getD 0),
   baseLine basis.isSome ((x.exchange.map LeaseExchange.withoutNonrecognitionBasis).getD 0),
   taxLine lease "Lease definitions.",
   taxLine lease "Aggregate §197(f)(9)(C)(i) related parties.",
   numbers lease t.durationMonths,
   taxLine lease "Include secured or economically similar lenders.",
   taxLine lease "Include arrangements similar to loans.",
   taxLine here "Use regulations to test property and interest.",
   taxLine lease "Aggregate property under one lease where allowed.",
   baseLine here x.allocatedInterest]

def caTenantRows (x : ExemptLetting) : List EstimateLine :=
  let matched := useExpense x
  [taxUnless true x.stateOverride "California corporations apply §470 before §469." ++
   baseLine (!x.stateOverride && matched.isSome) (matched.getD (0,0)).2 ++
   taxLine (!x.stateOverride && x.exchange.any barsExchange) "Exclude deferral under §§1031 and 1033."]

def exemptLetting (months : Nat) (fixed := false) : ExemptLetting :=
  ⟨Accounts.leaseCase months fixed,true,20240101,none,false,false,none,2000,
   ⟨100000,800,800,0,0⟩,false,100000,105000,5000,false,false⟩
def oldTransit : ExemptLetting :=
  { exemptLetting 61 with leaseOrAcquisitionDate := 20041004,transit := some ⟨true,20040312,20051231⟩ }

theorem conditions_survive_short_term :
    useExpense (exemptLetting 60) = some (82000,0) ∧
    useExpense (exemptLetting 61) = some (50000,32000) ∧
    useExpense (exemptLetting 60 true) = some (50000,32000) ∧
    useExpense {exemptLetting 60 with leased := false} = some (50000,32000) ∧
    useExpense oldTransit = some (82000,0) ∧
    useExpense {oldTransit with transit := some ⟨true,20040312,20060101⟩} = some (50000,32000) := by
  decide +kernel

theorem exchange_boundaries :
    barsExchange ⟨20041022,some 20040312,false,true,100,120⟩ = false ∧
    barsExchange ⟨20041023,some 20040312,false,true,100,120⟩ = true ∧
    exchangeLeaseBasis ⟨20041023,some 20040313,false,true,100,120⟩ = some 100 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
