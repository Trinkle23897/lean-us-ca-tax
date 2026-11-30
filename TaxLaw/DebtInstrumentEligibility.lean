import TaxLaw.ExemptionComponents
import TaxLaw.InterestInstruments
import TaxLaw.InvestmentDebt

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Interest
deriving instance Repr, ToJson, FromJson for Interest.Use, Interest.Installment, Interest.Registration, Interest.EquityPayment

structure InvestmentAndPersonal163 where
  use : Use
  corporation : Bool
  paid : Nat
  contract : Installment
  redeemablePeriodic : Bool
  redemption : Nat
  portfolio469 : Bool
  business : Bool
  passive : Bool
  materialParticipation : Bool
  shortSaleProperty : Nat
  income : Interest.Portfolio
  expiring : Interest.Election
  broughtForward : Nat
  registration : Interest.Registration
  mortgageCreditIgnoring26 : Nat
  convertible : EquityPayment
  byEquityValue : Bool
  basis : Nat
  extended6166 : Bool
  reportableUndisclosed6662A : Bool
  deriving Repr, ToJson, FromJson

def interestPersonal163 (x : InvestmentAndPersonal163) : List EstimateLine :=
  let charge := x.contract
  let fraction := impute charge
  let implied := fractionLine fraction.isSome (fraction.getD 0) 200
  let home := x.use== .residence
  let p := x.income
  let property := Interest.property x.portfolio469 x.business x.passive x.materialParticipation
  let investment := x.use== .investment && property
  let interest := forInvestment (!x.corporation) investment home x.passive x.paid x.shortSaleProperty
  let e := x.expiring
  let v := applyLimit p e interest x.broughtForward
  let ok := !x.corporation && validElection p e
  let value := baseLine ok
  let net := value v.adjustedNet
  let excess := p.netGain-capital p
  let gross := p.grossExcludingGain-p.qualifiedDividends+excess+e.total
  let asset := metTest property
  [baseLine true (ordinaryInterest x.corporation x.use x.paid) ++ taxLine true "Before specific limitations.",
   implied,metTest charge.contractInInstallments,metTest (charge.carryingChargesSeparate && !charge.ascertainableInterestCharge),
   implied,baseLine fraction.isSome charge.annualCharges,
   baseLine x.redeemablePeriodic (groundRent true true x.paid x.redemption),
   value v.allowed,value v.next,value interest,value interest,
   taxLine (home || x.passive) "Outside investment interest.",metTest home,metTest x.passive,
   baseLine (ok && investment && !x.passive) x.shortSaleProperty,net,net,value gross,value p.allowedNonInterestExpenses,
   value gross,value (p.grossExcludingGain-p.qualifiedDividends),value excess,value p.netGain,
   value (capital p),value e.gains,value e.dividends,value p.allowedNonInterestExpenses,
   taxLine ok "Omit items accounted for under §469.",
   asset,asset,metTest x.portfolio469,metTest x.business,metTest (x.business && !x.passive),
   metTest (x.business && !x.materialParticipation),taxLine property "Property income treated as investment income.",
   taxLine x.business "Apply §469(h) tests."]

def registrationRows163 (x : InvestmentAndPersonal163) : List EstimateLine :=
  let u := x.registration
  let required := metTest (needsRegistration u)
  let override := metTest u.avoidanceTypeIssuedAfterRule
  let use := fun k => metTest (!x.corporation && x.use==k)
  [taxLine (formBar u) "Deny interest.",required,required,metTest u.naturalPersonIssuer,metTest (!u.publicType),
   metTest (!u.overOneYearAtIssue),override,override,override,metTest u.registeredIncludingBookEntry,
   baseLine (x.use== .residence) (reduceForCertificate x.paid x.mortgageCreditIgnoring26),
   baseLine (!x.corporation) (ordinaryInterest false x.use x.paid),metTest (x.use== .employee || x.use== .privateUse),
   use .activeNonemployee,use .investment,use .passive,use .residence,use .estate6163,use .student221]

def equityBackedDebt (p : InvestmentAndPersonal163) : List EstimateLine :=
  let e := p.convertible
  let (ded,basis) := equityInterest e p.paid p.basis
  let fixed := e.substantialConversionOrValueReferenceMandatoryOrIssuerOption
  [taxLine p.extended6166 "Interest during §6166 extension disallowed.",baseLine true ded,
   metTest (equityBar e),metTest (equityBar e),metTest (fixed && !p.byEquityValue),metTest (fixed && p.byEquityValue),
   metTest e.reasonablyExpectedEquivalentArrangement,metTest e.substantialHolderOptionCertain,
   baseLine (equityBar e && !e.issuerOrRelatedShares) basis,
   metTest (!e.issuerOrRelatedShares && e.dealerOrRelatedIssuesOnDealerInventory),
   taxLine e.corporateObligation "§§267(b),707(b).",taxLine e.corporateObligation "Treasury regulations.",
   taxLine p.reportableUndisclosed6662A "Disallow related §6601 interest.",
   taxLine true "Insurance under §264.",taxLine true "Exempt interest under §265(a)(2).",
   taxLine true "Carrying charges under §266.",taxLine true "Related parties under §267.",
   taxLine p.redeemablePeriodic "Ground rents under §1055."]

def margin163 : InvestmentAndPersonal163 :=
  ⟨.investment,false,6000,⟨true,true,true,false,[18000,12000,6000],600⟩,false,0,true,false,false,false,400,
    ⟨4200,3000,13000,12000,200⟩,⟨4000,0⟩,1200,⟨false,true,true,false,true⟩,0,
    ⟨true,false,true,true,false,false,false⟩,true,15000,false,false⟩

theorem carry_explicit_investment :
    let p := margin163
    let t := applyLimit p.income p.expiring (p.paid+p.shortSaleProperty) p.broughtForward
    t.allowed=6000 ∧ t.next=1600 := by decide

end TaxLaw.IncomeDeductionsLaw
