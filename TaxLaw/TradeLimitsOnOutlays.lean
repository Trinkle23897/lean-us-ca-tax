import TaxLaw.ControlledGroupPay
import TaxLaw.HealthAndEstateClaims

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive NYReimbursement where
  | commercial | hmo | article43
  deriving DecidableEq, Repr, ToJson, FromJson

structure OutlayLimits where
  payment : Outlay162
  health : PolicyLedger
  listed : CoveredExecutive
  special : SpecialRemuneration
  bank : AnnualTaxLaw.Assessment
  nyRequiredEmployerGroupPlan : Bool := false
  plan : NYReimbursement := .commercial
  meetsPrescribedNYRate : Bool := true
  affectedEmployerPayments : Nat := 0
  ruralUSPSCarrier : Bool := false
  original1991OrSupersedingContract : Bool := false
  reimbursement : Nat := 0
  originalAllowance : Nat := 0
  colaIncreaseSince1990 : Nat := 0
  vehicleExpenses : Nat := 0
  expandedAffiliationVerified : Bool := true
  controlled954NoncorporateMember : Bool := false
  deriving Repr, ToJson, FromJson

def specialOutlays162 (x : OutlayLimits) : List EstimateLine :=
  let ny := x.nyRequiredEmployerGroupPlan
  let plan := fun k => metTest (ny && x.meetsPrescribedNYRate && x.plan==k)
  let limit := x.originalAllowance+x.colaIncreaseSince1990
  let allowed := x.ruralUSPSCarrier && x.original1991OrSupersedingContract && x.reimbursement≤limit
  let postal := baseLine allowed
  let p := x.payment
  let bar := fun b => taxLine b "Disallowed."
  let bank := x.bank
  let k := (AnnualTaxLaw.fdicAssessment false bank).over10bnCappedAt40bn
  let ok := bank.is1817bPremium && x.expandedAffiliationVerified
  let assets := baseLine ok bank.consolidatedAtClose
  let group := metTest x.expandedAffiliationVerified
  [baseLine (ny && !x.meetsPrescribedNYRate) x.affectedEmployerPayments,
   plan .commercial,plan .hmo,plan .article43,taxLine (!ny) "NY restriction inapplicable.",metTest ny,
   metTest allowed,postal x.reimbursement,taxLine allowed "Treat under §62(a)(2)(A). Disregard §62(c).",
   postal (x.vehicleExpenses-x.reimbursement) ++ taxLine allowed "Subject to §67.",
   postal limit,postal x.originalAllowance,postal x.colaIncreaseSince1990,
   taxLine p.reservistAwayInService "Away from home.",
   bar (p.harassmentOrAbuseNDASettlement || p.relatedAttorneyFeesOfPayor),
   bar p.harassmentOrAbuseNDASettlement,bar p.relatedAttorneyFeesOfPayor,
   fractionLine ok (k*bank.amount) 40000000000,metTest (ok && bank.consolidatedAtClose≤10000000000),
   rateAtRow ok k 40000000000,baseLine ok (bank.consolidatedAtClose-10000000000),
   assets,baseLine ok 10000000000,baseLine ok 40000000000,baseLine ok bank.amount,assets,
   group,group,taxLine ok "More than 50 percent under §1504(a).",taxLine ok "Disregard §1504(b)(2),(3).",
   metTest x.controlled954NoncorporateMember,taxLine true "Subdivision under §1237.",
   taxLine true "Transfers under §1253.",taxLine true "Coordinate benefit plans.",
   taxLine true "Funded welfare under §419.",taxLine true "Deferred benefits under §404."]

def tradeCosts (x : OutlayLimits) :=
  ordinary162 x.payment ++ payments162 x.payment ++ premiums162 x.health ++ publicPayRows x.listed ++
    specialPayRows x.special ++ groupPayRows x.listed ++ specialOutlays162 x

def annualCosts162 : OutlayLimits :=
  {payment:=inHouse 2000,health:=splitPremium 2026,listed:=sharedPay 750000,
   special:=⟨true,2016,2026,true,350000,50000,125000,40000,0,false,false,0,false,false,false,true,800000,200000,true,true⟩,
   bank:=AnnualTaxLaw.bankPayment 30000000000}

set_option maxRecDepth 18000 in
theorem outlays_check196 (x : OutlayLimits) : (tradeCosts x).length=196 := rfl

end TaxLaw.IncomeDeductionsLaw
