import TaxLaw.PrioritiesOnDischarge

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw Cancellation

structure DischargeLedgers where
  current : DischargeBasis108
  settlement : DischargedValue
  acquisition : TransferDebts
  shares : Creditor
  earlier : Timing
  discount : Discount108
  partner : PartnerDebt
  purchaseByRelatedPerson : Bool
  deriving Repr, ToJson, FromJson

def transactions108 (x : DischargeLedgers) : List EstimateLine :=
  let b := debtByClass x.current
  let z := currentDischarge x.current
  let t := x.settlement
  let due := (paidByLaw t.paid).map (·.deemedPaid)
  let kind : Nat := match t.paid with
     | .corporateShareholderCapital _ => 1 | .corporateShares _ => 2 | .partnershipCapitalOrProfits _ => 3
     | .newInstrument1273or1274 _ => 4 | .newInstrument1273b4 .. => 5 | .cash _ => 0
  let paid := fun k => baseLine (due.isSome && k) (due.getD 0)
  let a := x.acquisition
  let seller := match b.purpose with | .purchaseMoneySellerReduction => true | _ => false
  let reducePrice := seller && !court b && insolvency b==0 && z.isSome && b.cancellation>b.deductibleIfPaid
  let c := x.shares
  let r := creditorTreatment c
  let property := r.any (·.deemed1245)
  let stock := metTest c.claimSatisfiedWithStockOfDebtorSuccessorOr368Controller
  let adjust := baseLine property
  [knownDollars (z.map (·.taxable)),taxLine (insolvency b>0) "Use only statutory insolvency relief.",
   baseLine z.isSome b.deductibleIfPaid,knownDollars ((canceledValue t).map Prod.fst),
   taxLine (reacquired a) "Treat as reacquisition by debtor. Adjust subsequent treatment.",
   metTest a.buyer.related267bOr707b1WithModifiedFamily,metTest a.buyer.commonEmployer414bOrC,
   metTest reducePrice,metTest seller,metTest (seller && !court b && insolvency b==0),
   taxLine (seller && court b) "Price adjustment barred.",taxLine (seller && insolvency b>0) "Price adjustment barred.",
   metTest (seller && b.cancellation>b.deductibleIfPaid),baseLine reducePrice (b.cancellation-b.deductibleIfPaid),
   paid (kind==1),taxLine (kind==1) "Do not apply §118.",paid (kind==1),
   stock,taxLine property "§1245 property.",adjust (c.allowedBadDebt166aOrB+c.allowedOrdinaryExchangeLoss),
   adjust c.allowedBadDebt166aOrB,adjust c.allowedOrdinaryExchangeLoss,knownDollars (r.map (·.depreciationAllowed)),
   taxLine (r.any (·.rule1245b3)) "Apply §1245(b)(3).",adjust c.includedOnExchange,signedLine property c.applicableCashBasisAdjustment,
   stock,stock,missingEstimate r.isNone "Apply partnership regulations.",
   paid (kind==2 || kind==3),paid (kind==2),paid (kind==3),
   paid (kind==2 || kind==3) ++ taxLine (kind==3) "Allocate to partners before discharge.",
   taxLine (z.any (·.taxable>0)) "Ignore COD for REIT gross income tests.",
   paid (kind≥4),paid (kind==5)]

def specificLoans108 (p : DischargeBasis108) : List EstimateLine :=
  let b := debtByClass p
  let t := {p.tuition with year:=b.year}
  let student := match b.purpose with | .student _ => !b.cCorporation | _ => false
  let l := t.loan
  let make := fun k => metTest (student && l.maker==k)
  let pay := fun k => baseLine (student && k) (b.cancellation-b.deductibleIfPaid)
  let good := periodException false t == some true
  let device := fun k => pay (good && k)
  let hospital := metTest l.hospitalTransferAndDeemedPublicEmployees
  let farm? := match b.purpose with | .farming f => some f | _ => none
  let f := farm?.getD cropDebt
  let farm := farm?.isSome && f.qualifiedPersonDirectFarmDebt
  let share := farm && f.lastThreeFarm≤f.lastThreeGross && f.lastThreeGross>0 && 2*f.lastThreeFarm≥f.lastThreeGross
  let limit := baseLine share (farmRoom false f)
  let attributes := baseLine share (farmLimit false f.afterInsolvency 0)
  let mortgage := mortgageIn108 p
  let home := (currentDischarge p).bind fun a => mortgage.map (fun m => min m.basisRetainedHome a.qualifiedHome)
  [pay (employment t).1,metTest (student108 l),make .usInstrument,make .stateTerritoryDistrictOrSubdivision,
   make .publicBenefitEntity,metTest l.taxExempt501c3,hospital,hospital,make .school170,
   metTest (l.fundingAgreement== .government || l.fundingAgreement== .publicBenefit108),
   metTest (needed l),metTest (refinancing l),
   taxLine (student && t.serviceForDisqualifyingOrganizationF3) "Service disqualification.",pay (employment t).2,
   device true ++ pay (specialDischarge t),
   device (t.ground== .HEA437orParallel),device (t.ground== .HEA464c1F),device (t.ground== .death || t.ground== .totalPermanent),
   metTest (student108 l || l.privateEducationLoan140),metTest (student108 l),metTest l.privateEducationLoan140,
   taxLine (student && b.year≥2026 && !t.qualifyingSSNProvided) "§108(f)(5) disallowed.",metTest t.qualifyingSSNProvided,
   metTest farm,metTest farm,metTest share,metTest farm,rateAtRow farm f.lastThreeFarm f.lastThreeGross,
   limit,attributes,baseLine share f.nextYearQualifiedBasis,attributes,baseLine share f.nextYearQualifiedBasis,
   taxLine share "After insolvency attribute reductions.",knownDollars home,
   baseLine mortgage.isSome (if b.separate then 375000 else 750000),
   taxLine (mortgage.any (fun m => !m.home121AndFinancialReason)) "Fails residence or financial-reason test.",
   knownDollars ((currentDischarge p).map (·.qualifiedHome)),taxLine mortgage.isSome "Apply §121 definition."]

def buybackTerms108 (x : DischargeLedgers) : List EstimateLine :=
  let t := x.earlier
  let b := t.election
  let s := eligibleRebuy false b
  let z := payouts t
  let (_,income,deduction) := z.getD (0,0,0)
  let dollars := fractionLine z.isSome income 5
  let d := {x.discount with election:=b}
  let w := deferOID d
  let defer := fractionAtRow w.isSome (w.getD (0,1))
  let elected := metTest s.isSome
  let company := x.current.debt.cCorporation
  let transfer := t.event== .saleExchangeOrRedemptionOfInterest
  let u := liability x.partner
  let regs := taxLine s.isSome "Treasury may prescribe implementing rules."
  [dollars,numbers (s.isSome && b.year==2009) 2014,numbers (s.isSome && b.year==2010) 2014,
   defer,defer,metTest (w.isSome && d.deductionOtherwiseAllowedAccruingYear<2014),
   baseLine w.isSome d.relevantIncome,fractionLine z.isSome deduction 5,baseLine w.isSome d.earlierPrePeriodDiscount,
   rateAtRow w.isSome d.usedForReacquisitionDirectlyOrIndirectly d.totalProceeds,
   elected,metTest b.debtInstrumentIssuedByCCorporationOrForBusiness,metTest (company && s.isSome),
   metTest (!company && s.isSome),metTest b.debtInstrumentIssuedByCCorporationOrForBusiness,elected,elected,
   metTest (s.isSome && !x.purchaseByRelatedPerson),metTest (s.isSome && x.purchaseByRelatedPerson),metTest (b.acquired != .no),
   elected,metTest b.debtorOrRelated108e4,metTest b.statementCorrectReturnAndTaxpayerIncludingPassThruEntity,
   metTest b.identifiesInstrumentAndDeferredAmount,baseLine s.isSome t.electedIncome,
   taxLine s.isSome "Irrevocable.",metTest b.statementCorrectReturnAndTaxpayerIncludingPassThruEntity,
   taxLine s.isSome "Do not also use (a)(1)(A)–(D).",
   fractionLine (z.isSome && t.event != .other && !transfer && t.year==t.effectiveEventYear) income 5,
   fractionLine (z.isSome && transfer && t.year==t.effectiveEventYear) income 5,
   knownDollars (u.map Prod.fst) ++ knownDollars (u.map (·.2.1)) ++ knownDollars (u.map (·.2.2)),
   regs,regs,regs,regs]

def cancellationRows108 (x : DischargeLedgers) :=
  taxableOrReduced x.current ++ businessAsset108 x.current ++ transactions108 x ++
    specificLoans108 x.current ++ buybackTerms108 x

def forgiven108 : DischargeLedgers :=
  ⟨yearForgiven 2026,⟨.corporateShares 15000,22000,0,1000,true⟩,⟨⟨false,false⟩,⟨false,true⟩,true⟩,
    writeOff,ceased 2016,partialOID,⟨true,1200,2300,5500,400,500⟩,true⟩

set_option maxRecDepth 20000 in
theorem discharge_positions (x : DischargeLedgers) : (cancellationRows108 x).length=169 := rfl

end TaxLaw.IncomeDeductionsLaw
