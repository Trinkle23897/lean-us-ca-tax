import TaxLaw.HighYieldIssueDiscount
import TaxLaw.LoansOnHomeAndCar
import TaxLaw.InterestBeforeCapitalization

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure CrisisYears163 where
  year : Nat
  partnership : Bool
  elected30 : Bool
  first2020 : Bool
  partnerElectedOut : Bool
  excessFrom2019 : Nat
  use2019ATI : Bool
  positive2019ATI : Nat
  monthsInReturn : Nat
  deriving Repr, ToJson, FromJson

def specialPeriods163 (p : CrisisYears163) (x : Interest.Activity) : List EstimateLine :=
  let year := p.year==2019 || p.year==2020
  let stay := p.year==2019 && p.partnership
  let half := p.year==2020 && p.first2020 && !p.partnerElectedOut
  let ati := fractionLine (p.year==2020 && p.use2019ATI && 0<p.monthsInReturn && p.monthsInReturn≤12)
       (p.positive2019ATI*p.monthsInReturn) 12
  [rateAtRow year (if p.elected30 || stay then 3 else 5) 10,metTest (year && p.partnership),rateAtRow stay 3 10,
   metTest half,fractionLine half p.excessFrom2019 2,fractionLine half p.excessFrom2019 2,
   taxLine (year && !stay && p.elected30) "Revocation requires consent.",ati,ati,
   taxLine (x== .real469c7 true) "ADS for designated property.",taxLine (x== .farm263AOrCooperative true) "Apply ADS rule."]

structure CharacterOfInterest where
  personal : InvestmentAndPersonal163
  discount : DiscountPeriod
  homeAndCars : Finance163
  trade : BusinessDebtYear
  partner : PartnershipInterest
  earlier : CrisisYears163
  deriving Repr, ToJson, FromJson

def debtClauses163 (x : CharacterOfInterest) :=
  interestPersonal163 x.personal ++ issuerOID x.discount ++ registrationRows163 x.personal ++
    housingItems163 x.homeAndCars ++ testedYieldRows x.discount ++ interestAllocations x.trade x.partner ++
    computation163j x.trade ++ specialPeriods163 x.earlier x.trade.taxpayer.activity ++ equityBackedDebt x.personal

def classifiedInterest : CharacterOfInterest :=
  ⟨margin163,testedOID,carWithHome 100001,capitalYear 2026,⟨19000,0,2400,true,0,5600,500,true⟩,
     ⟨2020,false,false,true,false,3500,true,150000,6⟩⟩

set_option maxRecDepth 30000 in
theorem interest_positions (x : CharacterOfInterest) : (debtClauses163 x).length=288 := rfl

end TaxLaw.IncomeDeductionsLaw
