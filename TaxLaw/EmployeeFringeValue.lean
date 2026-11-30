import TaxLaw.EmployeeCommuterCaps
import TaxLaw.MealsAndRequiredLodging
import TaxLaw.PayrollChoiceYear
import TaxLaw.EmployeeMedicalLimits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

inductive AirlineService132 where
  | catering | baggage | ticket | flight | airportRetail | authorized | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure CustomerFringe where
  inServingLine : Bool
  offeredOrdinarilyToNonemployees : Bool
  personallyUsed : Bool
  retiredOrDisabledInLine : Bool
  survivingSpouseInLine : Bool
  family : ParentLaw.FringeUse
  divorcedChild152e : Bool
  airTravelByParent : Bool
  equalTermsReasonableClass : Bool
  noSubstantialAdditionalCostIncludingForegoneRevenue : Bool
  anotherEmployer : Bool
  writtenReciprocalWithoutAdditionalCosts : Bool
  counterSalesUnderLeaseApparentStoreStaff : Bool
  airCargoAndPassengersSameService : Bool
  affiliatedAirline1504a : Bool
  predominantlyAirlineRelated : Bool
  directlyEngagedWithFreeTravelEntitlement : Bool
  work : AirlineService132
  customerPrice : Nat
  employeePrice : Nat
  representativeLineAllSales : Nat
  representativeLineAllCosts : Nat
  eligiblePersonalPropertyNoninvestment : Bool
  service : Bool
  deriving Repr, ToJson, FromJson

def airlineLine (x : CustomerFringe) :=
  x.affiliatedAirline1504a && x.predominantlyAirlineRelated && x.directlyEngagedWithFreeTravelEntitlement && x.work != .other

def uses132 (x : CustomerFringe) :=
  x.personallyUsed || ParentLaw.employeeUse x.family || (x.family.child152f1 && x.divorcedChild152e) ||
    (x.airTravelByParent && !x.survivingSpouseInLine)

structure Fringe132 where
  customer : CustomerFringe
  employee : Bool
  hce414q : Bool
  transport : CommuterMonth
  treatmentExpressElsewhere : Bool := false
  transportationItem : Bool := false
  nonEducationDeductible162or167 : Nat := 0
  educationAfter127Deductible162or167 : Nat := 0
  smallAndInfrequentAccountingImpracticable : Bool := false
  cafeteriaOnOrNearBusiness : Bool := false
  normalRevenueExcluding119 : Nat := 0
  meals119DirectCosts : Nat := 0
  directCosts : Nat := 0
  reimburse217NotDeductedBefore : Nat := 0
  activeMilitaryPCS : Bool := false
  intelligenceAssignmentRequiresMove : Bool := false
  fullTimeAutoSalesUsesDemoInArea : Bool := false
  primarilyForWork : Bool := false
  substantialUseRestrictions : Bool := false
  gymOnEmployerPremises : Bool := false
  operatedByEmployer : Bool := false
  substantiallyAllEmployeeOrFamilyUse : Bool := false
  adviceToEmployeeOrSpouse : Bool := false
  employerPlan219g5 : Bool := false
  equalTermsNormalInformationGroup : Bool := false
  payments1013AsOfARRA : Nat := 0
  applicablePropertyLimit : Nat := 0
  deriving Repr, ToJson, FromJson

def otherFringes132 (p : Fringe132) : List EstimateLine :=
  let x := p.customer
  let u := x.family
  let ordinary := !p.treatmentExpressElsewhere
  let nondisc := !p.hce414q || x.equalTermsReasonableClass
  let worker := p.employee || x.retiredOrDisabledInLine || x.survivingSpouseInLine
  let recipient := worker && uses132 x
  let price := x.customerPrice
  let value := price-x.employeePrice
  let basic := x.offeredOrdinarilyToNonemployees && recipient && ordinary && nondisc
  let affiliate := airlineLine x
  let same := x.inServingLine || affiliate || x.airCargoAndPassengersSameService
  let noExtra := basic && same && x.service && x.noSubstantialAdditionalCostIncludingForegoneRevenue &&
    (!x.anotherEmployer || x.writtenReciprocalWithoutAdditionalCosts)
  let discount := basic && !x.anotherEmployer && (x.inServingLine || x.counterSalesUnderLeaseApparentStoreStaff)
  let cost := baseLine noExtra value
  let sales := x.representativeLineAllSales
  let profit := sales-x.representativeLineAllCosts
  let goods := discount && !x.service && x.eligiblePersonalPropertyNoninvestment
  let property := fractionLine (goods && sales>0) (min (sales*value) (price*profit)) sales ++
    missingEstimate (goods && sales==0) "Representative line sales required."
  let service := fractionLine (discount && x.service) (min (5*value) price) 5
  let reduced := property ++ service
  let emp := p.employee && !p.transportationItem
  let demo := p.fullTimeAutoSalesUsesDemoInArea && p.primarilyForWork && p.substantialUseRestrictions
  let study := baseLine emp (min value p.educationAfter127Deductible162or167)
  let business := baseLine (emp && ordinary) (if demo then value else min value p.nonEducationDeductible162or167)
  let covered := p.meals119DirectCosts≤p.directCosts && p.normalRevenueExcluding119+p.meals119DirectCosts≥p.directCosts
  let meals := emp && p.cafeteriaOnOrNearBusiness && covered && nondisc
  let small := baseLine (meals || (emp && p.smallAndInfrequentAccountingImpracticable)) value
  let move := p.activeMilitaryPCS || (p.transport.year==2026 && p.intelligenceAssignmentRequiresMove)
  let moving := baseLine (p.employee && move && (commuterCap p.transport.year).isSome) p.reimburse217NotDeductedBefore
  let gym := p.gymOnEmployerPremises && p.operatedByEmployer && p.substantiallyAllEmployeeOrFamilyUse
  let advice := baseLine (ordinary && p.employee && p.adviceToEmployeeOrSpouse && p.employerPlan219g5 &&
    (!p.hce414q || p.equalTermsNormalInformationGroup)) value
  let home := baseLine ordinary (min p.payments1013AsOfARRA p.applicablePropertyLimit)
  let applied := fun k => metTest (x.work==k)
  let leased := metTest x.counterSalesUnderLeaseApparentStoreStaff
  let isChild := u.child152f1 && (u.dependent || x.divorcedChild152e || (u.bothParentsDeceased && u.age<25))
  -- Each route tests its own ceiling. Never add alternative
  -- exclusions for the same benefit.
  [taxLine (p.employee || worker || p.payments1013AsOfARRA>0) "Select applicable route once per benefit.",
   cost,reduced,business ++ study,small,knownDollars (excludedCommuting p.transport),moving,advice,home,
   cost,metTest (x.offeredOrdinarilyToNonemployees && same),metTest x.noSubstantialAdditionalCostIncludingForegoneRevenue,
   reduced,reduced,property,service,rateAtRow goods profit sales,baseLine goods profit,baseLine goods sales,
   rateAtRow goods profit sales,baseLine goods sales,baseLine goods x.representativeLineAllCosts,
   baseLine discount value,baseLine discount price,baseLine discount x.employeePrice,
   metTest (goods || (discount && x.service)),business ++ study,small,metTest (emp && p.smallAndInfrequentAccountingImpracticable),
   baseLine meals value,metTest p.cafeteriaOnOrNearBusiness,metTest covered,
   metTest nondisc ++ baseLine p.cafeteriaOnOrNearBusiness p.meals119DirectCosts] ++ transport132 p.transport ++
  [moving,baseLine p.employee p.reimburse217NotDeductedBefore,metTest move,
   metTest recipient,metTest worker,metTest x.retiredOrDisabledInLine,metTest x.survivingSpouseInLine,
   metTest (u.spouse || isChild),metTest isChild,metTest (u.child152f1 && u.dependent),
   metTest (u.child152f1 && u.bothParentsDeceased && u.age<25),metTest x.divorcedChild152e,
   metTest (x.airTravelByParent && !x.survivingSpouseInLine),
   metTest (noExtra && x.anotherEmployer),metTest x.writtenReciprocalWithoutAdditionalCosts,
   metTest (x.writtenReciprocalWithoutAdditionalCosts && x.noSubstantialAdditionalCostIncludingForegoneRevenue),
   metTest nondisc,leased,leased,leased,leased,baseLine (demo && ordinary && emp) value,
   metTest demo,metTest p.primarilyForWork,metTest p.substantialUseRestrictions,
   baseLine (ordinary && p.employee && gym) value,metTest gym,metTest p.gymOnEmployerPremises,metTest p.operatedByEmployer,
   metTest p.substantiallyAllEmployeeOrFamilyUse,metTest affiliate,metTest x.affiliatedAirline1504a,
   metTest x.directlyEngagedWithFreeTravelEntitlement,taxLine affiliate "Same line for free air service.",
   metTest x.predominantlyAirlineRelated,metTest (x.work != .other),
   applied .catering,applied .baggage,applied .ticket,applied .flight,applied .airportRetail,applied .authorized,
   metTest x.affiliatedAirline1504a,metTest p.hce414q,metTest x.airCargoAndPassengersSameService,study,
   metTest x.offeredOrdinarilyToNonemployees,taxLine (!ordinary) "Coordinate express treatment. Preserve (e) and (g).",
   advice,metTest (!p.hce414q || p.equalTermsNormalInformationGroup),metTest p.employerPlan219g5,
   home,baseLine ordinary p.payments1013AsOfARRA,home,taxLine true "Implementing regulations authorized."]

def employeeBenefits132 : Fringe132 :=
  {customer := ⟨true,true,true,false,false,⟨false,false,false,false,27⟩,false,false,true,true,false,
       false,false,false,false,false,false,.other,100,60,9700,6200,true,false⟩,
   employee:=true, hce414q:=false, transport:=monthWithRide 2026 80}

set_option maxRecDepth 14000 in
theorem benefit_routes_and_caps (x : Fringe132) : (otherFringes132 x).length=114 := rfl

end TaxLaw.IncomeDeductionsLaw
