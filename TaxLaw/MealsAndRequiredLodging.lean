import TaxLaw.CampusValuation
import TaxLaw.ExemptionComponents

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw

structure MealsOrHome where
  meal : EmployerMeal
  home : RequiredHome
  campus : CampusHousing
  deriving Repr, ToJson, FromJson

def employerBenefits119 (x : MealsOrHome) : List EstimateLine :=
  let m := x.meal
  let p := provided m
  let h := x.home
  let meal := knownDollars (p.map Prod.fst)
  let charge := knownDollars (p.map Prod.snd)
  let house := baseLine h.coveredFamilyAndEmployer (occupied h)
  let majority := p.isSome && m.onPremises && 2*m.qualifyingRecipients>m.allEmployeeRecipients
  let all := h.privateEnclave && h.normalEmployees≥10
  let camp := h.foreignCamp && all && h.coveredFamilyAndEmployer && h.convenient &&
    h.remoteNoSatisfactoryOpenMarketHousing && h.asNearAsPracticable
  let c := x.campus
  let r := campusExclusion c
  let data := decide (Furnished c)
  let chosen := !c.alreadyWithin119a && data && r.isSome
  let rents := c.comparableRentsFromNonstudentsNonemployees
  let n := rents.length
  let limit := min (c.appraisedValue*n) (rents.sum*20)
  let school := c.school170iiOrStateEntityOfPublicSchools
  let teaching := c.hospital170iii && c.gmePayments1886InStartCalendarYear && c.principalOwnFacultyMedicalTeachingAndResearch
  [meal ++ house,meal,house,meal ++ house,
   taxLine m.contractOrStateLawCallsCompensation "Contract or local designation not determinative.",
   taxLine (m.mayDecline || m.fixedCharge>0) "Ignore optionality and charge for convenience.",
   charge,metTest m.requiredPeriodicEvenIfDeclined,metTest (m.employerOrOnBehalf && (m.independentlyConvenient || majority)),
   charge,charge,taxLine m.requiredPeriodicEvenIfDeclined "Stated or separate compensation.",metTest m.requiredPeriodicEvenIfDeclined,
   taxLine majority "On-premises meals for employees meet convenience test.",
   taxLine camp "Deemed employer premises.",metTest camp,
   metTest (h.convenient && h.remoteNoSatisfactoryOpenMarketHousing),metTest h.asNearAsPracticable,metTest all,
   fractionAtRow chosen (r.getD (0,1)) ++ missingEstimate r.isNone "Need a suitable valuation and comparable rents.",
   fractionLine chosen (limit-20*n*c.employeeRent) (20*n),fractionLine chosen limit (20*n),
   fractionLine chosen c.appraisedValue 20,fractionLine chosen rents.sum n,baseLine chosen c.employeeRent,
   metTest (c.valuedAtCloseOfStartingCalendarYear || c.termAtMostYearAndValuedInRentalStartYear),metTest data,
   metTest c.campusOrNearby,metTest c.residenceByInstitutionForEmployeeOrFamily,
   metTest data,metTest (school || teaching),metTest school,metTest teaching,metTest teaching,metTest c.hospital170iii,
   metTest c.gmePayments1886InStartCalendarYear,metTest c.principalOwnFacultyMedicalTeachingAndResearch]

theorem count_enclave :
    occupied (campSite 9)=0 ∧ occupied (campSite 10)=24500 := by decide

end TaxLaw.IncomeDeductionsLaw
