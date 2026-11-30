import TaxLaw.WorkOpportunityReading

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def zoneRows (x : PaidWorker) : CreditRows :=
  let known := (employeeCents x).isSome
  let z := x.zone
  let w := zoneWorker x
  let farm := z.bind (·.farm)
  let total := wagesOn5884 x
  let earned := wagesOn8844 x
  let present := z.isSome
  let short := z.any (·.qualifyingEmploymentDays < 90)
  let fail90 := short && !w.any Elections.exception90
  let onFarm := farm.isSome
  [[fractional known earned 5, requireReview (!known) "Check overlapping wages, service periods, §51 certification and related parties"],
   [rateWhen true 2000],
   [money (known && present) earned, note present "Count services performed while a qualifying zone employee"],
   [money present 15000, note present "Calendar-year cap for each employee"],
   [money (known && present) ((z.map (·.overlap)).getD 0), note present "Remove overlapping Form 5884 pay"],
   [money (known && present) (15000-total), note present "Subtract all wages used on Form 5884 in that calendar year, including nonzone pay"],
   [note true "Test each employment period"],
   [note (z.any (·.sameZoneWorkAndAbode)) "Qualifying service and residence period, subject to exclusions"],
   [note present "Substantially all services for this employer in its trade or business inside an active zone"],
   [note present "Principal place of abode in the same active zone during those services"],
   [money (w.any (·.excluded51RelatedOrOwnerOrFacility) || fail90 || farm.any Elections.largeFarm) 0],
   [money (z.any (·.relatedOrDependent)) 0],
   [money (z.any (·.owner416)) 0, note present "Apply the §416(i)(1)(B) 5-percent owner definition"],
   [money fail90 0],
   [money (z.any (·.prohibitedFacility)) 0, note present "Exclude §144(c)(6)(B) facilities"],
   [note onFarm "Principal activity farming under §2032A(e)(5)(A) or (B), using closing assets"],
   [money onFarm ((farm.map fun a => max a.unadjusted a.fairMarket).getD 0)],
   [money onFarm ((farm.map (·.leased)).getD 0)],
   [money (farm.any Elections.largeFarm) 0, note onFarm "Exclude only if the two values together exceed $500,000"],
   [note (short && w.any Elections.exception90) "Exception to the 90-day rule"],
   [note (short && z.any (fun a => a.disabilityTermination && !a.recoveredAndNoOffer))
       "Disabled before day 90 without a recovery followed by failure to offer reemployment in the period"],
   [note (short && z.any (·.misconductFoundByState)) "State unemployment law determination of termination for misconduct"],
   [countWhen present ((z.map (·.qualifyingEmploymentDays)).getD 0)],
   [note (z.any (·.priorEmployment == .continues381a)) "Continuous employment by the §381(a) acquiring corporation"],
   [note (z.any (·.priorEmployment == .sameBusinessRetainedSubstantialInterest)) "Mere change of form with continued employment and retained substantial interest"]]

def zoneRules (x : CrewYear) : CreditRows :=
  let w := x.people.filterMap zoneWorker
  let result := annualWorkCredits x
  let known := result.isSome
  let integrated := x.share.any (fun s => integratedPayroll s.group == some true)
  [[note true "Apply these wage rules to the empowerment-zone credit"],
   [money known (w.map Elections.Worker.zoneWagesIncluding51).sum, note true "Start with §51 wages"],
   [money known (w.map Elections.zonePay).sum, note true "Include education and training additions before the employee cap"],
   [money known (w.map Elections.Worker.unrelated127Education).sum],
   [money known (w.map Elections.Worker.under19EmployerLocalProgram).sum,
    note true "Under age 19 and employer program operated in conjunction with local education officials"],
   [note true "§127 recipients must be unrelated under §267(b) and §707(b)(1) with 10% substitutions and outside §52 common control"],
   [note true "Compute one employer's annual wages"],
   [note integrated "Combine employers identified by §52(a) or (b)",
    requireReview (!known) "Verify taxable status, employer group, unique workers, wage and share allocations"],
   [money known ((result.map Prod.snd).getD 0), note integrated "Allocate on credit-producing wages"],
   [note true "Apply similar successor and third-party service, exempt, fiduciary and special allocation rules under §§51(k),52(c)–(e)"]]

inductive OpportunityIssue where
  | serviceClass (q : HireClaim)
  | commonPay (s : PayrollShare)
  | qualifiedResident (x : PaidWorker)
  | employersOfResidents (q : CrewYear)
  deriving Repr, ToJson, FromJson

def opportunityPlan : OpportunityIssue → Plan CreditEffect
  | .serviceClass q => ⟨"US:51",certifiedPay q⟩
  | .commonPay s => ⟨"US:52",controlledPayroll s⟩
  | .qualifiedResident x => ⟨"US:1396",zoneRows x⟩
  | .employersOfResidents x => ⟨"US:1397",zoneRules x⟩

abbrev staffingClaimsRule := readPlan opportunityPlan
theorem staffingClaims_cases (k : String) (x : OpportunityIssue) (v : Judgments CreditEffect) :
    resolve (staffingClaimsRule k) x = some v ↔ permits (staffingClaimsRule k) x v :=
  prescribed_effect _ _ _

def screenedHire (hours lag : Nat) : HireClaim :=
  ⟨StateCreditLaw.opportunity hours lag,none⟩

end TaxLaw.BusinessCreditsLaw
