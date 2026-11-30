import TaxLaw.DistrictShift
import TaxLaw.EducationRevenueRecipients
import TaxLaw.QualificationThroughCoverage

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

def residentsForSchools (x : Nat × Nat × Nat) (next : Bool) :=
  if next then x.2.1*78 + x.2.2*99 else x.2.1*192 + x.2.2*165

def headTaxTransfer92 (x : Nat × Nat × Nat) : List Finding :=
  let active := x.1 == 1992
  [instructionIf active "Modify section 96.1 for first fiscal year.",
   centsIf active (192*x.2.1) ++ centsIf active (165*x.2.2),
   centsIf active (residentsForSchools x false) ++ instructionIf active "Deposit reductions into ERAF.",
   centsIf (x.1 == 1993) (residentsForSchools x false) ++
     instructionIf (x.1 == 1993) "Subtract 1992 initial reductions from ERAF prior-year base.",
   instructionIf true "Use section 11005 population including cities and consolidated counties."]

def headTaxTransfer93 (x : Nat × Nat × Nat) : List Finding :=
  let active := x.1 == 1993
  [instructionIf active "Apply after prior section 97.2 adjustments.",
   centsIf active (78*x.2.1) ++ centsIf active (99*x.2.2),
   centsIf active (residentsForSchools x true) ++ instructionIf active "Deposit reductions into ERAF.",
   instructionIf true "Use section 11005 population including cities and consolidated counties."]

def firstCountyShiftTable : List (String × Nat) :=
  [("Alameda",27323576),("Alpine",5169),("Amador",286131),
   ("Butte",846452),("Calaveras",507526),("Colusa",186438),
   ("Contra Costa",12504318),("Del Norte",46523),("El Dorado",1544590),
   ("Fresno",5387570),("Glenn",378055),("Humboldt",1084968),
   ("Imperial",998222),("Inyo",366402),("Kern",6907282),
   ("Kings",1303774),("Lake",998222),("Lassen",93045),
   ("Los Angeles",244178806),("Madera",809194),("Marin",3902258),
   ("Mariposa",40136),("Mendocino",1004112),("Merced",2445709),
   ("Modoc",134650),("Mono",319793),("Monterey",2519507),
   ("Napa",1362036),("Nevada",762585),("Orange",9900654),
   ("Placer",1991265),("Plumas",71076),("Riverside",7575353),
   ("Sacramento",15323634),("San Benito",198090),("San Bernardino",14467099),
   ("San Diego",17687776),("San Francisco",53266991),("San Joaquin",8574869),
   ("San Luis Obispo",2547990),("San Mateo",7979302),("Santa Barbara",4411812),
   ("Santa Clara",20103706),("Santa Cruz",1416413),("Shasta",1096468),
   ("Sierra",97103),("Siskiyou",467390),("Solano",5378048),
   ("Sonoma",5455911),("Stanislaus",2242129),("Sutter",831204),
   ("Tehama",450559),("Trinity",50399),("Tulare",4228525),
   ("Tuolumne",740574),("Ventura",9412547),("Yolo",1860499),
   ("Yuba",842857)]

structure DisasterShift where
  certifiedFederalEvent : Option Date
  emergencyDirectorCertifiedCity : Bool
  population : Nat
  populationOfDeclaredGroup : Nat
  citiesSubstantiallyDamaged : Nat
  allCities : Nat
  countyPopulationInDamagedAreas : Nat
  countyDamageCertified : Bool
  deriving Repr, ToJson, FromJson

def reliefAtDisaster (q : DisasterShift) (county : Bool) :=
  let within := q.certifiedFederalEvent.any (fun d => d.valid && 19891001 <= d.stamp && d.stamp <= 19940930)
  let meets := if county then q.countyDamageCertified &&
    ((q.allCities > 0 && 5*q.citiesSubstantiallyDamaged >= q.allCities) ||
     (q.population > 0 && 5*q.countyPopulationInDamagedAreas >= q.population))
    else q.emergencyDirectorCertifiedCity
  within && meets

-- An exact reduction and its matching 1997 restoration, in dollars.
def afterDisaster (q : DisasterShift) (county : Bool) (n d : Nat) :
    Option (Nat × Nat × Nat) := do
  if !reliefAtDisaster q county then return (n,0,d)
  guard (0 < q.population && q.population <= q.populationOfDeclaredGroup)
  let gross := n*q.populationOfDeclaredGroup
  let offset := (if county then 5000000 else 15000000)*q.population*d
  guard (offset <= gross)
  return (gross-offset,offset,d*q.populationOfDeclaredGroup)

structure FirstCountyAndCity where
  countyName : String
  cityPrior : Nat
  newCityWithoutPrior : Bool
  namedAlamedaMuseumAdjustment : Nat
  countyLoss : DisasterShift
  cityLoss : DisasterShift
  deriving Repr, ToJson, FromJson

def countyLoss1992 (q : FirstCountyAndCity) := (firstCountyShiftTable.lookup q.countyName).bind
  (fun w => afterDisaster q.countyLoss true (953649*w) 1000000)

def cityLoss1992 (q : FirstCountyAndCity) :=
  let museum := if q.countyName == "Alameda" then q.namedAlamedaMuseumAdjustment else 0
  if q.newCityWithoutPrior then some (0,0,1)
  else afterDisaster q.cityLoss false (9*(q.cityPrior-museum)) 100

def regionalLoss (yes restore : Bool) (p : Option (Nat × Nat × Nat)) : Finding :=
  let (gross,adj,d) := p.getD (0,0,1)
  shareIf (yes && p.isSome) (if restore then adj else gross) d ++
    reviewIf (yes && p.isNone) "Check disaster amounts and statutory county table."

def initialLocalShift (q : FirstCountyAndCity) (year : Nat) : List Finding :=
  let first := year == 1992
  let rule := instructionIf first
  let table := firstCountyShiftTable.lookup q.countyName
  let county := countyLoss1992 q
  let city := cityLoss1992 q
  let reducedCounty := first && reliefAtDisaster q.countyLoss true
  let reducedCity := first && !q.newCityWithoutPrior && reliefAtDisaster q.cityLoss false
  [instructionIf first "Modify section 96.1 local bases." ++ instructionIf (year == 1997 || year == 1998) "Apply deferred disaster readjustments.",
   shareIf (first && table.isSome) ((table.getD 0)*953649) 1000000 ++ regionalLoss first false county,
   optionalAmount (if first then table else none),
   regionalLoss reducedCounty true county ++ instructionIf reducedCounty "Certified damage threshold met. Reduce county shift by population share.",
   dateIf first ⟨1992,10,1⟩,
   countIf first q.countyLoss.population ++ rule "Determine populations of disaster counties.",
   shareIf reducedCounty (5000000*q.countyLoss.population) q.countyLoss.populationOfDeclaredGroup,
   rule "Notify county auditors of their shares.",
   regionalLoss first false city ++ rule "New city without 1991 receipts excluded. Named Alameda museum amount removed before nine percent.",
   regionalLoss reducedCity true city,
   dateIf first ⟨1992,10,1⟩,
   countIf first q.cityLoss.population ++ rule "Determine disaster city populations.",
   shareIf reducedCity (15000000*q.cityLoss.population) q.cityLoss.populationOfDeclaredGroup,
   rule "Notify auditors of city shares.",
   instructionIf (year >= 1992) "Prevent article 4 from restoring required reduction."]

structure FireAndResourceRevenues where
  tax50075 : Nat
  tax53311 : Nat
  tax53970 : Nat
  suppression50078 : Nat
  protectionAppropriation : Nat
  contracts4133 : Nat
  resourceDistrict : Bool
  stateFiscalAgency : Nat
  donations : Nat
  independentCountyAssistance : Nat
  otherPublicGrants : Nat
  deriving Repr, ToJson, FromJson

structure FundingLoss92 where
  basis : Allot.Shift
  includedIn1989 : FireAndResourceRevenues
  waterGeneralPropertyTax : Nat
  recentAdjustedRevenues : Nat
  belowRequired375MShift : Bool
  additionalReductionOrderedCents : Nat
  deriving Repr, ToJson, FromJson

def extraLossExclusions (q : FundingLoss92) :=
  let e := q.includedIn1989
  let fire := if q.basis.district.fire then e.protectionAppropriation + e.contracts4133 +
    (if q.basis.annual1991 < 2000000 then e.suppression50078 else 0) else 0
  let resource := if e.resourceDistrict then e.stateFiscalAgency+e.donations+e.independentCountyAssistance+
    e.otherPublicGrants else 0
  fire + resource

def adjustedLossBasis (q : FundingLoss92) :=
  let e := q.includedIn1989
  {q.basis with
    controllerRevenuesOtherwise := q.basis.controllerRevenuesOtherwise - extraLossExclusions q
    included50075_53311_53970 := e.tax50075+e.tax53311+e.tax53970}

def ordinaryWaterLimit (q : FundingLoss92) :=
  q.basis.district.wholesaleWater && q.basis.district.countywide

def cappedShift1992 (q : FundingLoss92) :=
  let ordinary := adjustedLossBasis q
  let basis := if ordinaryWaterLimit q then
    { ordinary with controllerRevenuesOtherwise := q.waterGeneralPropertyTax } else ordinary
  Allot.shift92 basis

def districtSupplementShift (q : FundingLoss92) :=
  if !Allot.shiftable92 q.basis.district || !q.belowRequired375MShift then 0
  else
    let first := cappedShift1992 q
    let prior := q.basis.deemedPrior
    let room := min (40*prior) (10*q.recentAdjustedRevenues)
    let combined := if ordinaryWaterLimit q then min room (10*q.waterGeneralPropertyTax) else room
    min q.additionalReductionOrderedCents (min (5*(prior-q.basis.qualifyingPledge1991)) (combined-first))

def reportDistrictForERAF (q : FundingLoss92) (year : Nat) : List Finding :=
  let q0 := adjustedLossBasis q
  let e := q.includedIn1989
  let ok := q.basis.matchedDefinitionsAndBases && q.basis.qualifyingPledge1991 <= q.basis.deemedPrior &&
    extraLossExclusions q + Allot.fireSpecial q0 <= q.basis.controllerRevenuesOtherwise
  let initial := ok && year == 1992
  let after := ok && year >= 1992
  let fire := initial && q0.district.fire
  let resource := initial && e.resourceDistrict
  let extra := after && q.belowRequired375MShift && Allot.shiftable92 q0.district
  [centsIf (initial && Allot.shiftable92 q0.district) (35*(q0.deemedPrior-q0.qualifyingPledge1991)) ++ reviewIf (!ok) "Verify capital-asset debt service, 1989 report and disjoint exclusions.",
   centsIf initial (cappedShift1992 q) ++ instructionIf initial "Apply ten percent 1989 district report ceiling. If absent use county report or first full year for a newer district. Countywide nonretail water uses general fund property tax.",
   dateIf after ⟨year+1,1,if year == 1992 then 15 else 30⟩ ++ instructionIf after "Auditor reports. Controller certifies and forwards to Finance.",
   centsIf extra (districtSupplementShift q) ++ instructionIf extra "Supplemental reduction only for statewide shortage against equivalent 1992 education transfer.",
   centsIf extra (10*(if ordinaryWaterLimit q then q.waterGeneralPropertyTax else q.recentAdjustedRevenues)),
   centsIf extra (min (40*q.basis.deemedPrior) (10*q.recentAdjustedRevenues)),
   instructionIf fire "Remove fire-service exclusions.",
   amountIf (fire && q0.annual1991 < 2000000) e.suppression50078,
   amountIf fire e.protectionAppropriation ++ instructionIf fire "Include protected earlier exclusions under former wording.",
   amountIf fire e.contracts4133,
   instructionIf resource "Exclude designated resource conservation receipts.",
   amountIf resource e.stateFiscalAgency,
   amountIf resource e.donations,
   amountIf resource e.independentCountyAssistance,
   amountIf resource e.otherPublicGrants]

def dedicatedFireCharges (q : FundingLoss92) : List Finding :=
  let ok := q.basis.district.fire && q.basis.annual1991 < 2000000
  let e := q.includedIn1989
  [amountIf ok (Allot.fireSpecial (adjustedLossBasis q)) ++
    instructionIf ok "Additional exclusions for small 1991–92 fire-service district.",
   amountIf ok e.tax50075,amountIf ok e.tax53311,amountIf ok e.tax53970]

def chinoBonds (q : Bool × Bool × Nat × Nat) : List Finding :=
  let (chinoWindow,amortized,stream,service) := q
  let yes := chinoWindow && !amortized
  [instructionIf yes "Chino Basin may preserve former 97.03 stream for eligible 1993–94 revenue bonds.",
   amountIf yes (min stream service),
   amountIf yes (stream-service) ++ instructionIf yes "Remit excess through auditor to ERAF.",
   instructionIf amortized "Repealed upon full bond amortization."]

structure FirstSchoolShift where
  localFunds : FirstCountyAndCity
  special : FundingLoss92
  schools : SchoolReceiptPlan
  deriving Repr, ToJson, FromJson

def afterDisasterShift (x : FirstSchoolShift) : List Finding :=
  let year := x.schools.fiscalStart
  let done := year == 1997
  let q := x.localFunds
  List.flatten [initialLocalShift q year,reportDistrictForERAF x.special year,
    whenPlanApplies (year >= 1992) (firstEducationFund x.schools),
    [instructionIf done "Reverse earlier disaster relief.",
   regionalLoss (done && reliefAtDisaster q.cityLoss false) true (cityLoss1992 q),
   regionalLoss (done && reliefAtDisaster q.countyLoss true) true (countyLoss1992 q),
   instructionIf done "Deposit reduced city or consolidated city and county allocation in ERAF.",
   instructionIf (year == 1998) "Treat subdivision (e) ERAF distributions as prior fund allocations.",
   instructionIf true "Supersede former section 97.03 from Senate Bill 617."]]

def waterWithLimitedFund : FundingLoss92 :=
  let p := Allot.small 2000000
  ⟨{p with district := {p.district with fire := false, wholesaleWater := true, countywide := true}},
    ⟨0,0,0,0,0,0,false,0,0,0,0⟩,200000,1000000,true,4000000⟩

def smallFireWork (revenue : Nat) : FundingLoss92 :=
  ⟨Allot.small revenue,⟨300000,150000,50000,25000,50000,25000,false,0,0,0,0⟩,0,1300000,false,0⟩

def firstErafFlows (year : Nat) : FirstSchoolShift :=
  let damage : DisasterShift := ⟨some ⟨1989,10,17⟩,true,100000,2000000,3,10,12000,true⟩
  ⟨⟨"Alameda",12000000,false,7500,damage,damage⟩,waterWithLimitedFund,
   {smallSchoolFund 158 3 with fiscalStart := year, county := "Alameda"}⟩

theorem countywide_water_cap_limits_combined_shift :
    cappedShift1992 waterWithLimitedFund = 2000000 ∧
    districtSupplementShift waterWithLimitedFund = 0 := by decide +kernel

theorem fire_revenue_moves_across_two_million :
    cappedShift1992 (smallFireWork 1999999) = 8000000 ∧
    cappedShift1992 (smallFireWork 2000000) = 13250000 := by decide +kernel

theorem statutory_first_reduction_table :
    firstCountyShiftTable.length = 58 ∧ (firstCountyShiftTable.map Prod.snd).sum = 516917292 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
