import TaxLaw.ComponentProductTests

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open Production (Component)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ComponentSaleRoute where
  | unrelated | relatedResale | relatedElection | integratedEligible | disallowed
  deriving Repr, DecidableEq, ToJson, FromJson

structure ComponentSale where
  item : ComponentItem
  yearBegan : Date
  produced : Date
  sold : Date
  producedByTaxpayerInBusiness : Bool
  us : Bool
  possession : Bool
  route : ComponentSaleRoute
  validRelatedElectionWithRequiredInformation : Bool
  integratedInSameFacility : Bool
  integratedUsDirectMaterialsBps : Nat
  facility48C : Bool
  materialAssistanceUnderSpecial45XTest : Bool
  specifiedForeign : Bool
  influencedWithoutControlTest : Bool
  componentSubjectToControlTest : Bool
  saleInYearCostUnitAndProductFormConfirmed : Bool
  deriving Repr, ToJson, FromJson

def routeEligible (x : ComponentSale) : Bool :=
  match x.route with
  | .unrelated | .relatedResale => true
  | .relatedElection => x.validRelatedElectionWithRequiredInformation
  | .integratedEligible => x.yearBegan.year ≤ 2026 ||
      (x.integratedInSameFacility && 6500 ≤ x.integratedUsDirectMaterialsBps && x.integratedUsDirectMaterialsBps ≤ 10000)
  | .disallowed => false

def partForeign (x : ComponentSale) := x.yearBegan.stamp > 20250704 &&
  (x.specifiedForeign || x.influencedWithoutControlTest || x.componentSubjectToControlTest ||
    x.materialAssistanceUnderSpecial45XTest)
def saleKnown (x : ComponentSale) :=
  x.saleInYearCostUnitAndProductFormConfirmed && x.produced.valid && x.sold.valid &&
    x.yearBegan.valid && x.produced.stamp ≤ x.sold.stamp && x.yearBegan.stamp ≤ x.sold.stamp &&
    (ISO.afterMonths x.yearBegan 12).valid && x.sold.stamp < (ISO.afterMonths x.yearBegan 12).stamp &&
    !((itemMineral x.item).any (fun g => !g.requiredFormAndAssayConfirmed ||
      (g.product == .lowAlphaTin && g.alphaMillionths.isNone)))
def saleEligible (x : ComponentSale) :=
  saleKnown x && x.produced.year ≥ 2023 && x.producedByTaxpayerInBusiness && (x.us || x.possession) &&
    routeEligible x && itemEligible x.item && !partForeign x &&
    (componentClass x.item != .cokingCoal || x.yearBegan.stamp > 20250704)
def soldPart (x : ComponentSale) : Production.Part :=
  ⟨componentClass x.item,itemQuantity x.item,
    ((itemStorage x.item).map CellStorage.maximumDischargeWatts).getD 0,
    x.sold.year,x.produced.year,x.yearBegan,saleEligible x,x.facility48C⟩
def componentCredit (x : ComponentSale) := Production.componentAmount (soldPart x)

theorem other_facility_award_bars_component (x : ComponentSale) (award : x.facility48C) :
    componentCredit x = 0 := by
  simp [componentCredit,Production.componentAmount,soldPart,award]

def unitAmountRows (p : Production.Part) : CreditRows :=
  let c := p.kind
  let ok := p.eligibleDomesticProducerSaleAndEntity && !p.facilityBasisIn48CAfter2022Enactment
  let wind := ok && windPart c
  let inverter := ok && ([.central,.utility,.commercial,.residential,.microOrDistributed] : List Component).contains c
  let mod := ok && (c == .moduleWith || c == .moduleWithout)
  let mineral := ok && (c == .mineral || c == .cokingCoal)
  let cost := Production.unitRate c
  let units := Production.partCount p
  let enabled := fun (v : Component) => ok && c == v
  let rate := fun (b : Bool) => [fractional b cost 10000]
  let value := fun (v : Component) => rate (enabled v)
  let price := fun (b : Bool) => [fractional b (cost*units) 10000000]
  let count := fun (b : Bool) => [countWhen b units,note b "Thousandths of the statutory unit."]
  [price ok,
   price (enabled .photoCell),value .photoCell,count (enabled .photoCell),value .wafer,value .silicon,value .backsheet,
   price (enabled .solarModule),value .solarModule,count (enabled .solarModule),
   price wind,[rateWhen (enabled .vessel) 1000],price (wind && c != .vessel),
   rate (wind && c != .vessel),count (wind && c != .vessel),value .torqueTube,value .fastener,
   price inverter,rate inverter,count inverter,[rateWhen (enabled .electrode) 1000],
   price (enabled .cell),value .cell,count (enabled .cell),price mod,rate mod,count mod,
   [rateWhen mineral (if c == .cokingCoal then 250 else 1000)],
   rate (wind && c != .vessel),value .blade,value .nacelle,value .tower,
   rate (enabled .fixed || enabled .floating),value .fixed,value .floating,
   rate inverter,value .central,value .utility,value .commercial,value .residential,value .microOrDistributed]

def componentAgeRows (p : Production.Part) : CreditRows :=
  let mineral := p.kind == .mineral
  let coal := p.kind == .cokingCoal
  let normal := !mineral && !coal && p.soldYear ≥ 2030
  let special := mineral && p.producedYear ≥ 2031
  let pct := Production.phasedRate p
  let amount := Production.componentAmount p
  let rate := fun (b : Bool) => [rateWhen b (100*pct)]
  let before := fun (b : Bool) =>
    [fractional b (Production.partCount p * Production.unitRate p.kind) 10000000]
  [[money normal amount],before normal,rate normal,rate normal,
   rate (normal && p.soldYear == 2030),rate (normal && p.soldYear == 2031),
   rate (normal && p.soldYear == 2032),rate (normal && p.soldYear > 2032),
   [money special amount],before special,rate special,rate special,
   rate (special && p.producedYear == 2031),rate (special && p.producedYear == 2032),
   rate (special && p.producedYear == 2033),rate (special && p.producedYear > 2033),
   [money (windPart p.kind && p.producedYear > 2027 && p.soldYear > 2027) 0],
   [money (coal && p.producedYear > 2029) 0]]

def componentRows (x : ComponentSale) : CreditRows :=
  let i := x.item
  let p := soldPart x
  let k := saleKnown x
  let pass := k && itemEligible i
  let mineral := itemMineral i
  let cell := (itemStorage i).isSome
  let amended := x.yearBegan.stamp > 20250704
  let related := x.route == .relatedElection
  [[money (k && x.yearBegan.year == 2025) (componentCredit x),
    requireReview (!k) "Verify product form, dates, statutory units, assays, qualified costs and arm's-length sale treatment."],
   [clause x.producedByTaxpayerInBusiness False (.date x.produced)],
   [clause (k && routeEligible x) False (.date x.sold)],
   [note x.producedByTaxpayerInBusiness "Production and sale in taxpayer's trade or business."],
   [note (x.route == .relatedResale) "Related intermediary resold to an unrelated purchaser."],
   [note (related && routeEligible x) "Related-person election effective."],
   [note (related && x.validRelatedElectionWithRequiredInformation) "Comply with information and registration requirements."]] ++
  unitAmountRows p ++ componentAgeRows p ++
  [[countWhen cell (Production.partCount p)],
   [countWhen cell (100*p.batteryMaximumDischargeW),note cell "Capacity ceiling in watt-hours."],
   [note pass "Component definitions apply."],
   [note (saleEligible x && !x.facility48C) "Nonexcluded component."],
   [note (pass && solarPart p.kind) "Solar component."],
   [note (pass && windPart p.kind) "Wind component."],
   [note (pass && (itemInverter i).isSome) "Qualifying inverter."],
   [note (pass && (cell || p.kind == .electrode)) "Battery component."],
   [note (pass && mineral.isSome && (p.kind != .cokingCoal || amended)) "Credit-eligible critical mineral."],
   [money x.facility48C 0,note x.facility48C "Facility property basis taken into account under §48C after August 16, 2022."],
   [money (amended && x.materialAssistanceUnderSpecial45XTest) 0]] ++
  inverterRows (itemInverter i) ++ productRows i k ++
  mineralRows (mineral.filter (fun g => g.product != .steelmakingCoal || amended)) ++
  [[note k "Apply special sales and taxpayer rules."],
   [note (related || x.route == .relatedResale) "Apply §52(b) common-control test."],
   [note (x.us || x.possession) "Domestic production."],
   [note x.us "United States under §638(1)."],
   [note x.possession "Possession under §638(2)."],
   [note k "Apply special §52(d) allocation rules."],
   [note (x.route == .integratedEligible && routeEligible x) "Sale inside another eligible component to an unrelated customer.",
    note (x.yearBegan.year > 2026) "Require same facility and at least 65 percent US direct materials for integrated sales."],
   [money (amended && (x.specifiedForeign || x.influencedWithoutControlTest)) 0],
   [money (amended && x.specifiedForeign) 0],
   [money (amended && x.influencedWithoutControlTest) 0],
   [money (amended && x.componentSubjectToControlTest) 0]]

def componentLot (item : ComponentItem) : ComponentSale :=
  ⟨item,⟨2025,1,1⟩,⟨2025,7,18⟩,⟨2025,9,1⟩,true,true,false,.integratedEligible,
   false,false,6400,false,false,false,false,false,true⟩
def moduleLot (cells : Nat) := componentLot (.batteryModule ⟨true,20000,90,0,false,cells⟩)
def coalLot (day : Nat) :=
  {(componentLot (.mineral ⟨.steelmakingCoal,true,0,none⟩ 10000)) with yearBegan := ⟨2025,7,day⟩}

theorem module_units_and_coal_date :
    componentCredit (moduleLot 2) = 90 ∧ componentCredit (moduleLot 1) = 0 ∧
    componentCredit (moduleLot 0) = 405 ∧ componentCredit (coalLot 4) = 0 ∧
    componentCredit (coalLot 5) = 250 ∧
    componentCredit {(coalLot 5) with materialAssistanceUnderSpecial45XTest := true} = 0 := by decide +kernel

inductive PartClaim where
  | producedAndSold (facts : ComponentSale)
  deriving Repr, ToJson, FromJson

def partClaimPlan : PartClaim → Plan CreditEffect
  | .producedAndSold x => ⟨"US:45X",componentRows x⟩
abbrev partClaimRule := readPlan partClaimPlan
theorem partClaim_cases (k : String) (x : PartClaim) (v : Judgments CreditEffect) :
    resolve (partClaimRule k) x = some v ↔ permits (partClaimRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
