import TaxLaw.CleanFuelSale
import TaxLaw.DieselUseAndPatronage

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def transportRows (x : CleanFuelSale) : CreditRows :=
  let ok := fuelKnown x
  let allowed := qualifiedFuel x
  let p := x.facility
  let increased := fuelLabor p
  let t := x.aviation
  let air := isSustainable t
  let rate := x.kgThousandths.getD 0
  let factor := roundedFactor rate
  let moneyCents := fuelCreditCents x
  let gallons := x.gallonThousandths*x.shareOfGrossSalesBps
  let byUse := fun (u : FuelBuyerUse) => [countWhen (allowed && x.ultimateBuyerUse == u) (DRD.ratio 1 10000000 gallons)]
  let factorLine := [countWhen ok factor, note ok "Emissions factor in tenths."]
  let coef := fun (b : Bool) => [clause b False (CreditEffect.cents (indexedFuelRate x))]
  let future := fun (s : String) => [clause True (x.production.year ≤ 2025) (CreditEffect.instruction s)]
  let say := fun (b : Bool) (s : String) => [note b s]
  let ref := fun (b : Bool) => [money (ok && b) 0]
  let transition := p.service.year < 2025
  let certified := ok && air && t.independentCertificationSupplyChainAndData
  [[clause ok False (.cents moneyCents),requireReview (!ok)
    "Confirm facility dates, agency rate, allocations, elections and feedstock. Review prior credit on feed fuel before July 4."],
   coef allowed,
   [clause allowed False (.date x.production)],
   [clause allowed False (.date x.sale)],
   factorLine,
   coef (allowed && !increased),
   coef (allowed && increased),
   [note air "Non-kerosene sustainable aviation fuel sold for aircraft use.",
    clause (allowed && air) False (.cents (indexedFuelRate x)),
    note (allowed && air) "Special aviation rate remains for fuel produced in 2025. Check §6426(k)(4)."],
   say air "Apply the recognized fuel specification.",
   say (air && t.specification == .d7566) "ASTM D7566.",
   say (air && t.specification == .d1655FT) "Fischer-Tropsch provisions of D1655 Annex A1.",
   say t.petroleumOrPalmDistillate "Excluded from sustainable aviation fuel.",
   say (ok && relatedSaleOk x) "Sale to an unrelated person or a qualifying resale.",
   byUse .mixBusiness, byUse .burnBusiness, byUse .retailToTank,
   [clause allowed False (.cents moneyCents),note allowed "Round the resulting credit to the nearest cent."],
   factorLine,
   [countWhen allowed (50000-rate).toNat,note allowed "Thousandths of kg CO2e per mmBTU below benchmark."],
   [countWhen ok 50],
   say ok ("Approved rate is " ++ toString rate ++ " thousandths of kg CO2e per mmBTU."),
   [countWhen ok 50],
   say ok "Use the applicable annual Treasury lifecycle table or approved provisional determination.",
   say (ok && !air) "Argonne GREET or recognized successor.",
   say (ok && air) "Use a recognized sustainable aviation lifecycle methodology.",
   say (ok && x.assessment == .corsia) "CORSIA.",
   say (ok && x.assessment == .similarAviation) "Equivalent methodology satisfying Clean Air Act criteria.",
   future "Exclude indirect land-use change.",
   future "Obtain animal-manure-specific rates.",
   future "Use the rate for the specific feedstock.",
   future "For such feedstock a negative rate is possible.",
   say ok "Treasury may round published rates to five kilograms per mmBTU.",
   [note (ok && x.assessment == .provisional) "Use the approved provisional emissions rate.",
    requireReview x.kgThousandths.isNone "Obtain a provisional rate for an unlisted fuel."],
   future "Apply a zero floor subject to the manure exception.",
   factorLine,
   coef allowed,
   say ok "2025 inflation adjustment 1.0611 per Notice 2025-37.",
   say ok "Apply the fuel and facility definitions.",
   [countWhen ok 1000000,note ok "BTU per mmBTU."],
   say ok "Use equivalent CO2 for each greenhouse gas.",
   say ok "Use the Clean Air Act definition.",
   say (ok && !blockedFuelFacility p) "Assess the production site for this tax year.",
   say p.producesTransport "Facility produces transportation fuel.",
   ref (blockedFuelFacility p),
   ref p.credit45VThisYear,
   ref p.hydrogen48a15ThisYear,
   ref p.credit45QThisYear,
   say allowed "Eligible transportation fuel.",
   ref (!x.transportSuitable),
   ref (rate > 50000),
   ref (x.coprocessedWithNonbiomass && applicableFeed x.feed),
   ref x.producedFromEligibleFuel,
   say ok "Apply feedstock definitions.",
   say (applicableFeed x.feed) "Applicable material or its derivative.",
   say (x.feed == .glyceride) "Mono-, di- or triglycerides.",
   say (x.feed == .freeAcid) "Free fatty acids.",
   say (x.feed == .ester) "Fatty acid esters.",
   say ok "Use §45K(c)(3) biomass.",
   say x.producedFromEligibleFuel "Apply Treasury rules preventing a second credit on previously eligible fuel.",
   say ok "Apply annual rates and the relevant implementation guidance.",
   say allowed "Producer, source and registration conditions satisfied.",
   say allowed "Taxpayer produced the qualifying fuel.",
   ref (!x.registeredAtProduction),
   ref (air && !t.independentCertificationSupplyChainAndData),
   say certified "Unrelated-party certification.",
   say (certified && x.assessment == .corsia) "Traceability and information transmission under CORSIA.",
   say (certified && x.assessment != .corsia) "Equivalent certification for a recognized alternative.",
   say certified "Supply further prescribed information.",
   ref (!x.usProductionIncludingPossessions),
   future "Require United States, Canada or Mexico feedstock.",
   say x.usProductionIncludingPossessions "United States includes possessions.",
   [rateWhen ok x.shareOfGrossSalesBps,note ok "Allocate by ownership interest in gross sales."],
   [note (relatedSaleOk x) "Check §52(b) control, consolidated resale and any additional Treasury rules."],
   say ok "Apply §52(d) estate and trust rules.",
   [note (farmCoop x.patrons) "Apply §45Y(g)(6) farmer cooperative rules."] ++
     (cooperativeUse x.patrons (DRD.ratio 1 100 moneyCents)).flatten,
   [note increased "Apply increased rate.",
    requireReview (!p.labor.recordsRatesAllContractorsAndReliefConfirmed) "Verify wages and apprenticeship before an increased-rate claim."],
   say transition "Facility placed in service before 2025.",
   say transition "Construction wage exception.",
   say (transition && repairMet p.labor) "Compliant alterations and repairs in the post-2024 credit year.",
   [note (p.lastConstruction.stamp ≤ 20240923) "Apprenticeship transition through September 23, 2024.",
    rateWhen (p.lastConstruction.stamp > 20240923) (apprenticeRate p.labor.began)],
   ref (x.yearBegan.stamp > 20250704 && x.specifiedForeign),
   ref (x.yearBegan.stamp > 20270704 && x.foreignInfluenced),
   [clause True False (.date ⟨2029,12,31⟩),note true "Last date of eligible sales."]]

inductive TransportCredit where
  | farmerDiesel (facts : AgriDieselSale)
  | transportFuel (facts : CleanFuelSale)
  deriving Repr, ToJson, FromJson

def transportPlan : TransportCredit → Plan CreditEffect
  | .farmerDiesel x => ⟨"US:40A",farmDieselRows x⟩
  | .transportFuel x => ⟨"US:45Z",transportRows x⟩

abbrev fuelLotsRule := readPlan transportPlan

theorem fuelLots_cases (k : String) (x : TransportCredit) (v : Judgments CreditEffect) :
    resolve (fuelLotsRule k) x = some v ↔ permits (fuelLotsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
