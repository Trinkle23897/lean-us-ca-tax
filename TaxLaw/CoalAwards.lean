import TaxLaw.AdvancedCoalUnit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def coalAllocationRows (x : CoalProject) : CreditRows :=
  let p := x.award
  let u := x.unit
  let ok := coalKnown x
  let live := coalEligible x
  let rate := Production.fossilRate (coalAward x)
  let promoted := x.additionalProgram
  let igcc := u.integratedGasificationDualCycle
  let say := fun (b : Bool) (s : String) => [note b s]
  let price := fun (pct : Nat) => [rateWhen (live && rate == pct) (pct*100)]
  let share := fun (pct : Nat) (amount : Nat) => [money (live && rate == pct) amount]
  [[money ok (coalDetermined x),requireReview (!ok) "Confirm chronology, property allocation, indexed units and the closing agreement."],
   price 20,price 15,price 30] ++ fossilPropertyRows p live ++
  [say ok "Qualified project and property definitions.",
   say live "Authorized DOE and Treasury project.",
   say (unitAdvanced u) "Advanced coal technology.",
   [money live (eligibleBasis p)],
   [money (live && igcc && x.necessaryForGasification) (eligibleBasis p)],
   [money (live && !igcc) (eligibleBasis p)],
   say (u.coal != .other) "Anthracite, bituminous, subbituminous, lignite or peat.",
   say (igcc && x.integratedCaptureReady) "Long-term capture and sequestration capability.",
   [rateWhen (u.electricalShareBps ≥ 5000) u.electricalShareBps],
   say igcc "Integrated coal gasification with combustion and steam turbine generation.",
   say ok "Treasury and Energy administer competitive certification.",
   [clause ok False (.date p.submitted)],
   say (ok && !promoted) "Original three-year allocation round or authorized reallocation.",
   say (ok && promoted) "Additional three-year allocation round or authorized reallocation.",
   say live "Required application information accepted.",
   [countWhen ok 60,note ok "Treasury decision period in days."],
   [clause ok False (.date (ISO.afterMonths p.accepted 24)),
    money (ok && !byAnniversary p.accepted p.evidenceFiled 24) 0],
   [clause ok False (.date (ISO.afterMonths p.certificationIssued 60)),
    money (ok && !byAnniversary p.certificationIssued p.placed 60) 0],
   [money ok 2550000000,note ok "Aggregate project ceiling."],
   say ok "Allocate by program.",
   share 20 800000000,share 15 500000000,share 30 1250000000,
   say x.reallocated "Review unawarded and revoked certifications.",
   say x.reallocated "Reallocation under §48A(d)(4).",
   say x.reallocated "Check whether qualifying applications were insufficient.",
   say x.reallocated "Check prior revoked awards.",
   say x.reallocated "Use published reallocation procedures.",
   say p.timelySurvivingAgencyAward "Public disclosure of identity and amount awarded."]

def coalTechnologyRows (x : CoalProject) : CreditRows :=
  let u := x.unit
  let ok := coalKnown x
  let design := coalDesign x
  let retrofit := x.retrofitOrRepower
  let unit := unitAdvanced u
  let thermal := heatPass u
  let refit := refitPass u
  let c := u.heatBtuPerPound
  let high := u.higherHeatingValueAndReferenceConditions
  let igcc := u.integratedGasificationDualCycle
  let say := fun (b : Bool) (s : String) => [note b s]
  let heat := fun (b : Bool) =>
    [countWhen b (heatRateMillionths u),note b "Corrected design heat rate, millionths of Btu/kWh."]
  let gain := fun (b : Bool) => [rateWhen (u.existedOn20050808 && b) (efficiencyGain u)]
  [say design "Satisfies location, equipment, site and operating criteria.",
   say unit "Advanced coal-based generation.",
   say (unit && !retrofit) "New electric generation unit.",
   say (unit && retrofit) "Retrofit or repowering.",
   [rateWhen ok x.coalShareBps,money (ok && x.coalShareBps < 7500) 0],
   [countWhen ok x.capacityAtSiteMW,money (ok && x.capacityAtSiteMW < 400) 0],
   [rateWhen ok x.expectedUseBps,money (ok && x.expectedUseBps ≤ 5000) 0],
   [money (!x.siteControl) 0],
   [money (!x.domestic) 0],
   [rateWhen x.additionalProgram (coalCaptureThreshold x)],
   [clause ok False (.date x.award.evidenceFiled)],
   [money (!x.authorizations) 0],
   [clause (!x.turbinePurchasedOrUnderContract) retrofit (.dollars 0)],
   say ok "Competitive certification criteria.",
   say ok "Seek approximately balanced capacity across primary feedstocks.",
   say (u.coal == .bituminous) "Bituminous coal.",
   say (u.coal == .subbituminous) "Subbituminous coal.",
   say (u.coal == .lignite) "Lignite.",
   say ok "Consider statutory priorities.",
   say (igcc && x.integratedCaptureReady) "Capture capability.",
   say x.byproductUtilization "Increased by-product utilization.",
   say x.qualifiedResearchPartner "Research partnership with an eligible educational institution.",
   say x.otherBenefits "Other DOE benefits.",
   [rateWhen ok x.approvedCaptureBps,note ok "Highest priority by sequestration percentage."],
   say unit "Advanced unit tests met.",
   say (igcc || thermal || refit) "Technology or efficiency threshold met.",
   say igcc "Integrated gasification combined cycle.",
   heat thermal,
   [note (emissionsPass u) "Meets sulfur, nitrogen oxide, particulate matter and mercury performance levels.",
    money (!emissionsPass u) 0],
   say (u.substantiallyAllSubbituminous && sulfurPass u) "Sulfur threshold may be met by 30-day emissions at most 0.04 lb/MMBtu.",
   heat high,
   say high "Use higher heating value per kWh.",
   say high "Design annual input and rated net output.",
   heat (high && c < 13500),
   heat (high && 7000 < c && c < 13500),
   heat (high && c ≤ 7000),
   say high "Site reference correction.",
   say high "Elevation 500 feet.",
   say high "Absolute pressure 14.4 psi.",
   say high "Dry bulb 63 °F.",
   say high "Wet bulb 54 °F.",
   say high "Relative humidity 55 percent.",
   [rateWhen refit u.currentEfficiencyBps,note refit "Existing unit meets 35 percent efficiency and required improvement."],
   gain (c > 9000),gain (7000 ≤ c && c ≤ 9000),gain (c < 7000),
   say unit "Use in this program alone does not establish Clean Air Act performance.",
   say unit "Section 111 adequate demonstration requires separate analysis.",
   say unit "Section 169 achievement requires separate analysis.",
   say unit "Section 171 practical achievement requires separate analysis."] ++
  moveRows x.siteMove ++
  [[requireReview (coalNeedsRecapture x) "Determine §48A(i) recapture for failure to attain or maintain sequestration."]]

end TaxLaw.BusinessCreditsLaw
