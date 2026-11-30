import TaxLaw.AlcoholOriginRules

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (permits resolve prescribed_effect)

structure JetBlend where
  saleOrUse : California.Date
  aviation : AircraftFuel
  feed : FuelFeed
  coprocessedWithNonbiomass : Bool
  corsia : Bool
  permittedAlternative : Bool
  certifiedReductionPercent : Nat
  taxpayerBlendsHereWithKerosene : Bool
  businessAircraftSaleOrUse : Bool
  aircraftFueledHere : Bool
  producerOrImporterRegistered : Bool
  supplementalRecordsSupplied : Bool
  eligiblePortionGallons : Nat
  benefitFromExciseCents : Nat
  amountAlreadyUsed : Nat
  coordinationAndPriorUsesConfirmed : Bool
  deriving Repr, ToJson, FromJson

def oldAirRate (q : JetBlend) := 125 + min 50 (q.certifiedReductionPercent-50)
def qualifiedAviationBlend (q : JetBlend) :=
  isSustainable q.aviation && q.aviation.independentCertificationSupplyChainAndData &&
    q.certifiedReductionPercent ≥ 50 && (q.corsia || q.permittedAlternative) &&
    !(applicableFeed q.feed && q.coprocessedWithNonbiomass) &&
    q.taxpayerBlendsHereWithKerosene && q.businessAircraftSaleOrUse && q.aircraftFueledHere &&
    q.producerOrImporterRegistered && q.supplementalRecordsSupplied

def eligibleBlend (q : JetBlend) :=
  q.saleOrUse.valid && 2023 ≤ q.saleOrUse.year && q.saleOrUse.year ≤ 2024 && qualifiedAviationBlend q

def airBlendCents (q : JetBlend) :=
  if eligibleBlend q then oldAirRate q*q.eligiblePortionGallons-q.benefitFromExciseCents else 0
def jetLot (q : JetBlend) : Option CreditLot :=
  let amount := DRD.ratio 1 100 (airBlendCents q)
  if !eligibleBlend q || !q.coordinationAndPriorUsesConfirmed || q.amountAlreadyUsed > amount then none
  else some {component := .c40B,origin := q.saleOrUse.year,dollars := amount-q.amountAlreadyUsed,
             firstCarryYear := 2023}

def airBlendRows (q : JetBlend) : CreditRows :=
  let ok := q.saleOrUse.valid && q.coordinationAndPriorUsesConfirmed
  let active := ok && eligibleBlend q
  let t := q.aviation
  let share := q.certifiedReductionPercent
  let supplement := oldAirRate q-125
  let cents := fun (n : Nat) => [clause active False (CreditEffect.cents n)]
  let gallons := fun (b : Bool) => [countWhen (active && b) q.eligiblePortionGallons]
  let fail := fun (b : Bool) => [money (ok && b) 0]
  let lot := jetLot q
  [[clause ok False (.cents (airBlendCents q)),
    requireReview (!ok || (active && lot.isNone)) "Confirm date, lifecycle certification, excise offsets and amounts already used.",
    money lot.isSome ((lot.map CreditLot.dollars).getD 0),note lot.isSome "Unused portion before 2025 §38 limits."],
   gallons true,cents (oldAirRate q),cents 125,cents supplement,cents supplement,
   gallons q.taxpayerBlendsHereWithKerosene, gallons q.taxpayerBlendsHereWithKerosene,
   gallons q.businessAircraftSaleOrUse,gallons q.businessAircraftSaleOrUse,gallons q.aircraftFueledHere,
   gallons (isSustainable t),gallons (t.specification != .neither),
   gallons (t.specification == .d7566), gallons (t.specification == .d1655FT),
   fail (applicableFeed q.feed && q.coprocessedWithNonbiomass), fail t.petroleumOrPalmDistillate,
   [money (ok && share < 50) 0, rateWhen active (share*100)],
   [note ok "Apply §40B feed definitions."],
   [note (applicableFeed q.feed) "Applicable material or derivative."],
   [note (q.feed == .glyceride) "Glycerides."],
   [note (q.feed == .freeAcid) "Free fatty acids."],
   [note (q.feed == .ester) "Fatty acid esters."],
   [note ok "Use §45K(c)(3) biomass definition."],
   [rateWhen ok (100*share),note ok "Lifecycle reduction against petroleum-based jet fuel."],
   gallons q.corsia,gallons q.permittedAlternative,
   fail (!q.producerOrImporterRegistered || !q.supplementalRecordsSupplied ||
      !t.independentCertificationSupplyChainAndData),
   gallons q.producerOrImporterRegistered,gallons q.supplementalRecordsSupplied,
   gallons t.independentCertificationSupplyChainAndData,gallons q.corsia,gallons q.permittedAlternative,
   gallons q.supplementalRecordsSupplied,
   [clause active False (.cents q.benefitFromExciseCents)],
   [money (ok && q.saleOrUse.year > 2024) 0,note ok "No fresh §40B credit on 2025 sales or uses."]]

def priorAirBlend (year percent : Nat) : JetBlend :=
  ⟨⟨year,12,31⟩,⟨true,.d7566,false,true⟩,.other,false,true,false,percent,true,true,true,true,
    true,1000,7500,425,true⟩

theorem aviation_4900_fails_threshold :
    airBlendCents (priorAirBlend 2024 49) = 0 ∧ airBlendCents (priorAirBlend 2024 50) = 117500 ∧
    airBlendCents (priorAirBlend 2025 50) = 0 ∧ oldAirRate (priorAirBlend 2024 110) = 175 ∧
    (jetLot (priorAirBlend 2024 50)).map CreditLot.dollars = some 750 := by decide +kernel

inductive EarlierFuels where
  | alcoholOrigin (facts : BioVintage)
  | aircraftBlend (facts : JetBlend)
  deriving Repr, ToJson, FromJson

def earlierFuelPlan : EarlierFuels → Plan CreditEffect
  | .alcoholOrigin x => ⟨"US:40",bioOriginRows x ++ bioResidualRows x⟩
  | .aircraftBlend x => ⟨"US:40B",airBlendRows x⟩

abbrev earlierFuelsRule := readPlan earlierFuelPlan
theorem earlierFuels_cases (k : String) (x : EarlierFuels) (v : Judgments CreditEffect) :
    resolve (earlierFuelsRule k) x = some v ↔ permits (earlierFuelsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
