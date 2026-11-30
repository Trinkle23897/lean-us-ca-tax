import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

/-- The product form includes the §45X(c)(6) conversion or purification.
    The measured constituent is the substance in the statutory grade test. -/
inductive MineralProduct where
  | aluminaFromBauxite | beryllium | cerium | cesium
  | chromium | dysprosiumIronAlloy | dysprosium | europium
  | fluorspar | gadolinium | indium | neodymiumPraseodymiumOxide
  | nickel | niobium | tellurium | arsenic
  | bismuth | erbium | gallium | hafnium
  | holmium | iridium | lanthanum | lutetium
  | magnesium | palladium | platinum | praseodymium
  | rhodium | rubidium | ruthenium | samarium
  | scandium | tantalum | terbium | thulium
  | titanium | ytterbium | zinc | zirconium
  | aluminum | ceriumOxide | europiumOxide | gadoliniumOxide
  | graphiticCarbon | indiumOxide | lithium | neodymium
  | yttrium
  | antimonyTrisulfide
  | antimony
  | barite
  | copperBerylliumMasterAlloy | cesiumFormateOrCarbonate | cobaltSulfate | germaniumTetrachloride
  | indiumTinOxide | lithiumCarbonateOrHydroxide | manganeseSulfate | steelmakingCoal
  | nickelSulfate | ferroniobium | cadmiumTelluride | ammoniumParatungstateOrFerrotungsten
  | ferrovanadiumOrVanadiumPentoxide
  | ferrochromium
  | cobalt
  | calciumFluorideInFluorspar
  | germanium
  | manganese
  | neodymiumOxide
  | lowAlphaTin
  | yttriumOxide
  deriving DecidableEq, Repr, ToJson, FromJson

def lastGroup (p : MineralProduct) :=
  ([.arsenic,.bismuth,.erbium,.gallium,.hafnium,.holmium,.iridium,.lanthanum,
    .lutetium,.magnesium,.palladium,.platinum,.praseodymium,.rhodium,.rubidium,.ruthenium,.samarium,
    .scandium,.tantalum,.terbium,.thulium,.titanium,.ytterbium,.zinc,.zirconium] : List MineralProduct).contains p

/-- Zero marks a product-form requirement without a numerical purity floor.
    Integer parts per billion preserve the strictly greater tin threshold. -/
def minimumPurity : MineralProduct → Nat
  | .aluminaFromBauxite | .beryllium | .cerium | .cesium => 990000000
  | .chromium | .dysprosiumIronAlloy | .dysprosium | .europium => 990000000
  | .fluorspar | .gadolinium | .indium | .neodymiumPraseodymiumOxide => 990000000
  | .nickel | .niobium | .tellurium | .arsenic => 990000000
  | .bismuth | .erbium | .gallium | .hafnium => 990000000
  | .holmium | .iridium | .lanthanum | .lutetium => 990000000
  | .magnesium | .palladium | .platinum | .praseodymium => 990000000
  | .rhodium | .rubidium | .ruthenium | .samarium => 990000000
  | .scandium | .tantalum | .terbium | .thulium => 990000000
  | .titanium | .ytterbium | .zinc | .zirconium => 990000000
  | .aluminum | .ceriumOxide | .europiumOxide | .gadoliniumOxide => 999000000
  | .graphiticCarbon | .indiumOxide | .lithium | .neodymium => 999000000
  | .yttrium => 999000000
  | .antimonyTrisulfide => 900000000
  | .antimony => 996500000
  | .barite => 800000000
  | .copperBerylliumMasterAlloy | .cesiumFormateOrCarbonate | .cobaltSulfate | .germaniumTetrachloride => 0
  | .indiumTinOxide | .lithiumCarbonateOrHydroxide | .manganeseSulfate | .steelmakingCoal => 0
  | .nickelSulfate | .ferroniobium | .cadmiumTelluride | .ammoniumParatungstateOrFerrotungsten => 0
  | .ferrovanadiumOrVanadiumPentoxide => 0
  | .ferrochromium => 600000000
  | .cobalt => 996000000
  | .calciumFluorideInFluorspar => 970000000
  | .germanium => 999900000
  | .manganese => 997000000
  | .neodymiumOxide => 995000000
  | .lowAlphaTin => 999900001
  | .yttriumOxide => 999990000

structure MineralGrade where
  product : MineralProduct
  requiredFormAndAssayConfirmed : Bool
  purityPpb : Nat
  alphaMillionths : Option Nat
  deriving Repr, ToJson, FromJson

def mineralPass (g : MineralGrade) :=
  g.requiredFormAndAssayConfirmed && minimumPurity g.product ≤ g.purityPpb &&
    g.purityPpb ≤ 1000000000 &&
    (g.product != .lowAlphaTin || g.alphaMillionths.any (· ≤ 10000))

def mineralRows (input : Option MineralGrade) : CreditRows :=
  let g := input.getD ⟨.aluminum,false,0,none⟩
  let ok := input.isSome && mineralPass g
  let isTin := input.isSome && g.product == .lowAlphaTin
  let anyOf := fun (products : List MineralProduct) =>
    [note (ok && products.contains g.product) "Qualifying form and grade."]
  let grade := fun (p : MineralProduct) =>
    [note (ok && g.product == p) "Statutory product and grade established.",
     countWhen (input.isSome && g.product == p && minimumPurity p > 0) (minimumPurity p)]
  [[note ok "Mineral meets grade and product-form requirements."],
   anyOf [.aluminaFromBauxite,.aluminum],
   grade .aluminaFromBauxite,
   grade .aluminum,
   anyOf [.antimonyTrisulfide,.antimony],
   grade .antimonyTrisulfide,
   grade .antimony,
   grade .barite,
   anyOf [.copperBerylliumMasterAlloy,.beryllium],
   grade .copperBerylliumMasterAlloy,
   grade .beryllium,
   anyOf [.ceriumOxide,.cerium],
   grade .ceriumOxide,
   grade .cerium,
   anyOf [.cesiumFormateOrCarbonate,.cesium],
   grade .cesiumFormateOrCarbonate,
   grade .cesium,
   anyOf [.ferrochromium,.chromium],
   grade .ferrochromium,
   grade .chromium,
   anyOf [.cobaltSulfate,.cobalt],
   grade .cobaltSulfate,
   grade .cobalt,
   anyOf [.dysprosiumIronAlloy,.dysprosium],
   grade .dysprosiumIronAlloy,
   grade .dysprosium,
   anyOf [.europiumOxide,.europium],
   grade .europiumOxide,
   grade .europium,
   anyOf [.calciumFluorideInFluorspar,.fluorspar],
   grade .calciumFluorideInFluorspar,
   grade .fluorspar,
   anyOf [.gadoliniumOxide,.gadolinium],
   grade .gadoliniumOxide,
   grade .gadolinium,
   anyOf [.germaniumTetrachloride,.germanium],
   grade .germaniumTetrachloride,
   grade .germanium,
   grade .graphiticCarbon,
   anyOf [.indiumTinOxide,.indiumOxide,.indium],
   anyOf [.indiumTinOxide,.indiumOxide],
   grade .indiumTinOxide,
   grade .indiumOxide,
   grade .indium,
   anyOf [.lithiumCarbonateOrHydroxide,.lithium],
   grade .lithiumCarbonateOrHydroxide,
   grade .lithium,
   anyOf [.manganeseSulfate,.manganese],
   grade .manganeseSulfate,
   grade .manganese,
   grade .steelmakingCoal,
   anyOf [.neodymiumPraseodymiumOxide,.neodymiumOxide,.neodymium],
   grade .neodymiumPraseodymiumOxide,
   grade .neodymiumOxide,
   grade .neodymium,
   anyOf [.nickelSulfate,.nickel],
   grade .nickelSulfate,
   grade .nickel,
   anyOf [.ferroniobium,.niobium],
   grade .ferroniobium,
   grade .niobium,
   anyOf [.cadmiumTelluride,.tellurium],
   grade .cadmiumTelluride,
   grade .tellurium,
   grade .lowAlphaTin,
   [countWhen (isTin && g.purityPpb > 999900000) g.purityPpb],
   [note (isTin && g.alphaMillionths.any (· ≤ 10000)) "At most 0.01 counts per hour per square centimeter."],
   grade .ammoniumParatungstateOrFerrotungsten,
   grade .ferrovanadiumOrVanadiumPentoxide,
   anyOf [.yttriumOxide,.yttrium],
   grade .yttriumOxide,
   grade .yttrium,
   [note (ok && lastGroup g.product) "At least 99 percent mass purity."],
   grade .arsenic,
   grade .bismuth,
   grade .erbium,
   grade .gallium,
   grade .hafnium,
   grade .holmium,
   grade .iridium,
   grade .lanthanum,
   grade .lutetium,
   grade .magnesium,
   grade .palladium,
   grade .platinum,
   grade .praseodymium,
   grade .rhodium,
   grade .rubidium,
   grade .ruthenium,
   grade .samarium,
   grade .scandium,
   grade .tantalum,
   grade .terbium,
   grade .thulium,
   grade .titanium,
   grade .ytterbium,
   grade .zinc,
   grade .zirconium]

theorem mineral_tin_and_oxide :
    mineralPass ⟨.lowAlphaTin,true,999900000,some 10000⟩ = false ∧
    mineralPass ⟨.lowAlphaTin,true,999900001,some 10000⟩ = true ∧
    mineralPass ⟨.lowAlphaTin,true,999900001,some 10001⟩ = false ∧
    mineralPass ⟨.yttriumOxide,true,999989999,none⟩ = false ∧
    mineralPass ⟨.yttriumOxide,true,999990000,none⟩ = true := by decide +kernel

end TaxLaw.BusinessCreditsLaw
