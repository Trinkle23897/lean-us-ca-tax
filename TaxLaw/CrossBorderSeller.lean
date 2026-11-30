import TaxLaw.SharedSourceIncome

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (OnSale)

structure AnnualDepreciation where
  adjustment : Nat
  attributedUS : Nat
  predominantUSOrForeign : Option Bool
  statutory168g4 : Bool
  deriving Repr, ToJson, FromJson
def domesticDepreciation (q : AnnualDepreciation) :=
  if q.statutory168g4 then q.attributedUS else
    match q.predominantUSOrForeign with
    | none => q.attributedUS
    | some true => q.adjustment
    | some false => 0
structure PropertySaleSource where
  sale : OnSale
  deductions : List AnnualDepreciation := []
  contingentOnUseOrProductivity : Bool := false
  goodwill : Bool := false
  foreignCorporateStock : Bool := false
  bonaFidePRIndividualStockOfActivePRCorporation : Bool := false
  measuredActivePRShare : Markets.Fraction := ⟨0,1⟩
  treatWhollyOwnedCorporationsAsOne : Bool := false
  treatyGivesForeignSource : Bool := false
  chooseTreaty : Bool := false
  liquidationOfPossessionCorporation : Bool := false
  operatingShareInPossession : Markets.Fraction := ⟨0,1⟩
  section1248And988AmountsRemoved : Bool
  deriving Repr, ToJson, FromJson
def overHalf (p : Markets.Fraction) := p.valid && p.owned*2 > p.total
def qualifiesPR865 (x : PropertySaleSource) :=
  x.bonaFidePRIndividualStockOfActivePRCorporation && overHalf x.measuredActivePRShare
def forcesTreatySource (x : PropertySaleSource) :=
  (x.foreignCorporateStock || (x.sale.kind matches .intangible ..)) &&
    International.incomeUS x.sale > 0 && x.treatyGivesForeignSource && x.chooseTreaty
def possessionLiquidation (x : PropertySaleSource) :=
  x.liquidationOfPossessionCorporation && overHalf x.operatingShareInPossession
def verified865 (x : PropertySaleSource) :=
  let q := x.sale
  International.validPersonalSale q && x.section1248And988AmountsRemoved &&
    (!x.bonaFidePRIndividualStockOfActivePRCorporation ||
      (x.measuredActivePRShare.valid && (q.seller matches .citizenOrResident .. | .nonresidentAlien ..))) &&
    (!x.liquidationOfPossessionCorporation || x.operatingShareInPossession.valid) &&
    ((q.kind matches .intangible (some _)) == (x.contingentOnUseOrProductivity || x.goodwill)) &&
    (!(q.kind matches .affiliateStock ..) || x.foreignCorporateStock) &&
    q.validatedPuertoRicoStockException == qualifiesPR865 x &&
    q.effectiveTreatyElectionOrPossessionLiquidation == (forcesTreatySource x || possessionLiquidation x) &&
    (x.deductions.map (·.adjustment)).sum == q.adjustments &&
    (x.deductions.map domesticDepreciation).sum == q.depreciationUS &&
    x.deductions.all (fun y => y.attributedUS ≤ y.adjustment)

def propertySaleRows (x : PropertySaleSource) : List Finding :=
  let q := x.sale
  let c := q.kind
  let ok := verified865 x
  let home := International.usSeller q
  let usAmount := International.incomeUS q
  let abroad := q.gain-usAmount
  let realized := International.saleSource q
  let recovery := min q.gain q.adjustments
  let recoveredUS := Markets.scaled recovery q.depreciationUS q.adjustments
  let office := ok && International.officePriority q
  let basic := ok && !office
  let inventory := basic && (c matches .inventory ..)
  let dep := basic && q.adjustments > 0
  let intangible := basic && (c matches .intangible ..)
  let affiliate := ok && home && (c matches .affiliateStock ..)
  let active := match c with
    | .affiliateStock true share => overHalf share
    | _ => false
  let residenceRule := basic && ((c matches .ordinary | .intangible none) ||
    ((c matches .affiliateStock ..) && !active))
  let ordinary := residenceRule && !(home && q.attributableForeignOffice && International.paidTen q.gain q.foreignIncomeTaxPaid)
  let exception := ok && qualifiesPR865 x
  let treaty := ok && forcesTreatySource x
  let liquid := ok && possessionLiquidation x
  let shifted := treaty || liquid
  let say := instructionIf ok
  [amountIf ok realized.domestic ++ amountIf ok realized.foreign ++
     reviewIf (!ok) "Check asset type, both offices, treaty election, §1248 or currency characterization and annual depreciation.",
   amountIf (ordinary && home) (q.gain-recovery),amountIf (ordinary && !home) (q.gain-recovery),
   amountIf inventory q.gain,instructionIf inventory "Use the special inventory source rules.",
   amountIf inventory usAmount,amountIf (inventory && (c matches .inventory true ..)) usAmount,
   amountIf dep recovery,amountIf dep recoveredUS,amountIf dep (recovery-recoveredUS),
   amountIf (dep && !intangible) (usAmount-recoveredUS),
   countIf dep x.deductions.length,amountIf dep q.depreciationUS,
   countIf dep (x.deductions.filter (·.statutory168g4)).length,
   countIf dep (x.deductions.filter (fun y => !y.statutory168g4 && y.predominantUSOrForeign == some true)).length,
   countIf dep (x.deductions.filter (fun y => !y.statutory168g4 && y.predominantUSOrForeign == some false)).length,
   amountIf dep q.depreciationUS,say "Trace adjustments reflected in basis.",
   instructionIf dep "Depreciable personal property.",amountIf dep q.adjustments,
   instructionIf dep "Count depreciation, amortization and equivalent deductions.",
   amountIf intangible q.gain,amountIf (intangible && !x.contingentOnUseOrProductivity) (q.gain-recovery),
   amountIf (intangible && x.contingentOnUseOrProductivity) (usAmount-recoveredUS),
   instructionIf intangible "Patent, copyright, process, formula, goodwill, mark, franchise or similar intangible.",
   amountIf (intangible && x.goodwill && !x.contingentOnUseOrProductivity) (usAmount-recoveredUS),
   amountIf (intangible && dep) recovery,instructionIf intangible "Exclude excess gain from inventory sourcing.",
   amountIf (residenceRule && home && !ordinary) (q.gain-recovery),
   amountIf (residenceRule && home && q.attributableForeignOffice) q.foreignIncomeTaxPaid,
   amountIf office usAmount ++ instructionIf (ok && q.exportCorporationTest971) "Ignore the U.S.-office override for §971.",
   instructionIf (ok && (c matches .inventory _ true _)) "Foreign office materially participated in a sale for foreign use.",
   say "Use §864(c)(5) fixed-place and attribution principles.",
   amountIf (affiliate && active) abroad,instructionIf affiliate "U.S. resident sold foreign affiliate stock.",
   instructionIf (affiliate && (c matches .affiliateStock true _)) "Sale where the affiliate actively conducts business.",
   instructionIf (affiliate && active) "More than half from active business there over the measuring period.",
   amountIf (affiliate && active) abroad ++ instructionIf (affiliate && x.treatWhollyOwnedCorporationsAsOne)
     "Aggregate wholly owned direct and indirect subsidiaries.",
   say "Determine residence separately for sales.",say "Check the tax home and legal form.",
   instructionIf (ok && home) "Resident seller.",
   instructionIf (ok && !(q.seller matches .corporationTrustEstate ..)) "Individual seller.",
   instructionIf (ok && (q.seller matches .citizenOrResident false)) "Citizen or resident without a foreign tax home.",
   instructionIf (ok && (q.seller matches .nonresidentAlien true)) "Nonresident alien with a U.S. tax home.",
   instructionIf (ok && (q.seller matches .corporationTrustEstate true)) "U.S. corporation, trust or estate.",
   instructionIf (ok && !home) "Nonresident seller.",
   amountIf (ok && !exception && (q.seller matches .citizenOrResident true)) q.foreignIncomeTaxPaid ++
     instructionIf (home && (q.seller matches .citizenOrResident true)) "Foreign tax below 10% of gain.",
   instructionIf exception "Puerto Rico stock exception to foreign tax threshold.",
   instructionIf (ok && x.bonaFidePRIndividualStockOfActivePRCorporation) "Full-year bona fide resident and active business in Puerto Rico.",
   ratioIf exception x.measuredActivePRShare.owned x.measuredActivePRShare.total,
   instructionIf (exception && x.treatWhollyOwnedCorporationsAsOne) "Aggregate wholly owned companies.",
   amountIf shifted (if liquid then q.gain else usAmount),amountIf shifted realized.foreign,
   instructionIf shifted "Separate §§904(a)–(c), 907 and 960 computation on the covered gain.",
   instructionIf shifted "Covered gain.",amountIf treaty usAmount,
   instructionIf treaty "Otherwise U.S. stock or intangible gain.",
   instructionIf (ok && x.treatyGivesForeignSource) "Treaty sources outside the United States.",
   instructionIf (ok && x.chooseTreaty) "Taxpayer chose treaty resourcing.",
   amountIf liquid q.gain,instructionIf (ok && x.liquidationOfPossessionCorporation) "Corporation organized in a possession.",
   ratioIf liquid x.operatingShareInPossession.owned x.operatingShareInPossession.total,
   say "Use statutory definitions.",instructionIf inventory "§1221(a)(1) property.",
   say "Include exchanges and dispositions.",say "Possessions treated as foreign countries.",
   instructionIf affiliate "Use §1504(a) ignoring §1504(b).",
   say "Determine at partner level, subject to regulations.",say "Apply implementing rules.",
   say "Source losses under the prescribed loss rules.",say "Apply prescribed derivative rules.",
   say "Check prescribed exceptions for §§931 and 933.",say "Apply §1248 dividend characterization first.",
   say "Use §988 for covered foreign currency items."]

def taxHomeSeller (tax : Nat) : PropertySaleSource :=
  {sale := ⟨.citizenOrResident true,92000,tax,false,false,false,false,.ordinary,0,0,false⟩,
   section1248And988AmountsRemoved := true}
def soldFactoryMachine : PropertySaleSource :=
  {sale := ⟨.corporationTrustEstate true,92000,0,false,false,false,false,
            .tangibleDepreciated ⟨1,2⟩,45000,30000,false⟩,
   deductions := [⟨30000,17000,some true,false⟩,⟨15000,6000,some false,false⟩],
   section1248And988AmountsRemoved := true}
theorem personal_sale_tax_threshold :
    International.incomeUS (taxHomeSeller 9199).sale = 92000 ∧
    International.incomeUS (taxHomeSeller 9200).sale = 0 ∧
    verified865 soldFactoryMachine = true ∧ International.incomeUS soldFactoryMachine.sale = 53500 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
