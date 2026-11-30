import TaxLaw.BusinessCreditEffects

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

structure CommunityTract where
  metropolitan : Bool
  povertyBps : Nat
  medianFamilyIncome : Nat
  stateOrPossessionMedian : Nat
  metroMedian : Nat
  possession : Bool
  targetedPopulationUnderRegulations : Bool
  untractedEquivalent : Bool
  population : Nat
  designatedZone : Bool
  touchesIndependentlyQualifyingCommunity : Bool
  outMigrationOverTwentyYearsBps : Nat
  deriving Repr, ToJson, FromJson

def highMigration (t : CommunityTract) :=
  !t.metropolitan && t.outMigrationOverTwentyYearsBps ≥ 1000
def nmtcMedianTest (t : CommunityTract) :=
  let base := if t.metropolitan then max t.stateOrPossessionMedian t.metroMedian else t.stateOrPossessionMedian
  let threshold := if highMigration t then 85 else 80
  base > 0 && 100 * t.medianFamilyIncome ≤ threshold * base
def adjacentZone (t : CommunityTract) :=
  t.population < 2000 && t.designatedZone && t.touchesIndependentlyQualifyingCommunity
def lowIncomeTract (t : CommunityTract) :=
  t.povertyBps ≥ 2000 || nmtcMedianTest t || adjacentZone t || t.targetedPopulationUnderRegulations

structure ActiveEnterprise where
  tract : CommunityTract
  eligible1397Trade : Bool
  realPropertyRental : Bool
  substantialImprovements : Bool
  grossIncomeBps : Nat
  substantialLocalProperty : Bool
  substantialLocalServices : Bool
  regulationDeemsGrossIncomeMet : Bool
  nonInventoryCollectiblesBps : Nat
  nonqualifiedFinancialPropertyBps : Nat
  proprietor : Bool
  separatelyTestedTrade : Bool
  deriving Repr, ToJson, FromJson

def communityTrade (b : ActiveEnterprise) :=
  b.eligible1397Trade && (!b.realPropertyRental || b.substantialImprovements)
def activeInCommunity (b : ActiveEnterprise) :=
  lowIncomeTract b.tract && communityTrade b && (b.grossIncomeBps ≥ 5000 || b.regulationDeemsGrossIncomeMet) &&
    b.substantialLocalProperty && b.substantialLocalServices &&
    b.nonInventoryCollectiblesBps < 500 && b.nonqualifiedFinancialPropertyBps < 500

inductive LocalUse where
  | activeInvestmentOrLoan (b : ActiveEnterprise)
  | purchasedLoanFromCde (b : ActiveEnterprise)
  | specifiedServices (t : CommunityTract)
  | qualifiedCdeInvestmentOrLoan
  | other
  deriving Repr, ToJson, FromJson
def qualifiedLocalUse : LocalUse → Bool
  | .activeInvestmentOrLoan b | .purchasedLoanFromCde b => activeInCommunity b
  | .specifiedServices t => lowIncomeTract t
  | .qualifiedCdeInvestmentOrLoan => true
  | .other => false

def localEnterprises (s : List (LocalUse × Nat)) :=
  s.filterMap (fun p =>
    match p.1 with
    | .activeInvestmentOrLoan b | .purchasedLoanFromCde b => some b
    | _ => none)

def qualifiedLocalAmount (assets : List (LocalUse × Nat)) :=
  (assets.map (fun p => if qualifiedLocalUse p.1 then p.2 else 0)).sum

def communityUses (s : List (LocalUse × Nat)) : CreditRows :=
  let firms := localEnterprises s
  let areas := firms.map ActiveEnterprise.tract ++
    s.filterMap (fun p => match p.1 with | .specifiedServices t => some t | _ => none)
  let firm := fun (p : ActiveEnterprise → Bool) => firms.any p
  let tract := fun (p : CommunityTract → Bool) => areas.any p
  let uses := fun (p : LocalUse → Bool) => s.any (fun row => qualifiedLocalUse row.1 && p row.1)
  [[note true "Classify investments separately."],
   [money true (qualifiedLocalAmount s)],
   [note (uses (fun u => match u with | .activeInvestmentOrLoan _ => true | _ => false)) "Investment in or loan to active business."],
   [note (uses (fun u => match u with | .purchasedLoanFromCde _ => true | _ => false)) "Qualifying loan purchased from another CDE."],
   [note (uses (fun u => match u with | .specifiedServices _ => true | _ => false)) "Covered financial counseling or services in low-income communities."],
   [note (uses (fun u => match u with | .qualifiedCdeInvestmentOrLoan => true | _ => false)) "Investment in or loan to CDE."],
   [note (firm activeInCommunity) "At least one qualified active low-income community business."],
   [note (firm (fun b => b.grossIncomeBps ≥ 5000 || b.regulationDeemsGrossIncomeMet)) "At least half local gross income or regulatory equivalent."],
   [note (firm (·.substantialLocalProperty)) "Substantial local use of owned or leased tangible property."],
   [note (firm (·.substantialLocalServices)) "Substantial services by employees in qualifying communities."],
   [note (firm (fun b => b.nonInventoryCollectiblesBps < 500)) "Under five percent non-inventory collectibles by average unadjusted basis."],
   [note (firm (fun b => b.nonqualifiedFinancialPropertyBps < 500)) "Under five percent nonqualified financial property by average unadjusted basis."],
   [note (firm (fun b => b.proprietor && activeInCommunity b)) "Include qualifying proprietorship."],
   [note (firm (fun b => b.separatelyTestedTrade && activeInCommunity b)) "Treat qualifying trade as separately incorporated."],
   [note (firm communityTrade) "Apply modified §1397C(d)."],
   [note (firm (fun b => b.realPropertyRental && b.substantialImprovements && lowIncomeTract b.tract)) "Community real property has substantial improvements."],
   [note true "Disregard §1397C(d)(3)."],
   [note true "Apply location tests to each investment."],
   [note (tract lowIncomeTract) "Qualifying community."],
   [note (tract (fun t => t.povertyBps ≥ 2000)) "At least 20 percent poverty."],
   [note (tract (fun t => !t.metropolitan && nmtcMedianTest t)) "Rural income within statewide limit."],
   [note (tract (fun t => t.metropolitan && nmtcMedianTest t)) "Income at most 80 percent of the higher metropolitan or statewide median."],
   [note (tract (·.possession)) "Use possessionwide median."],
   [note (tract (·.targetedPopulationUnderRegulations)) "Qualifying targeted population under regulations."],
   [note (tract (·.untractedEquivalent)) "Measure equivalent geography where census tracts are absent."],
   [note (tract adjacentZone) "Zone adjacency rule for tracts of fewer than 2,000 inhabitants."],
   [note (tract (·.designatedZone)) "Current empowerment zone designation."],
   [note (tract (·.touchesIndependentlyQualifyingCommunity)) "Contiguous community qualifies independently."],
   [note (tract highMigration) "Use 85 percent of statewide median."],
   [note (tract highMigration) "Net out-migration over twenty census years at least ten percent of starting population."]]

theorem large_financial_holdings_disqualify (b : ActiveEnterprise)
    (tooMuch : b.nonqualifiedFinancialPropertyBps ≥ 500) : activeInCommunity b = false := by
  have h : ¬b.nonqualifiedFinancialPropertyBps < 500 := by omega
  simp [activeInCommunity,h]

end TaxLaw.BusinessCreditsLaw
