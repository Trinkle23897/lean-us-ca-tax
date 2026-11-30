import TaxLaw.CoalAwards

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive GasIndustry where
  | chemicals | fertilizer | glass | steel | petroleum | forest | farms | liquids | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive GasInput where
  | coal | residue | plantWaste | millByproduct | forestry | recycledPaper | otherRecovered | other
  deriving Repr, DecidableEq, ToJson, FromJson

def gasBiomass (f : GasInput) :=
  f == .plantWaste || f == .millByproduct || f == .forestry
def qualifyingGasInput (f : GasInput) :=
  gasBiomass f || f == .coal || f == .residue || f == .otherRecovered

structure GasAward where
  project : ProjectAward
  domesticProjectAndApplication : Bool
  use : GasIndustry
  feed : GasInput
  recoversSolidOrLiquidSynthesisGas : Bool
  requiredProperty : Bool
  approvedCaptureCapacity : Bool
  supplementalRound : Bool
  sequesteredBps : Nat
  attainedAndMaintained : Bool
  financiallyViable : Bool
  oversightInformation : Bool
  marketContractsOrIntent : Bool
  specifiedFeedBps : Nat
  competentTeam : Bool
  otherCriteria : Bool
  educationalPartnership : Bool
  sameInvestment48A : Bool
  move : Option Relocation
  usedBefore2025 : Nat
  deriving Repr, ToJson, FromJson

def authorizedGasDate (d : Date) :=
  d.valid && 20051001 ≤ d.stamp && d.stamp ≤ 20150930
def gasKnown (x : GasAward) :=
  awardKnown x.project && x.specifiedFeedBps ≤ 10000 && x.sequesteredBps ≤ 10000
def awardEvidence (x : GasAward) :=
  x.financiallyViable && x.oversightInformation && x.marketContractsOrIntent &&
    x.specifiedFeedBps ≥ 9000 && x.competentTeam && x.otherCriteria
def domesticGas (x : GasAward) := x.domesticProjectAndApplication && x.use != .other
def gasEligibility (x : GasAward) :=
  let p := x.project
  gasKnown x && authorizedProject p && authorizedGasDate p.certificationIssued &&
    byAnniversary p.accepted p.placed 84 && p.assetService.year == p.placed.year &&
    p.designatedInvestment ≤ 650000000 && p.depreciable && (p.builtByClaimant || p.originalUseAcquisition) &&
    x.requiredProperty && domesticGas x && qualifyingGasInput x.feed && x.recoversSolidOrLiquidSynthesisGas &&
    awardEvidence x && (!x.supplementalRound || x.sequesteredBps ≥ 7500) &&
    x.move.all authorizeMove && !x.sameInvestment48A
def earnedGasProject (x : GasAward) :=
  if gasEligibility x then certifiedAmount x.project (if x.supplementalRound then 30 else 20) else 0
def gasRecapture (x : GasAward) :=
  x.project.timelySurvivingAgencyAward && x.supplementalRound && !x.attainedAndMaintained
def unusedGas (x : GasAward) :=
  let y := x.project.placed.year
  if y < 2025 && 2025 ≤ y+20 && !gasRecapture x then earnedGasProject x-x.usedBefore2025 else 0

def gasPlantRows (x : GasAward) : CreditRows :=
  let p := x.project
  let ok := gasKnown x
  let live := gasEligibility x
  let amount := earnedGasProject x
  let say := fun (b : Bool) (s : String) => [note b s]
  let source := fun (f : GasInput) => [money (live && x.feed == f) amount]
  let industry := fun (c : GasIndustry) => [money (live && x.use == c) amount]
  [[money ok amount, countWhen ok p.placed.year, money (live && !gasRecapture x) (unusedGas x),
    note ok "Credit, originating service year, and surviving unused amount before §38.",
    requireReview (!ok || x.usedBefore2025 > amount) "Reconcile basis, allocations and prior claims."]] ++
  fossilPropertyRows p live ++
  [say ok "Apply gasification project definitions.",
   say live "Qualified domestic project.",
   say (qualifyingGasInput x.feed && x.recoversSolidOrLiquidSynthesisGas) "Uses gasification technology.",
   say (domesticGas x) "Eligible domestic application.",
   [money live p.designatedInvestment,money (ok && p.designatedInvestment > 650000000) 0],
   say x.recoversSolidOrLiquidSynthesisGas "Recover feedstock value as synthesis gas principally comprising carbon monoxide and hydrogen.",
   [money (live && x.requiredProperty) (eligibleBasis p)],
   say (gasBiomass x.feed) "Qualifying biomass.",
   source .plantWaste, source .millByproduct, source .forestry,
   say (x.feed == .recycledPaper) "Commonly recycled paper excluded from biomass.",
   say x.approvedCaptureCapacity "Design accommodates carbon capture equipment.",
   say (x.feed == .coal) "Anthracite, bituminous, subbituminous, lignite or peat.",
   say (domesticGas x) "Project and principal application are domestic.",
   industry .chemicals, industry .fertilizer, industry .glass, industry .steel, industry .petroleum,
   industry .forest, industry .farms, industry .liquids,
   say (x.feed == .residue) "Carbonized petroleum residue.",
   [money ok 600000000,note ok "Total national credit authority."],
   [money (ok && !x.supplementalRound) 350000000],
   [money (ok && x.supplementalRound) 250000000,rateWhen x.supplementalRound 7500],
   [clause (authorizedGasDate p.certificationIssued) False (.date p.certificationIssued),
    money (ok && !authorizedGasDate p.certificationIssued) 0,
    note ok "Notice 2009-23 requires placement within seven years of acceptance."],
   say (awardEvidence x) "Award criteria documented.",
   say x.financiallyViable "Viable without additional federal project funding.",
   say x.oversightInformation "Provides Treasury expenditure oversight information.",
   say x.marketContractsOrIntent "Market documented by contracts or written customer intent.",
   [rateWhen ok x.specifiedFeedBps, money (ok && x.specifiedFeedBps < 9000) 0],
   say x.competentTeam "Competence in construction and operations.",
   say x.otherCriteria "Other published criteria met.",
   say ok "Competitive priorities.",
   [rateWhen ok x.sequesteredBps],
   say x.educationalPartnership "Research partnership with an eligible institution.",
   [money x.sameInvestment48A 0],
   [requireReview (gasRecapture x) "Determine §48B(f) recapture and restore prior return balances."]]

def priorGas (extraDay : Bool) : GasAward :=
  let finish := Date.mk 2021 4 (if extraDay then 7 else 6)
  let p := {testAward with
    submitted := ⟨2013,10,1⟩,accepted := ⟨2014,4,6⟩,evidenceFiled := ⟨2014,4,6⟩,
    certificationIssued := ⟨2014,4,6⟩,placed := finish,assetService := finish,noticeOfService := none}
  ⟨p,true,.steel,.coal,true,true,true,true,7500,true,true,true,true,9000,true,true,true,false,none,30000⟩

theorem seven_year_gasification_window :
    unusedGas (priorGas false) = 24000 ∧ earnedGasProject (priorGas true) = 0 ∧
    unusedGas {(priorGas false) with sameInvestment48A := true} = 0 ∧
    unusedGas {(priorGas false) with attainedAndMaintained := false} = 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
