import TaxLaw.MineSafetyCosts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive MediaType where
  | film | episodicTV | play | sound
  deriving Repr, DecidableEq, ToJson, FromJson

structure TheaterRun where
  liveScriptedPlayTaxablePresenter : Bool := false
  capacities : List Nat := []
  weeks : Nat := 0
  taxYearMonths : Nat := 12
  multipleSameEligibleTaxpayer : Bool := false
  allPhasesSeparateActivities : Bool := false
  initialStaging : Bool := false
  laterBySameProducer : Bool := false
  simultaneousDifferentLocationsOutsideSingleTour : Bool := false
  deriving Repr, ToJson, FromJson

def separatePhase (s : TheaterRun) :=
  s.allPhasesSeparateActivities && (s.initialStaging || s.laterBySameProducer)
def separateRuns (s : TheaterRun) :=
  s.multipleSameEligibleTaxpayer && (separatePhase s || s.simultaneousDifferentLocationsOutsideSingleTour)
def venueMaximum (s : TheaterRun) :=
  if !separateRuns s && s.weeks*12 ≤ 10*s.taxYearMonths then 6500 else 3000
def venueTest (s : TheaterRun) :=
  s.taxYearMonths > 0 && s.taxYearMonths ≤ 12 && s.liveScriptedPlayTaxablePresenter &&
  2 * (s.capacities.filter (fun seats => seats ≤ venueMaximum s)).length > s.capacities.length

structure MediaProduction where
  kind : MediaType
  firstProductionDay : Date
  endOfCommencementYear : Date
  aggregatesAndGroupAllocationConfirmed : Bool
  timelyElectionFirstCostYear : Bool
  revokedWithConsent : Bool := false
  otherwiseEligibleCostThisYear : Nat
  earlierCostSameProduction : Nat := 0
  currentSoundCostsAlreadyCountedElsewhere : Nat := 0
  additionalGroupOrPassThroughRoom : Option Nat := none
  significant45D : Bool := false
  significantDeltaDistress : Bool := false
  covered168f3 : Bool := false
  episode : Nat := 0
  records2257OrLiveExcludedConduct : Bool := false
  totalCompExcludingParticipationsResiduals : Nat := 0
  usProductionStaffServicesOutOfTotal : Nat := 0
  performance : TheaterRun := {}
  recording101ProducedAndRecordedUS : Bool := false
  deriving Repr, ToJson, FromJson

def compensationTest (m : MediaProduction) :=
  let total := m.totalCompExcludingParticipationsResiduals
  0 < total && m.usProductionStaffServicesOutOfTotal ≤ total &&
    total*3 ≤ 4*m.usProductionStaffServicesOutOfTotal
def mediaYear (m : MediaProduction) :=
  m.firstProductionDay.valid && m.endOfCommencementYear.valid &&
    m.firstProductionDay.stamp ≤ m.endOfCommencementYear.stamp &&
    m.firstProductionDay.stamp ≤ 20251231 &&
    (m.kind != .sound || 20250704 < m.endOfCommencementYear.stamp)
def screenProduction (m : MediaProduction) := m.kind == .film || m.kind == .episodicTV
def firstEpisodes (m : MediaProduction) := m.kind == .episodicTV && 1 ≤ m.episode && m.episode ≤ 44
def mediaEligible (m : MediaProduction) :=
  if m.kind == .sound then m.recording101ProducedAndRecordedUS
  else compensationTest m && !m.records2257OrLiveExcludedConduct &&
    if screenProduction m then m.covered168f3 && (m.kind == .film || firstEpisodes m)
    else venueTest m.performance
def mediaCap (m : MediaProduction) :=
  if m.kind == .sound then 150000
  else if m.significant45D || m.significantDeltaDistress then 20000000 else 15000000
def productionRoom (m : MediaProduction) :=
  let allYears := mediaCap m - m.earlierCostSameProduction
  if m.kind == .sound then min allYears (150000-m.currentSoundCostsAlreadyCountedElsewhere)
  else allYears
def mediaTaken (m : MediaProduction) :=
  mediaYear m && mediaEligible m && m.aggregatesAndGroupAllocationConfirmed &&
    m.timelyElectionFirstCostYear && !m.revokedWithConsent
def mediaExpense (m : MediaProduction) :=
  if mediaTaken m then
    min m.otherwiseEligibleCostThisYear (min (productionRoom m)
      (m.additionalGroupOrPassThroughRoom.getD (mediaCap m)))
  else 0

theorem both_recording_caps (m : MediaProduction) (kind : m.kind = .sound) :
    mediaExpense m ≤ 150000 - m.earlierCostSameProduction ∧
    mediaExpense m ≤ 150000 - m.currentSoundCostsAlreadyCountedElsewhere := by
  simp [mediaExpense,productionRoom,mediaCap,kind]
  split <;> omega

def mediaRows (m : MediaProduction) : List EstimateLine :=
  let visual := m.kind != .sound
  let series := m.kind == .episodicTV
  let stage := m.kind == .play
  let performance := m.performance
  let uplift := visual && (m.significant45D || m.significantDeltaDistress)
  let separate := stage && separateRuns performance
  let active := mediaTaken m
  [baseLine active (mediaExpense m) ++
     missingEstimate (!m.aggregatesAndGroupAllocationConfirmed) "Verify cost years, eligible production, aggregation and cost allocation.",
   baseLine (visual && !uplift) 15000000,
   taxLine uplift "Significant production cost in a designated class of area.",
   taxLine (visual && m.significant45D) "Eligible low-income community.",
   taxLine (visual && m.significantDeltaDistress) "Eligible Delta Regional Authority area.",
   baseLine uplift 20000000,baseLine (!visual) (productionRoom m),
   taxLine active "No additional depreciation or amortization of the elected basis.",
   taxLine m.timelyElectionFirstCostYear "Elect in the required manner by the extended first-cost-year due date.",
   taxUnless m.timelyElectionFirstCostYear m.revokedWithConsent "Consent required to revoke.",
   taxLine (screenProduction m) "Apply screen-production tests.",
   taxLine (screenProduction m && mediaEligible m) "Screen production meets the property and pay tests.",
   taxLine (screenProduction m && m.covered168f3) "Section 168(f)(3) property.",
   taxLine series "Television series.",numbers series m.episode,
   taxUnless series (!firstEpisodes m) "Separate eligible episode within the first 44.",
   taxLine (screenProduction m && m.records2257OrLiveExcludedConduct) "Required records exclude this production.",
   taxLine (visual && compensationTest m) "Domestic compensation is at least 75%.",
   baseLine visual m.usProductionStaffServicesOutOfTotal,
   baseLine visual m.totalCompExcludingParticipationsResiduals,
   taxLine stage "Apply theatrical tests.",taxLine (stage && mediaEligible m) "Qualified live production.",
   numbers (stage && venueTest performance) (venueMaximum performance),
   taxLine separate "Separate units of live production.",
   taxLine (stage && performance.multipleSameEligibleTaxpayer) "Same taxpayer eligible.",
   taxLine separate "Eligible phases or simultaneous productions.",
   taxLine (separate && separatePhase performance) "Distinct phases.",
   taxLine (separate && performance.simultaneousDifferentLocationsOutsideSingleTour) "Separate stagings outside a single tour.",
   taxLine separate "Apply the limits separately to each unit.",
   taxLine (stage && performance.allPhasesSeparateActivities) "Treat each phase as a separate activity for all purposes.",
   taxLine (separate && separatePhase performance && performance.initialStaging) "Initial phase.",
   taxLine (separate && separatePhase performance && performance.laterBySameProducer) "Later staging or tour.",
   numbers (stage && venueMaximum performance == 6500 && venueTest performance) 6500,
   numbers (stage && performance.taxYearMonths < 12) (performance.weeks*12) ++
     taxLine (stage && performance.taxYearMonths < 12) "Divide these week-months by the tax-year month count.",
   taxLine (stage && m.records2257OrLiveExcludedConduct) "Exclude this live production.",
   taxLine (!visual && m.recording101ProducedAndRecordedUS && mediaYear m) "Qualified domestic sound recording.",
   taxLine active "Apply controlled-group, entity/owner, trust and beneficiary limits under §194 principles.",
   taxLine (m.firstProductionDay.stamp > 20251231) "Commencement after sunset."]

def albumProduction : MediaProduction :=
  {kind:=.sound,firstProductionDay:=⟨2025,1,3⟩,endOfCommencementYear:=⟨2025,12,31⟩,
   aggregatesAndGroupAllocationConfirmed:=true,timelyElectionFirstCostYear:=true,
   otherwiseEligibleCostThisYear:=100000,currentSoundCostsAlreadyCountedElsewhere:=80000,
   recording101ProducedAndRecordedUS:=true}

theorem year_end_of_recording_controls :
    mediaExpense albumProduction = 70000 ∧
    mediaExpense {albumProduction with endOfCommencementYear:=⟨2025,7,4⟩} = 0 ∧
    mediaExpense {albumProduction with endOfCommencementYear:=⟨2025,7,5⟩} = 70000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
