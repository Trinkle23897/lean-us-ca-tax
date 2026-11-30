import TaxLaw.MarketEntries
import TaxLaw.HousingOnPublicGround
import TaxLaw.FranchisesAndPublicLeases
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive ExclusiveUse where
  | sole | cotenant | priority | different | diminishing | restricted | unlisted
  deriving Repr, DecidableEq, ToJson, FromJson

structure AirportIndexChange where
  octoberPrior : Nat := 0
  octoberCurrent : Nat := 0
  actualFeeCents : Nat := 0
  capIndexPrior : Nat := 0
  capIndexCurrent : Nat := 0
  deriving Repr, ToJson, FromJson

structure AirportSchedule where
  baseFeeCents : Nat := 0
  disputedEscrow : Nat := 0
  releasedToAirport : Nat := 0
  weightLastFullYear : Nat := 0
  expense1996PPM : Nat := 0
  cap1996BP : Nat := 0
  alternateHistoricalData : Bool := false
  orderedAnnualDataCurrent : Bool := false
  auditedEndYearAnnuity : Bool := false
  comparableForNewOperator : Bool := false
  newOperator : Bool := false
  indices : List AirportIndexChange := []
  deriving Repr, ToJson, FromJson

structure AirportRentValue where
  annualGrossCents : Nat × Nat
  annualNetCents : Nat × Nat
  capRateBP : Nat
  capitalizedDollars : Nat
  deriving Repr, DecidableEq, ToJson

/-- Each annual CPI ratio rounds to .001 percent. The adjusted half fee
    may never exceed half the last full year's actual fee. -/
def airportIndex (p : (Nat × Nat) × Nat) (d : AirportIndexChange) : Option ((Nat × Nat) × Nat) := do
  guard (d.octoberPrior > 0 && d.capIndexPrior > 0)
  let factor := (d.octoberCurrent*100000+d.octoberPrior/2)/d.octoberPrior
  let b := p.1.2*100000
  let a := min (p.1.1*factor) (d.actualFeeCents*b/2)
  let g := Nat.gcd a b
  let rate := 50*((p.2*d.capIndexCurrent+25*d.capIndexPrior)/(50*d.capIndexPrior))
  return ((a/g,b/g), rate)

/-- The weight ratio cancels the original weight. Use the verified last full year
    weight, the 1996 expense ratio and the prescribed term from the agreement. -/
def computedAirportRent (x : Parcel.Airport) (s : AirportSchedule) : Option AirportRentValue := do
  guard (Parcel.airportApplies x && x.conformsB1Through3AndC &&
    s.orderedAnnualDataCurrent && s.auditedEndYearAnnuity && s.expense1996PPM ≤ 1000000 &&
    (!s.newOperator || s.comparableForNewOperator))
  let t := (Parcel.airportTerm x.months1996 x.agreement).2
  guard (t > 0 && t%12 == 0 && s.releasedToAirport ≤ s.disputedEscrow &&
    s.disputedEscrow ≤ s.baseFeeCents && (s.alternateHistoricalData || s.disputedEscrow == 0))
  let initial := ((s.baseFeeCents-s.disputedEscrow+s.releasedToAirport,2),s.cap1996BP)
  let (fee,r) ← s.indices.foldlM airportIndex initial
  let gross := fee.1*s.weightLastFullYear
  let net := gross*(1000000-s.expense1996PPM)
  let denom := fee.2*1000000
  let years := t/12
  let power := (10000+r)^years
  let a := if r == 0 then net*years else net*10000*(power-10000^years)
  let b := 100*denom*(if r == 0 then 1 else r*power)
  return ⟨(gross,fee.2),(net,denom),r,(a+b/2)/b⟩

structure PossessionRecord where
  exclusivity : ExclusiveUse := .sole
  presumptionRebutted : Bool := false
  localBody : Bool := false
  productionLease : Bool := false
  hydrocarbonProfit : Bool := false
  countyElectsSecured : Bool := false
  late : Bool := false
  stillUnpaid : Bool := false
  interestTax : Nat := 0
  accruedCostsAndPenalty : Nat := 0
  annualFranchiseRent : Nat := 0
  intangibleValue : Nat := 0
  assessmentYear : Nat := 2025
  term : Option Parcel.Contract := none
  military : Option RealEstateLaw.ManagedUnit := none
  legacy : Option Parcel.Legacy := none
  franchise : Option Parcel.Franchise := none
  airport : Option Parcel.Airport := none
  costs : Option AirportSchedule := none
  deriving Repr, FromJson, ToJson

structure LeaseAndAssessment where
  militaryBar : Bool
  rentalTaxDueByContractor : Bool
  notifyBy : Option California.Date
  leaseBackBar : Bool
  land : Option Parcel.Notice
  hydrocarbon : Bool
  taxCollection : Option RealEstateLaw.InterestFinding
  transferToUnsecured : Option Nat
  legacyDecision : Option Parcel.LeaseValue
  franchisePresumptionLost : Option Bool
  penalty : Option Nat
  termPresumption : Option (Parcel.Presumption × Nat)
  netRent : Option AirportRentValue
  airportAssessment : Option Nat
  deriving Repr, DecidableEq, ToJson

def leaseAssessment (x : PossessionRecord) : LeaseAndAssessment :=
  let independentUse := x.exclusivity != .unlisted || x.presumptionRebutted
  let military := x.military.any RealEstateLaw.barredByHousing
  let production := x.productionLease || x.legacy.any (·.productionRight)
  let hydrocarbons := production || x.hydrocarbonProfit
  let terms := x.term.map fun c =>
    let land := {c.occupancy with
      namedExclusiveUseOrPresumptionDefeated := independentUse && c.occupancy.namedExclusiveUseOrPresumptionDefeated
      housing107_4Or107_10 := military || c.occupancy.housing107_4Or107_10}
    {c with occupancy := land, taxableTermDollars := if Parcel.interest land then c.taxableTermDollars else 0}
  let notice := (terms.filter fun _ => !hydrocarbons).bind fun c => (Parcel.missing c).toOption
  let secured := (RealEstateLaw.possessionRule "107" (.taxSecurity
    (notice.any (·.possessoryInterest) || x.legacy.any (fun z => z.leaseOutsideAllHydrocarbonRights && z.taxableInterestExemptLand))
    production x.hydrocarbonProfit x.countyElectsSecured x.late x.stillUnpaid)).map (·.result)
  let transfer := secured.any fun z => match z with
    | .secured _ _ _ unpaid => unpaid
    | _ => false
  let air := x.airport.filter Parcel.airportApplies
  let priced := x.costs.bind fun s => air.bind fun a => computedAirportRent a s
  let amount := air.bind fun a => if !a.conformsB1Through3AndC then none
    else if x.costs.isSome then priced.map fun y => min y.capitalizedDollars a.factoredBaseAfterPermittedWeightAdjustment
    else some (Parcel.airportLimit a)
  let wire := x.franchise.filter (·.cable53066OrVideo5840RightOfWay)
  { militaryBar := military
    rentalTaxDueByContractor := x.military.any RealEstateLaw.publicRental
    notifyBy := if x.military.any (·.unaffiliatedOnPrecedingLienDate) then some ⟨x.assessmentYear,2,15⟩ else none
    leaseBackBar := terms.any (fun c => c.occupancy.back.any (fun b => b.monthsObligated ≤ b.totalMonths && Parcel.nonIndependent b))
    land := notice
    hydrocarbon := hydrocarbons
    taxCollection := secured
    transferToUnsecured := if transfer then some (x.interestTax+x.accruedCostsAndPenalty) else none
    legacyDecision := x.legacy.bind fun l => (Parcel.legacy l).toOption
    franchisePresumptionLost := wire.map fun f => !f.usesFranchisePortionAsEconomicRent || f.comparableCombinedSale
    penalty := wire.map RealEstateLaw.franchisePenalty
    termPresumption := air.map fun a => Parcel.airportTerm a.months1996 a.agreement
    netRent := priced
    airportAssessment := amount }

def applyLeaseAssessment (x : PossessionRecord) := some (leaseAssessment x)
def rentalOnBase (staff : Bool) : PossessionRecord :=
  {term := some (Parcel.rent false)
   military := some ⟨true,RealEstateLaw.requirements,true,staff,!staff⟩}

def oilTitle (day : Nat) : PossessionRecord :=
  {legacy := some (Parcel.createdBefore true day false), late := true,
   stillUnpaid := true, interestTax := 12000, accruedCostsAndPenalty := 1300}

def landingLease : PossessionRecord :=
  {airport := some ⟨true,true,2025,true,.writtenOperatingOnly 36,122,true,0,29000⟩,
   costs := some {
     baseFeeCents := 200, cap1996BP := 1000, orderedAnnualDataCurrent := true,
     auditedEndYearAnnuity := true, weightLastFullYear := 10000, expense1996PPM := 200000,
     indices := List.replicate 29 ⟨100,100,200,100,100⟩}}

theorem independent_civilian_rental :
    ((leaseAssessment (rentalOnBase false)).land.map (·.potentialTermRecoveryDollars)) = some 16500 ∧
    ((leaseAssessment (rentalOnBase true)).land.map (·.possessoryInterest)) = some false := by decide +kernel

theorem renewal_before_cutoff :
    ((leaseAssessment (oilTitle 26)).legacyDecision.bind (·.valueUnderLegacyRule)) = some 1124000 ∧
    ((leaseAssessment (oilTitle 27)).legacyDecision.bind (·.valueUnderLegacyRule)) = none ∧
    (leaseAssessment (oilTitle 27)).transferToUnsecured = some 13300 := by decide +kernel

theorem term_floor_and_factored_ceiling :
    (leaseAssessment landingLease).termPresumption = some (.change,60) ∧
    (leaseAssessment landingLease).netRent.map (·.capitalizedDollars) = some 30326 ∧
    (leaseAssessment landingLease).airportAssessment = some 29000 := by decide +kernel

def publicLease107Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let named (u : ExclusiveUse) := ok (x.term.isSome && x.exclusivity == u)

  [[ok (v.land.any (fun z => z.possessoryInterest))],
   [ok (v.land.any (fun z => z.subdivisionALand))],
   [ok (x.term.any (fun z => z.occupancy.claimedLandOrImprovementWithSeparateControlBeyondAgency && !Parcel.excluded z.occupancy && !v.militaryBar))],
   [ok (x.term.any (fun z => z.occupancy.durableReasonablyCertainForDeterminablePeriod))],
   [ok (x.term.any (fun z => z.occupancy.beneficialAndAbleToExcludeInterference))],
   [named .sole],
   [named .cotenant],
   [named .priority],
   [named .different],
   [named .diminishing],
   [named .restricted],
   [traceIf (x.exclusivity == .unlisted && !x.presumptionRebutted) "Presumed nonexclusive"],
   [ok (x.term.any (fun z => z.occupancy.separatelyTaxableImprovementsOnExemptLand))],
   [ok (v.taxCollection.any (fun z => match z with | .secured pi sec _ _ => pi && sec | _ => false))],
   [ok v.hydrocarbon],
   [ok (v.taxCollection.any (fun z => match z with | .secured _ _ pursue _ => pursue | _ => false))],
   [cashProjection v.transferToUnsecured (fun z => z)]]

def publicLease107_1Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let lessee := v.legacyDecision.any (·.under107_1)
  let legacy (b : Bool) := cashProjection ((v.legacyDecision.filter fun _ => b).bind (·.valueUnderLegacyRule)) Int.ofNat

  [[legacy lessee],
   [traceIf lessee "Assess lessee using the same valuation percentage"],
   [ok lessee],
   [ok v.hydrocarbon]]

def publicLease107_2Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let older := v.legacyDecision.any (·.under107_2)
  let legacy (b : Bool) := cashProjection ((v.legacyDecision.filter fun _ => b).bind (·.valueUnderLegacyRule)) Int.ofNat

  [[legacy older],
   [ok older]]

def publicLease107_3Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let revised := v.legacyDecision.any (·.under107_3)
  let legacy (b : Bool) := cashProjection ((v.legacyDecision.filter fun _ => b).bind (·.valueUnderLegacyRule)) Int.ofNat

  [[legacy revised],
   [ok revised],
   [ok (x.legacy.any (fun z => revised && z.created.stamp < Parcel.finalDeLuz))],
   [ok (x.legacy.any (fun z => revised && z.created.stamp >= Parcel.finalDeLuz))],
   [ok (x.legacy.any (fun z => Parcel.secondLoss z || z.previouslyReducedForInclusiveValuationBefore107_3))]]

def publicLease107_4Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let criterion (k : RealEstateLaw.HousingCriterion) := ok (x.military.any fun z => z.criteria.contains k)

  [[ok v.militaryBar],
   [criterion .restrictedAccessMilitaryBaseAndConstructionUnderMilitaryGuidelines],
   [criterion .municipalServicesFromBaseOrDesignatedProvider],
   [criterion .noSeparateSignificantContractorAuthority],
   [criterion .militaryFixesUnitsBedroomsAndMixAndApprovesChanges],
   [criterion .agencyAssignsTenants],
   [criterion .militarySoleFinancingApproval],
   [criterion .militarySetsRent],
   [criterion .militaryControlsRevenueAndPredeterminedFee],
   [criterion .militaryEvictionJurisdiction],
   [criterion .militaryPrescribesUseRules],
   [criterion .militaryMayRemoveOrBar],
   [criterion .accessRestrictionsAuthorized],
   [criterion .taxSavingsGoSolelyToResidentsThroughImprovements],
   [criterion .privatizationInitiativeOrSuccessor],
   [ok v.rentalTaxDueByContractor],
   [ok (x.military.any (fun z => RealEstateLaw.publicRental z))],
   [day v.notifyBy],
   [criterion .restrictedAccessMilitaryBaseAndConstructionUnderMilitaryGuidelines]]

def publicLease107_6Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let disclosure := v.land.any (·.noticeRequired)

  [[ok disclosure],
   [ok (v.land.any (fun z => z.noticeRequired && !z.invalidFromMissingNotice))],
   [ok (x.term.any (fun z => disclosure && !z.actualKnowledgeEstablished))],
   [traceIf disclosure "Proof of counterfactual refusal unnecessary"],
   [ok v.land.isSome],
   [ok (v.land.any (fun z => z.possessoryInterest))],
   [ok (disclosure && x.localBody)],
   [ok (disclosure && !x.localBody)],
   [cashProjection v.land (fun z => z.potentialTermRecoveryDollars)]]

def publicLease107_7Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let wire := v.penalty.isSome

  [[ok wire],
   [traceIf wire "Capitalization of annual rent preferred"],
   [val wire x.annualFranchiseRent, ok (v.franchisePresumptionLost == some true)],
   [ok (x.franchise.any (fun z => wire && z.comparableCombinedSale))],
   [val wire x.intangibleValue],
   [cashProjection v.penalty (fun z => z)]]

def publicLease107_8Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.leaseBackBar],
   [ok (x.term.any (fun z => z.occupancy.back.any (fun b => b.totalMonths > 0 && 85*b.totalMonths ≤ 100*b.monthsObligated && b.monthsObligated ≤ b.totalMonths)))]]

def publicLease107_9Rows (x : PossessionRecord) : TradeRows :=
  let v := leaseAssessment x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let flight (p : Parcel.Presumption) := num ((v.termPresumption.filter fun z => z.1 == p).map Prod.snd)

  [[ok (x.airport.any (fun z => z.publicCertifiedOperatorAdditionalNotExcluded))],
   [ok v.airportAssessment.isSome],
   [fractionProjection v.netRent (fun z => (z.annualGrossCents.1,100*z.annualGrossCents.2))],
   [fractionProjection x.costs (fun z => (z.expense1996PPM,1000000))],
   [fractionProjection v.netRent (fun z => (z.capRateBP,10000))],
   [num (v.termPresumption.map (fun z => z.2))],
   [flight .noChange],
   [flight .presumeChange],
   [flight .change],
   [ok (x.airport.any (fun z => !z.publicCertifiedOperatorAdditionalNotExcluded))],
   [ok (x.costs.any (fun z => z.alternateHistoricalData))],
   [ok (x.costs.any (fun z => v.netRent.isSome && z.alternateHistoricalData))],
   [ok (x.costs.any (fun z => v.netRent.isSome && z.alternateHistoricalData && z.releasedToAirport > 0))],
   [ok v.netRent.isSome],
   [fractionProjection v.netRent (fun z => (z.annualNetCents.1,100*z.annualNetCents.2))],
   [cashProjection v.netRent (fun z => z.capitalizedDollars)],
   [cashProjection v.airportAssessment Int.ofNat, traceIf v.termPresumption.isSome "Weight alone leaves ownership and term intact"]]

def publicPropertyTenureCalcRule (k : String) (x : PossessionRecord) : Option (Resolution LeaseAndAssessment) := do
  guard (["CA:107@RTC107.19961712","CA:107.1@RTC107.1.1970554","CA:107.2@RTC107.2.19671684","CA:107.3@RTC107.3.19671684","CA:107.4@RTC107.4.20103271","CA:107.6@RTC107.6.1996108714","CA:107.7@RTC107.7.2008179197","CA:107.8@RTC107.8.199611691","CA:107.9@RTC107.9.1998851"].contains k)
  let r ← applyLeaseAssessment x
  return .onlyWhen true r r

theorem publicPropertyTenureCalc_exact (k : String) (x : PossessionRecord) (r : LeaseAndAssessment) :
    resolve (publicPropertyTenureCalcRule k) x = some r ↔ permits (publicPropertyTenureCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PublicPropertyTenureQuestion where
  | publicLease107 (facts : PossessionRecord)
  | publicLease107_1 (facts : PossessionRecord)
  | publicLease107_2 (facts : PossessionRecord)
  | publicLease107_3 (facts : PossessionRecord)
  | publicLease107_4 (facts : PossessionRecord)
  | publicLease107_6 (facts : PossessionRecord)
  | publicLease107_7 (facts : PossessionRecord)
  | publicLease107_8 (facts : PossessionRecord)
  | publicLease107_9 (facts : PossessionRecord)
  deriving Repr, ToJson, FromJson

def publicPropertyTenurePlan : PublicPropertyTenureQuestion → Plan TradeEffect
  | .publicLease107 x => ⟨"CA:107@RTC107.19961712",publicLease107Rows x⟩
  | .publicLease107_1 x => ⟨"CA:107.1@RTC107.1.1970554",publicLease107_1Rows x⟩
  | .publicLease107_2 x => ⟨"CA:107.2@RTC107.2.19671684",publicLease107_2Rows x⟩
  | .publicLease107_3 x => ⟨"CA:107.3@RTC107.3.19671684",publicLease107_3Rows x⟩
  | .publicLease107_4 x => ⟨"CA:107.4@RTC107.4.20103271",publicLease107_4Rows x⟩
  | .publicLease107_6 x => ⟨"CA:107.6@RTC107.6.1996108714",publicLease107_6Rows x⟩
  | .publicLease107_7 x => ⟨"CA:107.7@RTC107.7.2008179197",publicLease107_7Rows x⟩
  | .publicLease107_8 x => ⟨"CA:107.8@RTC107.8.199611691",publicLease107_8Rows x⟩
  | .publicLease107_9 x => ⟨"CA:107.9@RTC107.9.1998851",publicLease107_9Rows x⟩

abbrev publicPropertyTenureRule := readPlan publicPropertyTenurePlan
theorem publicPropertyTenure_cases (k : String) (x : PublicPropertyTenureQuestion) (v : Judgments TradeEffect) :
    resolve (publicPropertyTenureRule k) x = some v ↔ permits (publicPropertyTenureRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
