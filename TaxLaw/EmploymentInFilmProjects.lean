import TaxLaw.ScreenProductionExpenses

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Incentives StateCreditLaw

def qualifiedVendorUplift (p : Program) (x : LightAndCamera) :=
  if p == .third || p == .fourth then 7*x.ledger.thirdPartyCaliforniaVisual else 0

def preUpliftCredit (p : Program) (x : LightAndCamera) :=
  let c := x.project.charges
  DRD.ratio (filmBase p c.typeOfWork) 100 (min c.qualified (screenExpenseCeiling p x))

/-- Cross multiplication keeps a strict 10%, 20% or 30% test exact. -/
def jobsPenalty (p : Program) (x : LightAndCamera) : Nat × Nat × Bool :=
  let a := x.application
  let finalWages := 10*includedScreenWages x.ledger+qualifiedVendorUplift p x
  let old := 10*a.estimatedJobsWagesIncludingAllowedVendorAdjustment*preUpliftCredit p x
  let short := old-finalWages*a.estimatedCreditBeforeUplifts
  if p == .first || x.stage.isSome || a.reasonableCauseFound || old == 0 then (0,1,false)
  else if p == .second && x.screen.format == .independent then
    if 10*short > 3*old then (min (10*old) (10*short+old),10*old,false) else (0,1,false)
  else (if 10*short > old then short else 0,old,5*short > old)

def careerRate (p : Program) (x : LightAndCamera) :=
  if p != .fourth then 0
  else if x.screen.format == .independent then 25 else
    50+25*min (min 2 (x.grantRound.fiscalYear-2027)) x.application.trainingFeeAnnualIncreases

def screenBonus (p : Program) (x : LightAndCamera) :=
  let count := x.application.supplementedCrewWithTrainees
  if p == .fourth && 1 ≤ count && count ≤ 4 then min 200 x.application.trainingUpliftBP else 0

def recurringFilmAmount (x : LightAndCamera) :=
  DRD.ratio (100+3*x.screen.yearsSinceInitialAllocation) 100 x.screen.priorAnnualAward

def studioWorkplanException (x : LightAndCamera) :=
  x.screen.priorAnnualAward > 0 && x.application.successorAfterExhaustionOrSixthYear &&
    x.application.recurringStudioCompliedWithPriorWorkplan

def filmDiversityAward (x : LightAndCamera) :=
  studioWorkplanException x || (x.project.charges.diversityAwardByCFC &&
    x.application.workplanChecklist && x.application.submittedPlanWithinThirtyDaysAndBothAssessments)

def filmPreliminary (p : Program) (x : LightAndCamera) :=
  let c := x.project.charges
  let adjusted := {c with diversityAwardByCFC := filmDiversityAward x}
  let full := DRD.ratio (10000+screenBonus p x) 10000 (creditPreview p adjusted)
  if p == .fourth && x.screen.priorAnnualAward > 0 then min full (recurringFilmAmount x) else full

def productionsCertified (p : Program) (x : LightAndCamera) : Option Nat := do
  guard (completeScreenCosts p x)
  let c := x.project.charges
  if let some item := x.stage then
    let s := item.request
    guard (s.yearBeginning == x.certificateYear && s.studio.allocationDate.stamp ≤ x.certificateDate.stamp &&
      s.role == c.typeOfWork && s.studio.qualifyingStageWages ≤ includedScreenWages x.ledger)
    let cap ← studioSeasonCredit item
    let eligible := min c.qualified (screenExpenseCeiling p x)
    let computed := DRD.ratio cap.2.1 100 eligible
    let afterMaintenance := maintenance s.studio.qualifyingMaintenanceBP computed
    return min c.certified (min cap.2.2 afterMaintenance)
  guard (p == .first || x.application.estimatedCreditBeforeUplifts > 0)
  let loss := jobsPenalty p x
  let net := DRD.ratio (loss.2.1-loss.1) loss.2.1 (filmPreliminary p x)
  return min c.certified net

def screenOwnership (corp : Bool) (p : Program) (x : LightAndCamera) : Option Nat := do
  let base ← productionsCertified p x
  guard (x.shareBP ≤ 10000 && (corp || x.owner != .sEntity))
  guard (x.owner != .unrelatedBuyer || x.screen.format == .independent)
  let available := DRD.ratio x.shareBP 10000 base
  -- FTB 3541 distinguishes the soundstage credit from ordinary Program 3.0.
  let share := if x.owner != .sEntity then available
    else if x.stage.isSome then DRD.ratio 1 3 available else 0
  let old := p == .first || p == .second
  let relief := x.protectedLLC.any (fun t => t.program == p && protectAssignment t == some true &&
    t.assignedAndClaimed ≥ x.assigned && x.creditYear == t.yearBegan.year)
  if 0 < x.assigned then
    guard (corp && x.owner != .unrelatedBuyer && x.affiliateTestAndReportingMet &&
      (!old || x.taxLiability < share || relief))
  if let some s := x.sold then
    guard (x.screen.format == .independent && x.owner != .unrelatedBuyer &&
      (independentSale s).1 && !s.duplicateClaimed)
  let sold := (x.sold.map (·.proposed)).getD 0
  guard (x.alreadyUsed+x.assigned+sold ≤ share)
  return share-x.assigned-sold

def filmParticipants (corp : Bool) (x : LightAndCamera) :=
  if corp then x.participants ++ x.participatingAffiliates else x.participants

def filmUseAfterSales (corp : Bool) (p : Program) (x : LightAndCamera) : Option CarryResult := do
  guard x.election.isNone
  let own ← screenOwnership corp p x
  currentFilm p ⟨x.certificateYear,x.creditYear,own,x.alreadyUsed,min x.taxLiability x.currentRoom,
    x.stage.isSome,filmParticipants corp x,true⟩

def ordinaryFilmProject (p : Program) : LightAndCamera :=
  let y := launch p
  let cost := 8000000
  let estBase := if p == .fourth then 2800000 else 2000000
  ⟨independentAward cost,⟨.independent,1,94,94,true,false,false,8200,0,0,0⟩,
   ⟨5000000,100000,50000,50000,0,0,0,0,0,0,0,600000,0,2800000,0⟩,
   ⟨5200000,estBase,50,0,false,true,true,true,0,0,0,true,false,true,false,false⟩,
   ⟨y,0,0,0,0,0,0,0,false,0⟩,none,y,⟨y,12,1⟩,.sole,10000,none,0,false,none,
   0,y,450000,450000,[],[],none,true,500000000,0⟩
end TaxLaw.CorporateEarningsLaw
