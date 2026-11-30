import TaxLaw.MarketEntries
import TaxLaw.TransitBonds
import TaxLaw.RegionalFuel
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace TransportVoteData
deriving instance Repr, ToJson, FromJson for FuelSale.RegionalPlan, FuelSale.CityConsent
end TransportVoteData
inductive TransportNeed where
  | streetRepair | publicTransit | transitExpansion | alternatives | safety | efficiency | ada | seismic | intermodal | enhancements | bondService
  deriving Repr, DecidableEq, ToJson, FromJson

structure TransportElection where
  projectNeeds : List TransportNeed := []
  cityVote : California.Date := ⟨2025,1,1⟩
  countyVote : California.Date := ⟨2025,1,1⟩
  finalTaxDay : California.Date := ⟨2025,1,1⟩
  bondMaturity : California.Date := ⟨2025,1,1⟩
  anticipationDelivery : California.Date := ⟨2025,1,1⟩
  anticipationMaturity : California.Date := ⟨2025,1,1⟩
  taxYear : Nat := 0
  ballotYear : Nat := 0
  duration : Nat := 0
  regionalMills : Nat := 0
  countyCents : Nat := 0
  maximumCountyCents : Nat := 0
  fuelUnits : Nat := 0
  contractedSetup : Nat := 0
  contractedAdministration : Nat := 0
  electionCost : Nat := 0
  principal : Nat := 0
  interest : Nat := 0
  setAside : Nat := 0
  proceeds : Nat := 0
  appropriationLimit : Nat := 0
  postConstructionYears : Nat := 0
  estimatedCost : Nat := 0
  bondRateBP : Nat := 0
  maximumInterestBP : Nat := 0
  denomination : Nat := 0
  refinancingPrincipal : Nat := 0
  callPremium : Nat := 0
  expensesOnRefund : Nat := 0
  refundingAccrued : Nat := 0
  oldAccrued : Nat := 0
  authorizedBonds : Nat := 0
  soldBonds : Nat := 0
  notesOutstanding : Nat := 0
  newNotes : Nat := 0
  countySignature : Bool := false
  ceilingStated : Bool := false
  countyVotersApprovedValidlyImposed : Bool := false
  regionalValidApprovalAndImposition : Bool := false
  mtcWithinRegion : Bool := false
  aircraft : Bool := false
  vessel : Bool := false
  cng : Bool := false
  commissionRequested : Bool := false
  consolidatedElection : Bool := false
  separateExactText : Bool := false
  alternativeAtSameElection : Bool := false
  propositionDetailsAndPlanSent : Bool := false
  includeBonds : Bool := false
  voterBondAuthorization : Bool := false
  resolutionAllTerms : Bool := false
  revenuePledged : Bool := false
  priorityRestricted : Bool := false
  datedNumberedRequiredSignaturesSeal : Bool := false
  couponsSigned : Bool := false
  issuerLeftOffice : Bool := false
  countInterestOnNew : Bool := false
  issuedAsBond : Bool := false
  program : Option FuelSale.RegionalPlan := none
  votes : Option FuelSale.CityConsent := none
  countyAgreement : Option FuelSale.CityConsent := none
  deriving Repr, FromJson, ToJson

structure TransportProceeds where
  submitted : Option Bool
  planned : Bool
  mustSubmit : Bool
  countyCents : Option Nat
  regionMills : Option Nat
  totalMills : Option Nat
  withinLimit : Bool
  mayIssue : Bool
  priority : Bool
  refundingAmount : Nat
  noteLimit : Nat
  notePermitted : Bool
  deriving Repr, DecidableEq, ToJson

def regionAndCountyFuel (x : TransportElection) : TransportProceeds :=
  let submission := do
    let a ← x.votes
    let b ← x.countyAgreement
    return FuelSale.countySubmission x.countyVote x.cityVote a b x.countySignature x.ceilingStated
  let planned := x.program.any FuelSale.planOk
  let valid := planned && x.regionalValidApprovalAndImposition
  let county := FuelSale.countyExcise (submission.getD false && x.countyVotersApprovedValidlyImposed)
     x.aircraft x.vessel x.countyCents x.maximumCountyCents x.fuelUnits
  let region := FuelSale.regional valid (x.mtcWithinRegion && !x.cng) x.aircraft
    x.ballotYear x.duration x.taxYear x.regionalMills x.fuelUnits
  let bonded := valid && x.voterBondAuthorization
  let room := FuelSale.defeasedTest x.principal x.interest x.setAside x.proceeds
  let terms := x.resolutionAllTerms && x.postConstructionYears ≤ 3 && x.denomination ≥ 5000 &&
     x.bondRateBP ≤ x.maximumInterestBP && x.bondMaturity.valid && x.finalTaxDay.valid &&
     x.bondMaturity.stamp ≤ x.finalTaxDay.stamp
  { submitted := submission
    planned := planned
    mustSubmit := planned && x.commissionRequested && !x.alternativeAtSameElection
    countyCents := county
    regionMills := region
    totalMills := county.bind fun n => region.map (fun r => r+10*n)
    withinLimit := room
    mayIssue := bonded && room && terms
    priority := bonded && x.revenuePledged && !x.priorityRestricted
    refundingAmount := x.refinancingPrincipal + x.callPremium + x.expensesOnRefund + if x.countInterestOnNew then x.refundingAccrued else x.oldAccrued
    noteLimit := FuelSale.noteCap x.authorizedBonds x.soldBonds x.notesOutstanding
    notePermitted := bonded && FuelSale.mayAnticipate x.newNotes x.authorizedBonds x.soldBonds x.notesOutstanding x.anticipationDelivery x.anticipationMaturity x.issuedAsBond }

def applyRegionAndCountyFuel (x : TransportElection) := some (regionAndCountyFuel x)
def transitPledge (notes : Nat) : TransportElection :=
  {program := some ⟨true,true,[(100,95)],[(100,80)],true,true,true,true⟩
   projectNeeds := [.publicTransit], countySignature := true,ceilingStated := true
   votes := some ⟨3,4,510,1000⟩, countyAgreement := some ⟨3,4,510,1000⟩
   mtcWithinRegion := true, regionalValidApprovalAndImposition := true,
   countyVotersApprovedValidlyImposed := true,voterBondAuthorization := true,
   taxYear := 2025,ballotYear := 2024,duration := 10,regionalMills := 30,
   maximumCountyCents := 4,countyCents := 2,fuelUnits := 1000,
   authorizedBonds := 1000,soldBonds := 400, notesOutstanding := 300, newNotes := notes,
   anticipationMaturity := ⟨2030,1,1⟩,issuedAsBond := true}

theorem transport_vote_and_anticipation :
    (regionAndCountyFuel (transitPledge 300)).totalMills = some 50000 ∧
    (regionAndCountyFuel (transitPledge 300)).notePermitted = true ∧
    (regionAndCountyFuel (transitPledge 301)).notePermitted = false := by decide +kernel

def transportVote8501Rows (x : TransportElection) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let bond := x.regionalValidApprovalAndImposition && x.voterBondAuthorization

  [[ok x.mtcWithinRegion],
   [traceIf x.mtcWithinRegion "Metropolitan Transportation Commission"],
   [ok x.mtcWithinRegion],
   [val bond (x.principal+x.notesOutstanding)]]

def transportVote8503Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let chosen (k : TransportNeed) := ok (x.projectNeeds.contains k)

  [[ok v.planned],
   [ok v.planned],
   [ok (x.program.any (fun z => z.allCounties20Year.all (FuelSale.localShare 95) && z.allCountyFiveYearPeriods.all (FuelSale.localShare 80)))],
   [ok (x.program.any (fun z => z.compatiblePlansConsultationPriorities))],
   [ok (x.program.any (fun z => z.independentlyVerifiedAndReasonablyAvailable))],
   [ok (!x.projectNeeds.isEmpty)],
   [chosen .streetRepair],
   [chosen .publicTransit],
   [chosen .transitExpansion],
   [chosen .alternatives],
   [chosen .safety],
   [chosen .efficiency],
   [chosen .ada],
   [chosen .seismic],
   [chosen .intermodal],
   [chosen .enhancements],
   [chosen .bondService],
   [ok (x.program.any (fun z => z.operatingAndMaintenanceSecured))]]

def transportVote8504Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let regionalRate := ratioIf true x.regionalMills 1000

  [[ok (v.mustSubmit && x.consolidatedElection)],
   [ok x.separateExactText],
   [ok x.separateExactText],
   [regionalRate],
   [val true x.electionCost, traceIf x.regionalValidApprovalAndImposition "Tax proceeds",traceIf (!x.regionalValidApprovalAndImposition) "General transportation planning funds"],
   [ok x.alternativeAtSameElection]]

def transportVote8513Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let regionalRate := ratioIf true x.regionalMills 1000

  [[ok x.includeBonds],
   [ok v.withinLimit,val true (x.principal+x.interest-x.setAside)],
   [ok x.propositionDetailsAndPlanSent],
   [regionalRate],
   [countIf true x.duration],
   [val x.includeBonds x.authorizedBonds],
   [ok x.mtcWithinRegion],
   [val true x.appropriationLimit],
   [ok x.propositionDetailsAndPlanSent]]

def transportVote8514Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.mayIssue],
   [ok x.revenuePledged],
   [ok v.priority]]

def transportVote8516Rows (x : TransportElection) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let bond := x.regionalValidApprovalAndImposition && x.voterBondAuthorization

  [[ok (bond && x.resolutionAllTerms)],
   [ok (x.postConstructionYears ≤ 3)],
   [val bond x.estimatedCost],
   [val bond x.principal],
   [dateIf (x.bondMaturity.stamp ≤ x.finalTaxDay.stamp) x.bondMaturity],
   [ratioIf (x.bondRateBP ≤ x.maximumInterestBP) x.bondRateBP 10000],
   [val (x.denomination ≥ 5000) x.denomination],
   [ok x.resolutionAllTerms],
   [traceIf bond "Resolution may include further authorized terms"]]

def transportVote8520Rows (x : TransportElection) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.datedNumberedRequiredSignaturesSeal],
   [ok x.couponsSigned],
   [ok (x.issuerLeftOffice && x.datedNumberedRequiredSignaturesSeal)]]

def transportVote8524Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let bond := x.regionalValidApprovalAndImposition && x.voterBondAuthorization

  [[traceIf bond "May issue, sell or exchange refunding bonds"],
   [val bond v.refundingAmount],
   [val x.countInterestOnNew x.refundingAccrued],
   [val (!x.countInterestOnNew) x.oldAccrued],
   [ok x.issuedAsBond]]

def transportVote8525Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let bond := x.regionalValidApprovalAndImposition && x.voterBondAuthorization

  [[ok v.notePermitted],
   [traceIf v.notePermitted "Use available funds, then proceeds of next sale"],
   [val bond v.noteLimit],
   [ok x.issuedAsBond]]

def transportVote9501Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let county := v.submitted.getD false && x.countyVotersApprovedValidlyImposed

  [[centProjection v.countyCents (fun z => z)],
   [pay county x.countyCents,traceIf x.cng "Per 100 standard cubic feet"],
   [ok (x.aircraft || x.vessel)]]

def transportVote9502Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let ok (b : Bool) := traceIf b "Applicable"
  let county := v.submitted.getD false && x.countyVotersApprovedValidlyImposed

  [[ok county],
   [ok (v.submitted.any (fun z => z))],
   [ok (FuelSale.inYear x.countyVote x.cityVote)]]

def transportVote9503Rows (x : TransportElection) : TradeRows :=
  let v := regionAndCountyFuel x
  let val (b : Bool) (n : Nat) := valueIf b n
  let county := v.submitted.getD false && x.countyVotersApprovedValidlyImposed

  [[val county x.contractedAdministration],
   [val county x.contractedSetup]]

def regionalTransitBallotCalcRule (k : String) (x : TransportElection) : Option (Resolution TransportProceeds) := do
  guard (["CA:8501@RTC8501.19978781","CA:8503@RTC8503.20021611","CA:8504@RTC8504.199972413","CA:8513@RTC8513.19978781","CA:8514@RTC8514.19978781","CA:8516@RTC8516.19978781","CA:8520@RTC8520.19978781","CA:8524@RTC8524.19978781","CA:8525@RTC8525.19978781","CA:9501@RTC9501.199555539","CA:9502@RTC9502.198210852","CA:9503@RTC9503.198154114"].contains k)
  let r ← applyRegionAndCountyFuel x
  return .onlyWhen true r r

theorem regionalTransitBallotCalc_exact (k : String) (x : TransportElection) (r : TransportProceeds) :
    resolve (regionalTransitBallotCalcRule k) x = some r ↔ permits (regionalTransitBallotCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RegionalTransitBallotQuestion where
  | transportVote8501 (facts : TransportElection)
  | transportVote8503 (facts : TransportElection)
  | transportVote8504 (facts : TransportElection)
  | transportVote8513 (facts : TransportElection)
  | transportVote8514 (facts : TransportElection)
  | transportVote8516 (facts : TransportElection)
  | transportVote8520 (facts : TransportElection)
  | transportVote8524 (facts : TransportElection)
  | transportVote8525 (facts : TransportElection)
  | transportVote9501 (facts : TransportElection)
  | transportVote9502 (facts : TransportElection)
  | transportVote9503 (facts : TransportElection)
  deriving Repr, ToJson, FromJson

def regionalTransitBallotPlan : RegionalTransitBallotQuestion → Plan TradeEffect
  | .transportVote8501 x => ⟨"CA:8501@RTC8501.19978781",transportVote8501Rows x⟩
  | .transportVote8503 x => ⟨"CA:8503@RTC8503.20021611",transportVote8503Rows x⟩
  | .transportVote8504 x => ⟨"CA:8504@RTC8504.199972413",transportVote8504Rows x⟩
  | .transportVote8513 x => ⟨"CA:8513@RTC8513.19978781",transportVote8513Rows x⟩
  | .transportVote8514 x => ⟨"CA:8514@RTC8514.19978781",transportVote8514Rows x⟩
  | .transportVote8516 x => ⟨"CA:8516@RTC8516.19978781",transportVote8516Rows x⟩
  | .transportVote8520 x => ⟨"CA:8520@RTC8520.19978781",transportVote8520Rows x⟩
  | .transportVote8524 x => ⟨"CA:8524@RTC8524.19978781",transportVote8524Rows x⟩
  | .transportVote8525 x => ⟨"CA:8525@RTC8525.19978781",transportVote8525Rows x⟩
  | .transportVote9501 x => ⟨"CA:9501@RTC9501.199555539",transportVote9501Rows x⟩
  | .transportVote9502 x => ⟨"CA:9502@RTC9502.198210852",transportVote9502Rows x⟩
  | .transportVote9503 x => ⟨"CA:9503@RTC9503.198154114",transportVote9503Rows x⟩

abbrev regionalTransitBallotRule := readPlan regionalTransitBallotPlan
theorem regionalTransitBallot_cases (k : String) (x : RegionalTransitBallotQuestion) (v : Judgments TradeEffect) :
    resolve (regionalTransitBallotRule k) x = some v ↔ permits (regionalTransitBallotRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
