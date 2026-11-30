import TaxLaw.FicaRemuneration

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive Jurisdiction3121 where
  | privateEmployer | federal | state | district | guam | americanSamoa
  deriving Repr, BEq, ToJson, FromJson

inductive Break1983 where
  | gap (days : Nat) | transferToInternational | taiwanInstitute
  | uniformedReemployment | tribalReemployment
  deriving Repr, BEq, ToJson, FromJson

def restoresCoverage1983 : Break1983 → Bool
  | .gap days => days < 366
  | _ => true

inductive CivilPosition where
  | ordinary | presidentOrVP | executiveSchedule | noncareerSES
  | presidentialAppointment | federalJudge | congress
  | legislative (lackedSystem1983 : Bool) (laterLumpSum : Bool) (ceasedWithoutPending : Bool)
  | fersElection | foreignServiceElection
  | inmateOrPatient | restrictedStudent | temporaryEmergency | relief
  | electionWorker (annualCents : Nat) | selfEmployedFees | districtBoardFees
  deriving Repr, BEq, ToJson, FromJson

def forcedIn1984 : CivilPosition → List Nat
  | .presidentOrVP => [72]
  | .executiveSchedule => [73,74]
  | .noncareerSES => [73,75]
  | .presidentialAppointment => [73,76]
  | .federalJudge => [77]
  | .congress => [78]
  | .legislative lacked lump ceased =>
    if lacked || lump || ceased then [79,83] ++ (if lacked then [80] else []) ++
      (if lump then [81] else []) ++ (if ceased then [82] else [])
    else []
  | .fersElection => [84,85]
  | .foreignServiceElection => [84,86]
  | _ => []

inductive TransitBody where
  | state | politicalSubdivisions | joint
  deriving Repr, BEq, ToJson, FromJson

structure TransitService where
  operatedBefore1951 : Bool
  acquisition1937to1950 : Bool
  protectedGeneralRetirement1950 : Bool
  firstAcquisitionAfter1950WithoutGeneralRetirement : Bool
  joinedOnLaterAcquisition : Bool
  coveredBeforeAcquisition : Bool
  quartersSinceAcquisition : Nat
  nonspecialGeneralRetirementAtThirdQuarter : Bool
  employer : TransitBody
  deriving Repr, ToJson, FromJson

def transitionsToPublicTransit (t : TransitService) :=
  t.joinedOnLaterAcquisition && t.coveredBeforeAcquisition && t.quartersSinceAcquisition ≥ 3 &&
    !t.nonspecialGeneralRetirementAtThirdQuarter

def transitCovered (t : TransitService) :=
  (t.acquisition1937to1950 && !t.protectedGeneralRetirement1950) ||
    transitionsToPublicTransit t || (!t.operatedBefore1951 && t.firstAcquisitionAfter1950WithoutGeneralRetirement)

structure CivilFica where
  unit : Jurisdiction3121 := .privateEmployer
  role : CivilPosition := .ordinary
  grandfatheredServiceKind1983 : Bool := false
  employedFromDecember1983 : Bool := false
  breaks : List Break1983 := []
  annuityFromCivilServiceFund : Bool := false
  retirementSystemMember : Bool := false
  coveredByUSSystemOtherThanFers : Bool := false
  agreement218 : Bool := false
  guamTemporaryWithoutPlanNotExcluded : Bool := false
  regularBeforeApril1986 : Bool := false
  bonaFideMarch31 : Bool := false
  avoidancePurpose : Bool := false
  terminatedAfterMarch1986 : Bool := false
  transit : Option TransitService := none
  deriving Repr, ToJson, FromJson

def retained1983 (x : CivilFica) :=
  x.employedFromDecember1983 && x.breaks.all restoresCoverage1983

def oldFederalPlan (x : CivilFica) :=
  x.unit == .federal && x.grandfatheredServiceKind1983 &&
    (retained1983 x || x.annuityFromCivilServiceFund) && (forcedIn1984 x.role).isEmpty

def restrictedCivilRole (r : CivilPosition) :=
  r == .inmateOrPatient || r == .restrictedStudent || r == .temporaryEmergency

def lowElection : CivilPosition → Bool
  | .electionWorker n => n < 240000
  | _ => false

def ineligibleLocalService (r : CivilPosition) :=
  r == .relief || r == .inmateOrPatient || r == .temporaryEmergency ||
    lowElection r || r == .selfEmployedFees

def statePayroll (x : CivilFica) := x.unit != .privateEmployer && x.unit != .federal
def regularLocalCoverage (x : CivilFica) :=
  x.agreement218 || x.transit.any transitCovered ||
    x.unit == .americanSamoa || x.unit == .guam ||
    (x.unit == .district && !x.coveredByUSSystemOtherThanFers &&
      !restrictedCivilRole x.role && x.role != .districtBoardFees) ||
    (x.unit == .state && !x.retirementSystemMember && !ineligibleLocalService x.role)

def retained1986 (x : CivilFica) :=
  x.regularBeforeApril1986 && x.bonaFideMarch31 && !x.avoidancePurpose &&
    !x.terminatedAfterMarch1986

def publicSocial (x : CivilFica) :=
  if x.unit == .federal then !(oldFederalPlan x || restrictedCivilRole x.role)
  else !statePayroll x || regularLocalCoverage x

def publicHI (x : CivilFica) :=
  if x.unit == .federal then !restrictedCivilRole x.role
  else publicSocial x || (!retained1986 x && !ineligibleLocalService x.role &&
    !(x.unit == .district && x.role == .restrictedStudent))

def civilCoverageRows (x : CivilFica) : TradeRows :=
  let fed := x.unit == .federal
  let old := oldFederalPlan x
  let history := traceIf (old && retained1983 x) "Continuous covered service since 1983"
  let restored (b : Break1983) := traceIf (old && retained1983 x && x.breaks.contains b) "Service continuity"
  let mandatory (i : Nat) := traceIf (fed && (forcedIn1984 x.role).contains i) "Federal grandfather rule overridden"
  let denied (b : Bool) := traceIf b "Federal exception also excludes Medicare"
  let r := x.role
  let district := x.unit == .district
  let territorial := x.unit == .guam || x.unit == .americanSamoa
  let byState := x.unit == .state
  let exceptCity (p : CivilPosition) := traceIf (district && r == p) "Outside mandatory District coverage"
  let exceptState (b : Bool) := traceIf (byState && b) "Outside mandatory state coverage under (b)(7)(F)"

  List.replicate 3 [traceIf old "Federal service outside OASDI by grandfather rule"] ++
  [[history],
   [traceIf (old && retained1983 x && x.breaks.any (fun b => match b with | .gap _ => true | _ => false)) "Break under 366 days"],
   [restored .transferToInternational],
   [restored .taiwanInstitute],
   [restored .uniformedReemployment],
   [restored .tribalReemployment],
   [traceIf (old && x.annuityFromCivilServiceFund) "Annuity preserves exception"],
   [traceIf (fed && !(forcedIn1984 r).isEmpty) "Mandatory position"],
   [mandatory 72],
   [mandatory 73],
   [mandatory 74],
   [mandatory 75],
   [mandatory 76],
   [mandatory 77],
   [mandatory 78],
   [mandatory 79],
   [mandatory 80],
   [mandatory 81],
   [mandatory 82],
   [mandatory 83],
   [mandatory 84],
   [mandatory 85],
   [mandatory 86],
   [denied (fed && restrictedCivilRole r)],
   [denied (fed && r == .inmateOrPatient)],
   [denied (fed && r == .restrictedStudent)],
   [denied (fed && r == .temporaryEmergency)],
   [traceIf (statePayroll x && !publicSocial x) "Outside OASDI"],
   [traceIf (statePayroll x && x.transit.any transitCovered) "Public transit coverage"],
   [traceIf territorial "Territorial officer or employee"],
   [traceIf (territorial && !x.coveredByUSSystemOtherThanFers) "Territory is payer if outside federal retirement"],
   [traceIf (territorial && !x.coveredByUSSystemOtherThanFers) "Territory is payer if outside federal retirement"],
   [traceIf (district && !x.coveredByUSSystemOtherThanFers && !restrictedCivilRole r && r != .districtBoardFees) "District employees"],
   [exceptCity .inmateOrPatient],
   [exceptCity .restrictedStudent],
   [exceptCity .temporaryEmergency],
   [exceptCity .districtBoardFees],
   [traceIf (x.unit == .guam && x.guamTemporaryWithoutPlanNotExcluded) "Guam is payer for eligible temporary worker"],
   [traceIf x.agreement218 "Federal-state agreement"],
   [traceIf (byState && !x.retirementSystemMember && !ineligibleLocalService r) "Mandatory nonmember coverage"],
   [exceptState (r == .relief)],
   [exceptState (r == .inmateOrPatient)],
   [exceptState (r == .temporaryEmergency)],
   [exceptState (lowElection r)],
   [exceptState (r == .selfEmployedFees)],
   [traceIf (byState && x.retirementSystemMember) "Member of section 218 retirement system"]]

def publicTransitRows (x : CivilFica) : TradeRows :=
  let has (p : TransitService → Bool) := statePayroll x && x.transit.any p
  let transit := traceIf (has transitCovered) "Covered public transportation"
  let incoming := traceIf (has transitionsToPublicTransit) "Employee covered from third following quarter"
  let body (b : TransitBody) := traceIf (has (fun t => t.employer == b)) "Instrumentality is subdivision"

  [[transit],
   [traceIf (has (fun t => t.acquisition1937to1950 && !t.protectedGeneralRetirement1950)) "Pre-1951 transit acquisition"],
   [traceIf (has (fun t => !transitCovered t)) "Transit exception"],
   [traceIf (has (fun t => t.acquisition1937to1950 && t.protectedGeneralRetirement1950)) "Protected system"],
   [traceIf (has (fun t => !t.acquisition1937to1950)) "Check later acquisitions"]] ++
  List.replicate 4 [incoming] ++
  [[traceIf (has (fun t => !t.operatedBefore1951 && t.firstAcquisitionAfter1950WithoutGeneralRetirement)) "New municipal system"]] ++
  List.replicate 3 [checkIf (statePayroll x && x.transit.isSome) "General retirement and taking title or operational possession"] ++
  [[traceIf (statePayroll x && x.transit.isSome) "Subdivision includes controlled instrumentality"],
   [body .state],
   [body .politicalSubdivisions],
   [body .joint],
   [traceIf true "Repealed"]]

def medicareOnlyRows (x : CivilFica) : TradeRows :=
  let localHI := statePayroll x && publicHI x && !publicSocial x
  let exceptHI (b : Bool) := traceIf (statePayroll x && b) "No mandatory extension under (u)(2)(A)"
  let retained := exceptHI (retained1986 x && !publicSocial x)
  let role := x.role

  [[traceIf (x.unit == .federal && publicHI x && !publicSocial x) "HI despite 1983 exception"],
   [traceIf localHI "Mandatory Medicare"],
   [traceIf localHI "Mandatory Medicare"],
   [exceptHI (!publicHI x || x.agreement218)],
   [traceIf x.agreement218 "Use agreement instead"],
   [exceptHI (ineligibleLocalService role || (x.unit == .district && role == .restrictedStudent))],
   [exceptHI (role == .relief)],
   [exceptHI (role == .inmateOrPatient)],
   [exceptHI (role == .temporaryEmergency)],
   [exceptHI (x.unit == .district && role == .restrictedStudent)],
   [exceptHI (lowElection role)],
   [exceptHI (role == .selfEmployedFees)],
   [traceIf (statePayroll x) "Use Social Security Act section 218(b)"]] ++
  List.replicate 7 [retained] ++
  List.replicate 3 [traceIf (statePayroll x && x.regularBeforeApril1986) "Aggregate agencies of each public employer"] ++
  List.replicate 3 [traceIf (publicHI x && !publicSocial x) "Medicare qualified government employment"]

def electionPosition (amount : Nat) : CivilFica := {unit := .state, role := .electionWorker amount}

theorem small_election_covered_on_threshold :
    publicHI (electionPosition 239999) = false ∧ publicSocial (electionPosition 240000) = true ∧
    publicSocial { electionPosition 20000 with agreement218 := true } = true := by decide +kernel
theorem federal_break_window :
    restoresCoverage1983 (.gap 365) = true ∧ restoresCoverage1983 (.gap 366) = false := by decide +kernel
theorem state_pension_worker_owes_medicare :
    publicSocial {unit := .state, retirementSystemMember := true} = false ∧
    publicHI {unit := .state, retirementSystemMember := true} = true := by decide +kernel

end TaxLaw.BusinessCreditsLaw
