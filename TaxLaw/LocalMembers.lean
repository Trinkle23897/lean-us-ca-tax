import TaxLaw.BoardExchange
namespace TaxLaw.CountyEqualization
open SourceReading Procedure Merchants Lean
structure Candidate where
 financePopulation : Nat
 losAngeles : Bool
 appointmentYear : Nat
 listedCaProfessionMonths : Nat
 caRealEstateMonths : Nat
 currentMember : Bool
 supervisorSupportsKnowledge : Bool
 sinceAssessorEmploymentMonths : Option Nat
 localReductionMonths : Option Nat
 trainedWithinYearOrOnCure : Bool
 missedTrainingAndDaysSinceFormalNotice : Option Nat
 alreadyAssignedHearingStartedBeforeResignation : Bool
 disqualifyingInterest : Bool
 deriving Repr,ToJson,FromJson
def know (x : Candidate) :=
 x.listedCaProfessionMonths ≥ 60 ||
 (if x.financePopulation<200000 then x.supervisorSupportsKnowledge
  else x.currentMember || (x.losAngeles && x.caRealEstateMonths≥60))
def ethicsPeriod (x : Candidate) :=
 if x.losAngeles && x.appointmentYear<2028 then x.localReductionMonths.getD 36 else 36
theorem reduction_expires (x : Candidate) (h : x.appointmentYear≥2028) :
 ethicsPeriod x = 36 := by simp [ethicsPeriod,show ¬x.appointmentYear<2028 by omega]
def reasons (x : Candidate) :=
 !x.trainedWithinYearOrOnCure && x.missedTrainingAndDaysSinceFormalNotice.any (·>60)
structure Eligible where
 nominationExperience : Bool
 employmentRestrictionMet : Bool
 resignedByTraining : Bool
 mayContinueAssignedDespiteResignation : Bool
 recusalRequired : Bool
 deriving Repr,ToJson,DecidableEq
def checkNomination (q : Candidate) : Except String Eligible :=
 if q.appointmentYear < 2025 || ethicsPeriod q < 12 || ethicsPeriod q > 36 then
 .error "请检查当时生效的版本和获准缩短的年限"
 else .ok ⟨know q,q.sinceAssessorEmploymentMonths.all (·≥ethicsPeriod q),reasons q,
   reasons q && q.alreadyAssignedHearingStartedBeforeResignation && !q.disqualifyingInterest,q.disqualifyingInterest⟩
def member (population : Nat) : Candidate :=
 ⟨population,false,2025,59,59,false,true,none,none,true,none,false,false⟩
def countyCreates : Article "CA:1620" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (supervisors,ordinance,countyEqualization) := q
    supervisors && ordinance && countyEqualization)⟩
def boards : Article "CA:1621" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (deemedNecessary,numberedInOrdinance) := q
    deemedNecessary && numberedInOrdinance)⟩
def originalDraw : Article "CA:1622" :=
  ⟨onFacts (fun q : Bool × List Nat × Nat × Nat =>
    let (judgeDraws,nominatedEach,daysAfter,members) := q
    judgeDraws && daysAfter≤60 && nominatedEach.all (fun n => n≥3 && n≤5) && members==3)⟩
def directVote : Article "CA:1622.1" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (ordinance,yes,total) := q
    ordinance && yes≤total && 2*yes>total)⟩
def supervisorService : Article "CA:1622.2" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (servedEqualization,members,desired,remaining) := q
    if servedEqualization && members≤2 then some (min desired remaining) else none)⟩
def temporary : Article "CA:1622.5" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (functioningBoards,unable,alternateAppointed) := q
    (functioningBoards>1, functioningBoards≥1 && unable && alternateAppointed))⟩
def specialPanel : Article "CA:1622.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (personOrFamily16127,three,judicialAlternate,statutoryOtherCountyClerkSelected) := q
    !personOrFamily16127 || (three && (judicialAlternate || statutoryOtherCountyClerkSelected)))⟩
def term : Article "CA:1623" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (original,orderOfSelection) := q
    if !original then some 3 else if orderOfSelection≥1 && orderOfSelection≤3 then some (4-orderOfSelection) else none)⟩
def appoint : Article "CA:1623.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (ordinance,expiryOrVacancy,eligible) := q
    ordinance && expiryOrVacancy && eligible)⟩
def smallCounty : Article "CA:1624" :=
  ⟨direct (fun x : Candidate => x.financePopulation < 200000) know⟩
def deemedResigned : Article "CA:1624.01" :=
  ⟨onFacts reasons⟩
def course : Article "CA:1624.02" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (newMember,successfulBOEOrCounty,coversAssessment,hearing,lawAndRules) := q
    !newMember || (successfulBOEOrCounty && coversAssessment && hearing && lawAndRules))⟩
def largerCounty : Article "CA:1624.05" :=
  ⟨direct (fun x : Candidate => x.financePopulation≥200000) know⟩
def cooling : Article "CA:1624.1" :=
  ⟨onFacts checkNomination⟩
def recuse : Article "CA:1624.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (knowingly,participates,materialConflict) := q
    !(knowingly && participates && materialConflict))⟩
def challenge : Article "CA:1624.4" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool × Bool =>
    let (fileDay,served,answered,denies,decidesOwnCase) := q
    (answered≤max fileDay served +10,!(denies && decidesOwnCase)))⟩
def removal : Article "CA:1625" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (supervisors,forCause) := q
    supervisors && forCause)⟩
def endBoards : Article "CA:1626" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (firstSeptemberMonday,pending) := q
    (firstSeptemberMonday,firstSeptemberMonday && pending))⟩
def increaseBoards : Article "CA:1626.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (existing,ordinance,firstOctoberMonday,termMonths) := q
    existing && ordinance && firstOctoberMonday && termMonths≤36)⟩
def clerk : Article "CA:1628" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (supervisorsClerk,keepsProceedings,sameFunctions) := q
    supervisorsClerk && keepsProceedings && sameFunctions)⟩
def statementFee : Article "CA:1630" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (localRestrictedOwner,requested,granted,reasonableCents) := q
    if localRestrictedOwner && requested && granted then some (min 1000 reasonableCents) else none)⟩
end TaxLaw.CountyEqualization
