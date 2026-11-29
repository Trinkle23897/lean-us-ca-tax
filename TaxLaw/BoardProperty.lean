import TaxLaw.BoardPetition
namespace TaxLaw.BoardRoll
open SourceReading Procedure Merchants Lean
def electric (fiscalYear kw : Nat) (electricalCompany purpaSmallOrCoGeneration
 unusualPowerExemptWholesale : Bool) :=
 fiscalYear ≥ 2003 && kw≥50000 && electricalCompany &&
  !purpaSmallOrCoGeneration && !unusualPowerExemptWholesale
inductive RollKind where | unitary | operating | other
 deriving DecidableEq
def rollClass (boardValuesAsUnit operatingByOwnerAndRegulator railway : Bool) :=
 if boardValuesAsUnit then RollKind.unitary else
 if operatingByOwnerAndRegulator && !railway then .operating else .other
theorem railway_two_kinds (u o : Bool) : rollClass u o true ≠ .operating := by
 cases u <;> simp [rollClass]
def transmit (year : Nat) (estimate specialDistrict : Bool) :=
 (California.Date.mk year 7 (if estimate then 15 else 31),
  if year≥2007 && specialDistrict then "revenue district" else "ordinary geography")
def statement (requested covered swornOnForm corporation officer designatedInWriting : Bool) :=
 !(requested && covered) || (swornOnForm && (!corporation || officer || designatedInWriting))
def destroyAllowed (elapsedYears : Nat) (copyAvailable : Bool) :=
 elapsedYears ≥ 6 || (elapsedYears ≥ 3 && copyAvailable)
def annual : Article "CA:721" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (inState,taxable,boardXIII19) := q
    inState && taxable && boardXIII19)⟩
def generator : Article "CA:721.5" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool × Bool =>
    let (fy,kw,qualifyingOwnerOrOperator,purpa,wholesale) := q
    electric fy kw qualifyingOwnerOrOperator purpa wholesale)⟩
def stateValue : Article "CA:722" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (stateAssessed,fy,janFMV) := q
    if stateAssessed then some (California.Date.mk fy 1 1,(1:Nat),janFMV) else none)⟩
def newJurisdiction : Article "CA:722.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (stateRealBecomesLocal,supplemental75,acquiredWithinTimeToState,year) := q
    (stateRealBecomesLocal && !supplemental75, if acquiredWithinTimeToState then some (year+1) else none))⟩
def unitElection : Article "CA:723" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (samePrimaryFunction,boardElected) := q
    samePrimaryFunction && boardElected)⟩
def operating : Article "CA:723.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (unitary,bothAgree,railway) := q
    rollClass unitary bothAgree railway)⟩
def countyAllocation : Article "CA:745" :=
  ⟨onFacts (fun q : RollKind × List Nat =>
    let (c,sitsIn) := q
    if c != RollKind.other then some sitsIn else none)⟩
def estimate : Article "CA:755" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (fy,special) := q
    transmit fy true special)⟩
def roll : Article "CA:756" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (fy,special) := q
    transmit fy false special)⟩
def collection : Article "CA:760" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (delinquentBoardSecured,properMailedIntent,daysBefore) := q
    delinquentBoardSecured && properMailedIntent && daysBefore≥60)⟩
def propertyStatement : Article "CA:826" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (request,nexus,swornFiled,corporate,officer,designee) := q
    statement request nexus swornFiled corporate officer designee)⟩
def specificAnswer : Article "CA:827" :=
  ⟨onFacts (fun q : List Nat × List Nat =>
    let (required,responsive) := q
    required.all responsive.contains)⟩
def makeAvailable : Article "CA:828" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (relevant,requested,providedAtLawfulOrAgreedPlace) := q
    !(requested && relevant) || providedAtLawfulOrAgreedPlace)⟩
def preserveValidity : Article "CA:829" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (otherwiseValid,_noDemand,_notSecured) := q
    otherwiseValid)⟩
def demandFromAssessor : Article "CA:831" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (localAssessor,valueInPossession,prescribedFormAndTime) := q
    localAssessor && valueInPossession && prescribedFormAndTime)⟩
def assistance : Article "CA:832" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (stateDepartmentBoardBureauCommission,canAssist) := q
    stateDepartmentBoardBureauCommission && canAssist)⟩
def noticeToAssessee : Article "CA:833" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (requestedUnderCE,promptlyDescribedAndIdentified,transmitted,simultaneousDetail) := q
    !requestedUnderCE || (promptlyDescribedAndIdentified && (!transmitted || simultaneousDetail)))⟩
def retention : Article "CA:834" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (yearsAfterLien,availableCopy) := q
    destroyAllowed yearsAfterLien availableCopy)⟩
end TaxLaw.BoardRoll
