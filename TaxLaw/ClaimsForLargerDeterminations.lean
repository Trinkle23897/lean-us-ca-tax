import TaxLaw.ReconsiderationOfExcise
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure AdjustmentCause where
  on : Date
  conduct : DeficiencyCause
  failure : FilingFailure
  taxableFuelActivityWithoutRequiredLicense : Bool
  licensePenaltyWaived : Bool
  deriving Repr, ToJson, FromJson
structure AdjustmentWindow where
  periodEnding : Date
  returnDue : Date
  feeDue : Date
  returnFiled : Option Date
  firstDetermination : Date
  recordsRequested : Bool
  recordsMadeAvailable : Option Date
  -- One pair (gross receipts, sales prices) in cents per affected quarter.
  quarterlyBases : List (Nat × Nat)
  taxpayerAgreesToWaive : Bool
  boardAgreesToWaive : Bool
  hazardFeeUnder : String
  deriving Repr, ToJson, FromJson
def smallSalesPeriods (x : AdjustmentWindow) :=
  !x.quarterlyBases.isEmpty && x.quarterlyBases.all (fun pair => pair.1 + pair.2 < 1000000000)
def increaseAnchor (basis : String) (x : AdjustmentWindow) : Option Date :=
  let later (a b : Date) := if b.stamp < a.stamp then a else b
  match basis with
    | "50113" => none
    | "38411" | "40071" =>
       (some x.periodEnding).filter Date.valid |>.map (fun d => Procedure.monthEndAfter (Procedure.quarterEnd d) 1)
    | "41070" => (some x.periodEnding).filter Date.valid |>.map (fun d => Procedure.monthEndAfter d 2)
    | "45201" | "46201" => (some x.feeDue).filter Date.valid
    | "8776" => do
       guard (x.periodEnding.valid && x.returnFiled.all Date.valid)
       let endMonth := Procedure.monthEndAfter x.periodEnding 1
       return later endMonth (x.returnFiled.getD endMonth)
    | "6481" => do
       guard (x.firstDetermination.valid && !x.quarterlyBases.isEmpty)
       if !x.recordsRequested then return x.firstDetermination
       let furnished ← x.recordsMadeAvailable.filter Date.valid
       return later x.firstDetermination furnished
    | _ => (some x.returnDue).filter Date.valid
def increaseLimit (basis : String) (x : AdjustmentWindow) : Option Date :=
  let months := if basis == "6481" && smallSalesPeriods x then 36 else 96
  (increaseAnchor basis x).map fun day => Procedure.months day months
def filingPenaltyRef : String → String
  | "30201" => "30224" | "32271" => "32291" | "38411" => "38424" | "40071" => "40084"
  | "46201" => "46254" | "60310" => "60303" | "7670" => "7662" | "8776" => "8804"
  | _ => "6514"
def exceptionToIncreaseLimit (basis : String) (r : ReviewPetition) (x : AdjustmentWindow)
    (amount : Nat) (cause : AdjustmentCause) : Bool :=
  let ordinary := r.originalSection == basis
  let defaulted := missingSection basis == some r.originalSection
  let facts : AssessedConduct := ⟨true,amount,cause.failure,cause.conduct,r.served.position⟩
  let unlicensed := (basis == "60310" || (basis == "7670" && r.served.position == .motorFuelSupplier)) &&
       cause.taxableFuelActivityWithoutRequiredLicense && !cause.licensePenaltyWaived
  let hazard := basis == "43201" && r.originalSection == "43201.01" &&
    (handlingPenalty amount x.hazardFeeUnder x.feeDue cause.on cause.conduct).any (· > 0)
  -- §41088 cites §41080 (ordinary failure to file), unlike its analogues.
  let failure := if basis == "41070" then cause.failure != .none
                 else failureGround (filingPenaltyRef basis) facts
  let fraud := fraudGround (basis == "60310" || basis == "7670") cause.conduct
  unlicensed || hazard || (amount > 0 && ((ordinary && fraud) || (defaulted && failure)))

structure ChangedDetermination where
  proceeding : ReviewPetition
  period : AdjustmentWindow
  agency : Agency
  originalCents : Nat
  proposedCents : Nat
  originalCause : AdjustmentCause
  proposedCause : AdjustmentCause
  asserted : Option Date
  onHearingDayByHearingTime : Bool
  beforeExpirationOnFinalDay : Bool
  supportingInformationSpecified : Bool
  deriving Repr, ToJson, FromJson
def waiverOfIncreasePeriod (basis : String) (x : AdjustmentWindow) :=
  basis == "6481" && x.taxpayerAgreesToWaive && x.boardAgreesToWaive
def exceptionOnEitherAmount (basis : String) (q : ChangedDetermination) :=
  exceptionToIncreaseLimit basis q.proceeding q.period q.originalCents q.originalCause ||
  exceptionToIncreaseLimit basis q.proceeding q.period q.proposedCents q.proposedCause
def timelyChange (basis : String) (q : ChangedDetermination) :=
  let r := q.proceeding
  let office := if basis == "43201" then Agency.department else hearingOffice basis
  let d := q.proposedCause.on
  let pending := timelyProperPetition basis r && r.orderNotice.isNone
  let beforeFinal := (redeterminationFinal basis r).any
      (fun finalDay => d.stamp < finalDay.stamp || (d == finalDay && q.beforeExpirationOnFinalDay))
  q.agency == office && d.valid && q.originalCause.on.valid && q.originalCause.on.stamp ≤ d.stamp &&
    (pending || beforeFinal)
def claimBeforeHearing (q : ChangedDetermination) :=
  q.asserted.any fun d => d.valid && q.originalCause.on.stamp ≤ d.stamp &&
    d.stamp ≤ q.proposedCause.on.stamp && q.proceeding.hearingDay.all (fun h =>
       h.valid && (d.stamp < h.stamp || (d == h && q.onHearingDayByHearingTime)))
def increaseInWindow (basis : String) (q : ChangedDetermination) :=
  basis == "50113" || waiverOfIncreasePeriod basis q.period || exceptionOnEitherAmount basis q ||
    (increaseLimit basis q.period).any (fun endDay => q.asserted.any (fun d => d.valid && d.stamp ≤ endDay.stamp))
def allowableChange (basis : String) (q : ChangedDetermination) :=
  timelyChange basis q && (q.proposedCents < q.originalCents ||
    (q.originalCents < q.proposedCents && claimBeforeHearing q && increaseInWindow basis q))
def modificationRows (src basis : String) (q : ChangedDetermination) : Plan Effect :=
  let inScope := reviewableDetermination basis q.proceeding.originalSection
  let increase := inScope && q.originalCents < q.proposedCents
  let allowed := allowableChange basis q
  let waived := waiverOfIncreasePeriod basis q.period
  let exceptional := basis != "50113" && exceptionOnEitherAmount basis q
  let limited := increase && !exceptional && !waived && basis != "50113"
  let through := increaseLimit basis q.period
  let common := [
     clause (inScope && q.originalCents != q.proposedCents) False
       (Effect.instruction "May adjust before finality. Assert a claim for an increase at or before the hearing."),
     clause allowed False (.cents q.proposedCents),
     clause (increase && exceptional) False (.instruction "Penalty on the original or increased amount removes this statutory time limit."),
     clause (increase && !allowed) False (.review "Verify the order, hearing, claim timing, authority and exceptions.")]
  let periods (applies : Bool) := [
     clause (applies && through.isSome) False (Effect.deadline (through.getD q.period.returnDue)),
     clause (applies && through.isNone) False (.review "Obtain period, filing and records dates and all quarterly bases.")]
  let small := smallSalesPeriods q.period
  ⟨src,if src == "6563" then [common,periods (limited && small),periods (limited && !small),
      directRow (increase && waived) "The board and taxpayer mutually waived the statutory limitation.",
      [clause increase False (.instruction "Board must specify the information supporting its increase."),
       clause (increase && !q.supportingInformationSpecified) False (.review "Obtain the board's supporting information.")]]
    else [common ++ periods limited]⟩
def changeExample (basis : String) : ChangedDetermination :=
  let w : AdjustmentWindow := ⟨⟨2022,9,30⟩,⟨2022,10,31⟩,⟨2022,11,18⟩,some ⟨2023,1,3⟩,
      ⟨2025,3,1⟩,true,some ⟨2025,5,1⟩,[(999990000,9999)],false,false,""⟩
  let c : AdjustmentCause := ⟨⟨2025,3,1⟩,factualMistake,.none,false,false⟩
  let office := if basis == "43201" then Agency.department else hearingOffice basis
  ⟨reviewExample basis,w,office,10110,13010,c,{c with on := ⟨2025,6,13⟩},some ⟨2025,6,12⟩,true,false,true⟩
theorem quarter_threshold_and_records :
    let w := (changeExample "6481").period
    increaseLimit "6481" w = some ⟨2028,5,1⟩ ∧
    increaseLimit "6481" {w with quarterlyBases := [(999990000,10000),(200,0)]} = some ⟨2033,5,1⟩ ∧
    increaseLimit "8776" w = some ⟨2031,1,3⟩ ∧ increaseLimit "41070" w = some ⟨2030,11,30⟩ ∧
    !waiverOfIncreasePeriod "6481" {w with boardAgreesToWaive := true} := by decide +kernel
theorem allegation_on_hearing_day :
    let q := changeExample "41070"
    allowableChange "41070" q ∧ !allowableChange "41070" {q with onHearingDayByHearingTime := false} ∧
    exceptionToIncreaseLimit "41070" {q.proceeding with originalSection := "41080"}
      q.period 100 {q.originalCause with failure := .failed} ∧
    !exceptionToIncreaseLimit "40071" {q.proceeding with originalSection := "40081"}
      q.period 100 {q.originalCause with failure := .failed} := by decide +kernel
end TaxLaw.StateProcedureLaw
