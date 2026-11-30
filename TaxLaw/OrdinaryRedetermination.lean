import TaxLaw.DeterminationService
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure Merchants
open California.Statute (plusDays)

structure Ordinary where
  determination : Delivery
  targetedOrDirectlyInterested : Bool
  petitionFiledOn : Option Date
  oralHearingRequestedInPetition : Bool
  decisionServed : Option Delivery
  taxExcludingPenaltiesInterest : Nat
  notPaidAtFinality : Bool
  deriving Repr, ToJson, FromJson

inductive PetitionResult where
  | wrongProcess
  | unresolvedUntilFinal
  | petition (lastDay : Date) (timely : Bool) (finalByDefault : Option Date)
  | mustReconsider (oralHearingRequired : Bool) (noticeDays : Nat) (mayContinue : Bool)
  | decisionFinalOn (nominal : Date)
  | dueWhenFinal (nominal : Date) (addedPenalty : Nat)
  deriving Repr, ToJson, DecidableEq

def onTime (start last : Date) (sent : Option Date) :=
  sent.any fun t => start.stamp≤t.stamp && t.stamp≤last.stamp

def ordinaryKind (x : Ordinary) :=
  x.determination.purpose == .missingEstimate || x.determination.purpose == .deficiency

def petitionFiled (x : Ordinary) (day : Date) :=
  x.targetedOrDirectlyInterested && onTime day (plusDays 30 day) x.petitionFiledOn

def orderDay (q : Ordinary) : Option Date := do
  let order ← q.decisionServed
  guard (order.purpose == .redetermination)
  let d ← officialDay order
  guard (q.petitionFiledOn.any (fun t => t.stamp≤d.stamp))
  return d

-- Dates are nominal. The caller establishes effective filing dates and
-- any general calendar adjustment, extensions, or further appeal.
def redetermine (k : String) (q : Ordinary) : Option (Resolution PetitionResult) := do
  let day ← officialDay q.determination
  guard (!q.petitionFiledOn.any (fun d => !d.valid))
  let target := ordinaryKind q
  let filed := petitionFiled q day
  let endDate := plusDays 30 day
  if k="6561" then
    return ⟨target,filed,.wrongProcess,.petition endDate false (some endDate),.petition endDate true none⟩
  if k="6562" then
    return ⟨target && filed,q.oralHearingRequestedInPetition,.wrongProcess,
            .mustReconsider false 0 false,.mustReconsider true 10 true⟩
  guard (k=="6564" || k=="6565")
  let last := if filed then (orderDay q).map (plusDays 30) else some endDate
  let outcome := match last with
  | none => PetitionResult.unresolvedUntilFinal
  | some whenFinal =>
    if k="6564" then .decisionFinalOn whenFinal
    else .dueWhenFinal whenFinal (if q.notPaidAtFinality then nearest q.taxExcludingPenaltiesInterest 10 else 0)
  return .onlyWhen (target && (k=="6565" || filed)) .wrongProcess outcome

structure Increase where
  beforeFinality : Bool
  grossAndTotalPricesPerQuarterCents : List Nat
  firstDeficiency : Date
  requestedRecordsAvailable : Option Date
  claimMade : Date
  assertedNoLaterThanHearing : Bool
  specifiedInformation : Bool
  fraudPenalty6485or6514OriginalOrIncreased : Bool
  agreedTimeWaiver : Bool
  deriving Repr, ToJson, FromJson

structure Variation where
  lastAssertionHere : Option Date
  mayIncrease : Bool
  mayDecrease : Bool
  deriving Repr, DecidableEq, ToJson

def smallCase (x : Increase) := x.grossAndTotalPricesPerQuarterCents.all (· < 1000000000)
def extraLimit (x : Increase) :=
  months (later x.firstDeficiency x.requestedRecordsAvailable) (if smallCase x then 36 else 96)

def amountReview (k : String) (x : Increase) : Option (Resolution Variation) := do
  guard (k=="6563" && x.firstDeficiency.valid && x.claimMade.valid &&
     !x.requestedRecordsAvailable.any (fun d => !d.valid) && !x.grossAndTotalPricesPerQuarterCents.isEmpty)
  let justified := x.assertedNoLaterThanHearing && x.specifiedInformation
  let limit := extraLimit x
  return ⟨x.beforeFinality,x.fraudPenalty6485or6514OriginalOrIncreased || x.agreedTimeWaiver,
    ⟨none,false,false⟩,⟨some limit,justified && x.claimMade.stamp≤limit.stamp,true⟩,
    ⟨none,justified,true⟩⟩

def reportContest (last : Bool) : Ordinary :=
  let s := julyService .deficiency true
  let response : Delivery := ⟨.redetermination,true,.uspsSealedPrepaidRecordAddress ⟨2025,9,3⟩,false⟩
  ⟨s,true,some (if last then ⟨2025,7,31⟩ else ⟨2025,8,1⟩),true,
    if last then some response else none,240000,true⟩

def raiseBy (extra : Nat) : Increase :=
  ⟨true,[890000000,999999999+extra],⟨2020,5,1⟩,some ⟨2021,6,16⟩,⟨2025,2,1⟩,true,true,false,false⟩

theorem tenth_million_dollar :
  resolve (amountReview "6563") (raiseBy 0)=some ⟨some ⟨2024,6,16⟩,false,true⟩ ∧
  resolve (amountReview "6563") (raiseBy 1)=some ⟨some ⟨2029,6,16⟩,true,true⟩ ∧
  resolve (amountReview "6563") {raiseBy 1 with agreedTimeWaiver:=true,assertedNoLaterThanHearing:=false}
    =some ⟨none,false,true⟩ := by decide +kernel

set_option maxRecDepth 10000 in
theorem two_thirty_day_clocks :
  resolve (redetermine "6565") (reportContest true)=some (.dueWhenFinal ⟨2025,10,3⟩ 24000) ∧
  resolve (redetermine "6565") (reportContest false)=some (.dueWhenFinal ⟨2025,7,31⟩ 24000) ∧
  resolve (redetermine "6565") {reportContest true with decisionServed:=none}=
     some .unresolvedUntilFinal := by decide +kernel

theorem redetermination_clocks (k : String) (x : Ordinary) (v : PetitionResult) :
    resolve (redetermine k) x=some v ↔ permits (redetermine k) x v :=
  prescribed_effect (redetermine k) x v

theorem power_to_change (k : String) (x : Increase) (v : Variation) :
    resolve (amountReview k) x=some v ↔ permits (amountReview k) x v :=
  prescribed_effect (amountReview k) x v
end TaxLaw.ReturnsAndCollectionLaw
