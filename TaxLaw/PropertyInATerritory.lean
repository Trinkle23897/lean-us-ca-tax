import TaxLaw.VirginReturn
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open International (Possession IslandPay IslandTest IslandYear TerritoryResult VisitorVI
                    DistributionVI ReductionVI)
deriving instance Repr, ToJson, FromJson for ReductionVI
inductive IslandPoint where
  | alien (isAlien allYear : Bool) (days : IslandYear) (place : Possession)
  | source (pay : IslandPay)
  | residency (s : IslandTest)
  | residentVI (allYear disclosedAllBySource fullyPaid : Bool) (reported : Nat)
  | visitorVI (x : VisitorVI)
  | reducible (x : ReductionVI)
  | coverOver (under931or932c : Bool) (place : Possession) (chapterOneNet : Int)
  | failures (person7654a requiredUnder937cor7654 : Bool)
             (failures : List (Bool × Bool))
  deriving Repr, ToJson, FromJson

inductive IslandDecision where
  | outside
  | applySectionOne (exclusionReference : Nat)
  | exempt (amount : Nat) (denyAllocatedCreditsAndNon151Deductions : Bool)
  | residenceAndForm8898 (r : TerritoryResult)
  | incomeExcludedUnder932c4 (amount : Nat)
  | split (unallocatedUS caBeforeScheduleS : Int) (v : DistributionVI)
          (allowedScheduleS : Option Nat) (afterConfirmedPayment : Option Int)
  | potentiallyReducible (amount : Nat)
  | transferToPossessionAtLeastAnnually (netAfterCreditsAndRefunds : Int)
  | assessUponNoticeInAdditionToCriminalLiability (amount : Nat)
  deriving Repr, ToJson, DecidableEq

-- Each pair gives reasonable cause and willful neglect for one late or
-- missing statement. Relief is evaluated separately for each.
def filingFine (xs : List (Bool × Bool)) :=
   1000 * (xs.filter (fun x => !x.1 || x.2)).length

def islandOutcomes : String → IslandPoint → Option (Resolution IslandDecision)
  | "US:876",.alien alien year y area =>
     some (.onlyWhen (alien && year && International.ordinaryIsland y && area != .virginIslands) .outside
                      (.applySectionOne (if area == .puertoRico then 933 else 931)))
  | k,.source x => do
    guard ((k=="US:931" && x.area != .puertoRico) || (k=="US:933" && x.area == .puertoRico))
    let n := International.islandEarnings x
    return .onlyWhen true .outside (.exempt n (n>0))
  | "US:937",.residency p => do
    let answer ← (International.islandCheck p).toOption
    return .onlyWhen true .outside (.residenceAndForm8898 answer)
  | "US:932",.residentVI full filed paid n =>
     some (.onlyWhen (full && filed && paid) (.incomeExcludedUnder932c4 0) (.incomeExcludedUnder932c4 n))
  | "US:932",.visitorVI x => do
    let w ← (International.visitorVI x).toOption
    let p := w.annualBeforeSplit
    return .onlyWhen true .outside (.split p.federal.line.netTax p.california.netTax
                       w.ledger w.allowedScheduleS w.usVIAndStateAfterConfirmedPayment)
  | "US:934",.reducible q => do
    guard (!q.foreignCorp || (q.usVote.valid && q.usValue.valid))
    return .onlyWhen true .outside (.potentiallyReducible (International.scope934 q))
  | "US:7654",.coverOver covered area n =>
     some (.onlyWhen (covered && area != .puertoRico) .outside (.transferToPossessionAtLeastAnnually n))
  | "US:6688",.failures described required failures =>
     some (.onlyWhen (described && required) .outside
           (.assessUponNoticeInAdditionToCriminalLiability (filingFine failures)))
  | _,_ => none

theorem disclosure_and_payment (amount : Nat) (pos : amount>0) (resident reported paid : Bool) :
    resolve (islandOutcomes "US:932") (.residentVI resident reported paid amount) =
      some (.incomeExcludedUnder932c4 amount) ↔ resident ∧ reported ∧ paid := by
  cases resident <;> cases reported <;> cases paid <;>
    simp [resolve,islandOutcomes,Resolution.result,Resolution.onlyWhen] <;> omega

theorem filing_failure (r : List (Bool × Bool)) :
     filingFine ((true,false)::r)=filingFine r ∧
     filingFine ((true,true)::r)=1000+filingFine r := by
  simp [filingFine]; omega

theorem federal_employment_nonexclusion (s : IslandPay) (n : Nat) :
   International.islandEarnings {s with federalGovernmentServices:=n}=International.islandEarnings s :=
   International.government_outside s n

def overseasStock (v : Nat) : IslandPoint :=
  .reducible ⟨false,1500,8700,true,⟨9,100⟩,⟨v,100⟩⟩

def jurisdictionSwitch (area : Possession) : IslandPoint :=
  .alien true true ⟨false,250,200,190,true,25,0,true,true,true,true⟩ area

theorem tax_on_island (k : String) (x : IslandPoint) (v : IslandDecision) :
    resolve (islandOutcomes k) x=some v ↔ permits (islandOutcomes k) x v :=
  prescribed_effect (islandOutcomes k) x v
end TaxLaw.RealEstateLaw
