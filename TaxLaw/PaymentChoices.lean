import TaxLaw.FamilyInstallments
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
def notice : Article "US:6155" :=
  ⟨direct (fun q : Bool × Date × String × Nat => q.1) (fun q => q.2)⟩
def advanceFUTA : Article "US:6157" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (preJuly2011,wages3306b,priorUnpaidMills) := q
    let computed := wages3306b * (if preJuly2011 then 8 else 6)
    (computed,decide (computed + priorUnpaidMills ≤ 100000)))⟩
structure Deferral where
  chapter : Nat
  undueHardshipToSecretary : Bool
  reasonableCause : Bool
  exceptional : Bool
  neglectDeliberateOrFraud : Bool
def maxMonthsForDeficiency (x : Deferral) :=
  if x.neglectDeliberateOrFraud then 0
  else if x.chapter == 11 && x.reasonableCause then 48
  else if [1,12,41,42,43,44].contains x.chapter && x.undueHardshipToSecretary then
    if x.exceptional then 30 else 18
  else 0
def furtherTime : Article "US:6161" := ⟨onFacts maxMonthsForDeficiency⟩
theorem no_discretion (x : Deferral) (n : x.neglectDeliberateOrFraud) :
    maxMonthsForDeficiency x = 0 := by simp [maxMonthsForDeficiency,n]
def futureInterest : Article "US:6163" :=
  ⟨direct (fun e : Bool × Date × Bool => e.1) (fun (_,terminated,cause) =>
    let d := months terminated 6
    (d,if cause then months d 36 else d))⟩
structure LossProposal where
  yearStarting : Nat
  validCorporateStatementForExpectedNOL : Bool
  precedingShown : Nat
  addPreviouslyAssessed : Nat
  alreadyPaidOrRequiredNoOverlap : Nat
  statedReduction : Nat
  materialErrorAmountToTerminate : Nat
  collectionInJeopardy : Bool
def extendedTax (us : Bool) (q : LossProposal) :=
  if !q.validCorporateStatementForExpectedNOL || q.collectionInJeopardy ||
      (!us && q.yearStarting ≥ 2019) then 0 else
    min q.statedReduction (q.precedingShown+q.addPreviouslyAssessed-q.alreadyPaidOrRequiredNoOverlap)
      - q.materialErrorAmountToTerminate
def priorLoss : Article "US:6164" := ⟨onFacts (extendedTax true)⟩
def oldLoss : Article "CA:19131.5" := ⟨onFacts (extendedTax false)⟩
theorem no_state_carry (x : LossProposal) (h : x.yearStarting≥2019) :
    extendedTax false x = 0 := by simp [extendedTax,h]
def bondLimit : Article "US:6165" :=
  ⟨direct (fun extension : Bool × Nat => extension.1) (fun x => 2*x.2)⟩
def foreignRecovery : Article "US:6167" :=
  ⟨direct (fun q : Bool × Nat × Nat × Nat × Bool × Bool => q.1)
    (fun (_,totalRecovery,inMoney,tax,timelyElection,undueHardship) =>
       if 4*inMoney < totalRecovery && inMoney ≤ tax && timelyElection then
          (10,0) else (0,if !timelyElection && undueHardship then 108 else 0))⟩
end TaxLaw.Additions
