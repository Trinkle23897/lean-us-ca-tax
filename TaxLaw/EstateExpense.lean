import TaxLaw.PropertyAtDeath
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

structure Claim where
  establishedNetAllowedHere : Nat
  disallowedPostDeathOrDeathTax : Bool
  obligationByPromise : Bool
  bonaFideFullPriceOr2516spouse : Bool
  qualifyingCharityLimit : Nat
  deriving Repr, ToJson, FromJson
def validAmount (c : Claim) :=
  if c.disallowedPostDeathOrDeathTax then 0
  else if c.obligationByPromise && !c.bonaFideFullPriceOr2516spouse then
     min c.establishedNetAllowedHere c.qualifyingCharityLimit else c.establishedNetAllowedHere
structure Expense where
  allowedFuneralAndIncludedAdministration : Nat
  claimsIncludingGrossedMortgages : List Claim
  subjectValueAfterLoss : Nat
  paidFromOutsideBeforeDue : Nat
  administrationOfOtherIncludedPropertyPaidInTime : Nat
  deriving Repr, ToJson, FromJson
def deductibleClaim (x : Expense) :=
  let q := x.allowedFuneralAndIncludedAdministration + (x.claimsIncludingGrossedMortgages.map validAmount).sum
  min q (x.subjectValueAfterLoss+x.paidFromOutsideBeforeDue)+
    x.administrationOfOtherIncludedPropertyPaidInTime
def costs : Article "US:2053" := ⟨direct (fun _ => true) deductibleClaim⟩

structure Loss where
  casualtyOrTheftDuringSettlement : Bool
  alreadyTakenElsewhere : Bool
  gross : Nat
  recovered : Nat
  deriving Repr, ToJson, FromJson
def netCasualty (q : Loss) :=
  if q.casualtyOrTheftDuringSettlement && !q.alreadyTakenElsewhere then q.gross-q.recovered else 0
def losses : Article "US:2054" := ⟨direct (fun _ => true) netCasualty⟩
theorem insured_not_twice (q : Loss) (h : q.recovered ≥ q.gross) : netCasualty q = 0 := by
  unfold netCasualty; split <;> omega

structure Dedication where
  permittedPurposeOrgUseAndNoDisqualification : Bool
  entireInterestOrSplitExceptionOrReformed : Bool
  value : Nat
  burdenOfDeathTaxesAndExpenses : Nat
  transferredAndIncluded : Nat
  deriving Repr, ToJson, FromJson
def charitablePortion (t : Dedication) :=
  if t.permittedPurposeOrgUseAndNoDisqualification && t.entireInterestOrSplitExceptionOrReformed
  then min t.transferredAndIncluded (t.value-t.burdenOfDeathTaxesAndExpenses) else 0
def bequest : Article "US:2055" := ⟨direct (fun _ => true) charitablePortion⟩
def charitableGift : Article "US:2522" :=
  ⟨direct (fun q : Bool × Bool × Dedication => q.1 || q.2.1)
    (fun (_,_,t) => charitablePortion t)⟩ -- US donor, or separately passed nonresident test
def giftCeiling : Article "US:2524" :=
  ⟨direct (fun _ : Nat × Nat => true) (fun (inTotal,aggregateDeductions) =>
     min inTotal aggregateDeductions)⟩
theorem partial_charity (c : Dedication) :
    charitablePortion c ≤ c.transferredAndIncluded ∧
    charitablePortion c ≤ c.value-c.burdenOfDeathTaxesAndExpenses := by
  unfold charitablePortion; split <;> omega

-- §2058(b). Include only qualifying extensions and timely petitions.
def extraTime (filed : Date) (events60 : List Date) (payExtension waiver : Option Date) :=
  let maxima := (events60.map (fun t => plusDays t 60))++payExtension.toList++
                 (waiver.map (fun t => later t 24)).toList
  maxima.foldl (fun d e => if d.stamp ≤ e.stamp then e else d) (later filed 48)
def paidState (endOfPeriod paid claimed : Date) (includedCurrentEstateStateTax : Nat) :=
  if paid.stamp < endOfPeriod.stamp && claimed.stamp < endOfPeriod.stamp
  then includedCurrentEstateStateTax else 0
def stateDeathTax : Article "US:2058" :=
  ⟨direct (fun _ : Date × Date × Date × Nat => true)
    (fun (endDate,p,c,v) => paidState endDate p c v)⟩
def taxableValue (gross : Nat) (permitted : List Nat) := gross-permitted.sum
def afterDeductions : Article "US:2051" :=
  ⟨direct (fun _ : Nat × List Nat => true) (fun (n,ds) => taxableValue n ds)⟩
end TaxLaw.Succession
