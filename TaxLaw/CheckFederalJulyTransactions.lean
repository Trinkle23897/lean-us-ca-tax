import TaxLaw.CheckAlternatives
import TaxLaw.StraddlingRates

namespace TaxLaw.CheckFederalJulyTransactions
open Lean StatutoryCheck AccountingYear
open California (Date)

structure Rate where
  facts : RateChange
  changedByTitleVII11921 : Bool
  deriving Repr, ToJson, FromJson

def splitCase (s : RateChange) (v : Computation) :=
  s.exclusion = .no ∧ s.actualPeriod.first.valid ∧ s.actualPeriod.last.valid ∧ s.namedDate.valid ∧
    s.actualPeriod.first.stamp < (SmallFirm.effective (transition s)).stamp ∧
    (SmallFirm.effective (transition s)).stamp ≤ s.actualPeriod.last.stamp ∧ tax s = v

def spans2025 (s : RateChange) :=
  s.actualPeriod.first.valid && s.actualPeriod.last.valid && s.namedDate.valid &&
    s.actualPeriod.first.stamp ≤ s.actualPeriod.last.stamp &&
    s.actualPeriod.first.year ≤ 2025 && s.actualPeriod.last.year ≥ 2025

def prorate (x : Rate) :=
  if x.changedByTitleVII11921 then Outcome.outside
  else if spans2025 x.facts then liftAnswer (change x.facts) Outcome.ordinary .outside
  else .needs "Dates of a taxable period including part of 2025"

def rateLaw (x : Rate) (y : Outcome Computation) :=
  if x.changedByTitleVII11921 then y = .outside
  else if spans2025 x.facts then liftLaw (splitCase x.facts) Outcome.ordinary .outside y
  else y = .needs "Dates of a taxable period including part of 2025"

theorem rate_agrees (x : Rate) (y : Outcome Computation) : prorate x = y ↔ rateLaw x y := by
  unfold prorate rateLaw
  split
  · exact eq_comm
  split
  · exact lift_agrees _ _ _ _ y (taxable_split x.facts)
  · exact eq_comm

def rates := rule rateLaw prorate rate_agrees ⟨weeklyExample .no,false⟩

structure Recording where
  begins : Date
  startYearEnds : Date
  producedAndRecordedInUS : Bool
  electionInProperFormByExtendedDueDateForFirstCostYear : Bool
  thisCost : Nat
  earlierExpensedThisProduction : Nat
  allEarlierExpensedThisYear : Nat
  deriving Repr, ToJson, FromJson

structure Dollars where
  deductible : Nat
  deriving Repr, ToJson, DecidableEq

def eligible (x : Recording) :=
  x.begins.valid && x.startYearEnds.valid && x.begins.stamp ≤ x.startYearEnds.stamp
def production (x : Recording) : Outcome Dollars :=
  if !eligible x then .needs "Production and year-end dates"
  else if x.begins.stamp > 20251231 || x.startYearEnds.stamp ≤ 20250704 ||
      !x.producedAndRecordedInUS || !x.electionInProperFormByExtendedDueDateForFirstCostYear then .ordinary ⟨0⟩
  else .ordinary ⟨min x.thisCost (150000-max x.earlierExpensedThisProduction x.allEarlierExpensedThisYear)⟩

def costLaw (x : Recording) (y : Outcome Dollars) :=
  if eligible x then
    if x.producedAndRecordedInUS ∧ x.electionInProperFormByExtendedDueDateForFirstCostYear ∧
      x.begins.stamp ≤ 20251231 ∧ x.startYearEnds.stamp ≥ 20250705 then
      y = .ordinary ⟨min (150000-x.earlierExpensedThisProduction) (min (150000-x.allEarlierExpensedThisYear) x.thisCost)⟩
    else y = .ordinary ⟨0⟩
  else y = .needs "Production and year-end dates"

theorem cost_agrees (x : Recording) (y : Outcome Dollars) : production x = y ↔ costLaw x y := by
  have m (a b c : Nat) : min c (150000-max a b) = min (150000-a) (min (150000-b) c) := by omega
  simp [production,costLaw,m]; grind

def sound := rule costLaw production cost_agrees ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,true,true,60000,25000,120000⟩

inductive Events
  | allocation (serviceOrProperty : Bool) (relatedAllocationAndPayout : Bool) (nonmemberCharacter : Bool)
  | exchange (transferIn : Bool) (relatedTransferOut : Bool) (saleCharacter : Bool) (betweenPartners : Bool)
  deriving Repr, ToJson, FromJson

structure Payment where
  performedOrTransferred : Date
  secretaryException : Bool
  facts : Events
  deriving Repr, ToJson, FromJson

inductive Treatment
  | partnershipWithNonmember | partnersAsNonmembers
  deriving DecidableEq, Repr, ToJson

def transfers (x : Payment) : Outcome Treatment :=
  if !x.performedOrTransferred.valid || x.performedOrTransferred.year != 2025 then .needs "2025 service or transfer"
  else if x.performedOrTransferred.stamp ≤ 20250704 then .needs "Earlier §707(a) and regulations"
  else if x.secretaryException then .needs "Special treatment under Secretary exception"
  else match x.facts with
    | .allocation a b c => if a && b && c then .ordinary .partnershipWithNonmember else .outside
    | .exchange a b c p => if !(a && b && c) then .outside
        else if p then .special .partnersAsNonmembers else .ordinary .partnershipWithNonmember

def nonmemberLaw (x : Payment) (y : Outcome Treatment) :=
  if x.performedOrTransferred.valid ∧ x.performedOrTransferred.year = 2025 then
    if x.performedOrTransferred.stamp ≥ 20250705 then
      if x.secretaryException then y = .needs "Special treatment under Secretary exception"
      else match x.facts with
        | .allocation a b c => if a ∧ b ∧ c then y = .ordinary .partnershipWithNonmember else y = .outside
        | .exchange a b c p => if a ∧ b ∧ c then
            y = (if p then .special .partnersAsNonmembers else .ordinary .partnershipWithNonmember)
          else y = .outside
    else y = .needs "Earlier §707(a) and regulations"
  else y = .needs "2025 service or transfer"

theorem transfers_agree (x : Payment) (y : Outcome Treatment) : transfers x = y ↔ nonmemberLaw x y := by
  cases f : x.facts <;> simp [transfers,nonmemberLaw,f] <;> grind

def partner := rule nonmemberLaw transfers transfers_agree ⟨⟨2025,7,5⟩,false,.exchange true true true true⟩

theorem production_caps :
    production ⟨⟨2025,1,1⟩,⟨2025,7,4⟩,true,true,50000,120000,30000⟩ = .ordinary ⟨0⟩ ∧
    production ⟨⟨2025,1,1⟩,⟨2025,7,5⟩,true,true,50000,120000,30000⟩ = .ordinary ⟨30000⟩ ∧
    prorate ⟨weeklyExample .no,true⟩ = .outside := by decide +kernel

end TaxLaw.CheckFederalJulyTransactions
