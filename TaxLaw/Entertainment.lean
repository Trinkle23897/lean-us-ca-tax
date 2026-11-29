import TaxLaw.CapitalExpenses

namespace TaxLaw.Overhead
open Lean SourceReading

structure Meal where
  ordinaryNecessaryAndEstablishedBusinessContact : Bool
  notLavishAndTaxpayerOrEmployeePresent : Bool
  foodAmount : Nat
  ticketAmount : Nat
  separateUsualSellingPriceForFood : Bool
  caDirectOrAssociatedAndSubstantiated : Bool
  dotHoursDutyAndAwayFromHome : Bool
  separateFullExceptionE2E3E4E7E8E9 : Bool
  deriving Repr, ToJson, FromJson

def singleInvoice (p : Meal) := p.ticketAmount > 0 && !p.separateUsualSellingPriceForFood
def dollars (p : Meal) := p.foodAmount+p.ticketAmount

/-- No special disallowances for specified individuals. For
    California the related/associated test must cover the package. -/
def meal (state : Bool) (p : Meal) :=
  if !p.ordinaryNecessaryAndEstablishedBusinessContact then 0
  else if p.separateFullExceptionE2E3E4E7E8E9 then dollars p
  else
    let food := if !p.notLavishAndTaxpayerOrEmployeePresent ||
      (singleInvoice p && !(state && p.caDirectOrAssociatedAndSubstantiated)) then 0 else p.foodAmount
    let event := if state && p.caDirectOrAssociatedAndSubstantiated then p.ticketAmount else 0
    (food*(if p.dotHoursDutyAndAwayFromHome then 8 else 5)+5*event+5)/10

theorem bundled (m : Meal) (b : singleInvoice m = true)
    (n : m.separateFullExceptionE2E3E4E7E8E9 = false) : meal false m = 0 := by
  simp [meal,b,n]

structure Gift where
  giftsChargedToOneRecipientEarlier : Nat
  currentCost : Nat
  identicalGenerallyDistributedPermanentBusinessMark : Bool
  businessDisplayOnRecipientsPremises : Bool
  incidentalPackAndPost : Nat

def gift (g : Gift) :=
  let exempt := g.businessDisplayOnRecipientsPremises ||
    (g.identicalGenerallyDistributedPermanentBusinessMark && g.currentCost ≤ 4)
  (if exempt then g.currentCost else min g.currentCost (25-g.giftsChargedToOneRecipientEarlier))+
    g.incidentalPackAndPost

structure Trip where
  ordinaryNecessaryAndBusinessPrimary : Bool
  durationForOneWeekRule : Nat
  allocationDays : Nat
  nonbusinessDays : Nat
  noSubstantialControlOrVacationNotMajor : Bool
  accompanied : Bool
  companionIsEmployee : Bool
  companionHasBusinessPurpose : Bool
  companionCouldDeduct : Bool
  allocableFare : Nat

def allocates (t : Trip) :=
  t.durationForOneWeekRule > 7 && 4*t.nonbusinessDays ≥ t.allocationDays &&
    !t.noSubstantialControlOrVacationNotMajor

def foreignTravel (t : Trip) :=
  if !t.ordinaryNecessaryAndBusinessPrimary ||
    (t.accompanied && !(t.companionIsEmployee && t.companionHasBusinessPurpose && t.companionCouldDeduct))
    then 0
  else if allocates t then DRD.ratio (t.allocationDays-t.nonbusinessDays) t.allocationDays t.allocableFare
  else t.allocableFare

inductive Invoice where
  | hospitality (p : Meal)
  | gifts (g : Gift)
  | fareForThisTraveler (t : Trip)
  | ordinaryDuesBusinessOrPleasureClub
  | ordinaryEmployerTransportationFringe (otherwiseEligible : Nat)
  | deMinimisEmployerEatingFacility (otherwiseDeductibleCost : Nat)
  | commuteAtEmployerExpense (necessaryForSafety : Bool) (otherwiseDeductible : Nat)

def permitted (s : Bool) : Invoice → Nat
  | .hospitality p => meal s p | .gifts g => gift g | .fareForThisTraveler t => foreignTravel t
  | .ordinaryDuesBusinessOrPleasureClub => 0
  | .ordinaryEmployerTransportationFringe n => if s then n else 0
  | .deMinimisEmployerEatingFacility n => if s then n else (n+1)/2
  | .commuteAtEmployerExpense safety n => if s || safety then n else 0

def evidence (state : Bool) := direct (fun substantiated : Bool × Invoice => substantiated.1)
  (fun x => permitted state x.2)
def hospitality : Article "US:274" := ⟨evidence false⟩
def expenseCA : Article "CA:24430" := ⟨evidence true⟩

theorem short_trip (t : Trip) (w : t.durationForOneWeekRule ≤ 7 ∨ 4*t.nonbusinessDays < t.allocationDays) :
    allocates t = false := by unfold allocates; grind

end TaxLaw.Overhead
