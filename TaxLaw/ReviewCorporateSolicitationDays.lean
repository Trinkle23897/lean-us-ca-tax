import TaxLaw.ReviewEvidence
import TaxLaw.ReturnAddressesAndNotices
import TaxLaw.IssuerFailures

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (CharityAppeal AppealMedium requiredAppeal fundraisingLetter)

inductive ReasonableCause where
  | notShown | established | pending
  deriving Repr, ToJson, FromJson, DecidableEq

/-- Pending means an unresolved claim of reasonable cause affecting an actual
    statutory failure. It cannot create a failure or an automatic waiver. -/
def unexcused (failure : Bool) (cause : ReasonableCause) : Option Bool :=
  if !failure || cause == .established then some false
  else if cause == .pending then none else some true

inductive SolicitationMeans where
  | broadcast (aired : Date)
  | mail (mailed : Date) (letter : Bool)
  | written (distributed : Date) (letter : Bool)
  | telephone (called : Date)
  | electronicWriting (transmittedOrPosted : Date)
  deriving Repr, ToJson, FromJson

def meansAndDate : SolicitationMeans → AppealMedium × Date
  | .broadcast d => (.broadcast,d)
  | .mail d letter | .written d letter => (if letter then .letter else .print,d)
  | .telephone d => (.phone,d)
  | .electronicWriting d => (.print,d)

structure Offer where
  appeal : CharityAppeal
  means : SolicitationMeans
  exemptOnlyUnder501c1 : Bool
  specificInformationOrRoutineServiceOfferedForMoney : Bool
  readilyAvailableToIndividualFromFederalAgency : Bool
  totalFederalChargeCents : Option Nat
  expressConspicuousRequiredDisclosure : Bool
  intentionalDisregard : Bool
  costCents : Nat
  cause : ReasonableCause
  deriving Repr, ToJson, FromJson

def federalServiceDisclosure (x : Offer) : Option Bool := do
  if !(x.appeal.exempt || x.exemptOnlyUnder501c1 || x.appeal.political) ||
     !x.specificInformationOrRoutineServiceOfferedForMoney ||
     !x.readilyAvailableToIndividualFromFederalAgency then return false
  let total ← x.totalFederalChargeCents
  return total < 250

def solicitationFailure (service : Bool) (x : Offer) : Option Bool :=
  if x.expressConspicuousRequiredDisclosure then some false
  else if service then
    if !x.intentionalDisregard then some false else federalServiceDisclosure x
  else
    let a := {x.appeal with
      medium := (meansAndDate x.means).1
      exempt := x.appeal.exempt && !x.exemptOnlyUnder501c1}
    unexcused (requiredAppeal a) x.cause

structure Solicitations where
  year : Nat
  /-- One organization's solicitations. Each cost enters exactly once. -/
  offers : List Offer
  deriving Repr, ToJson, FromJson

def solicitationDay (q : Offer) := (meansAndDate q.means).2

structure OfferCharge where
  ordinaryDays : Nat
  intentionalDays : Nat
  halfCents : Nat
  deriving Repr, DecidableEq

def offerPenalty (service : Bool) (q : Solicitations) : Option OfferCharge := do
  guard (q.year > 0 && q.offers.all (fun x => (solicitationDay x).valid))
  let events := q.offers.filter (fun x => (solicitationDay x).year == q.year)
  guard (events.all (fun x => (solicitationFailure service x).isSome))
  let faults := events.filter (fun x => solicitationFailure service x == some true)
  let days := (faults.map solicitationDay).eraseDups
  let intent := days.filter (fun d => faults.any (fun x => solicitationDay x == d && x.intentionalDisregard))
  let cost (d : Date) := ((faults.filter (fun x => solicitationDay x == d)).map (·.costCents)).sum
  let ordinary := days.length-intent.length
  let deliberate := (intent.map (fun d => max 200000 (cost d))).sum
  return ⟨ordinary,intent.length,2*Preparers.solicitation ordinary [] + deliberate⟩

def failuresByDay (service : Bool) (q : Solicitations) : List (Norm Effect) :=
  let bill := offerPenalty service q
  let counts := bill.getD ⟨0,0,0⟩
  [clause (!service) False (.duty "Exclude failures with established reasonable cause before aggregating by calendar day."),
   clause service False (.duty "Count intentional omissions of the federal availability notice by day, using section 6710(d)."),
   clause bill.isNone False (.missing "Valid dated events, government charge including handling, or evidence on a pending cause claim."),
   clause bill.isSome False (.units "ordinary failure days before annual limit" counts.ordinaryDays),
   clause bill.isSome False (.units "intentional failure days outside annual limit" counts.intentionalDays),
   clause bill.isSome False (.ratio counts.halfCents 200)]

def datedSolicitation (n : Nat) : Offer :=
  ⟨fundraisingLetter,.mail ⟨2025,1,n⟩ true,false,false,false,none,false,false,0,.notShown⟩

def annualLetters : Solicitations :=
  let regular := (List.range 13).map (fun n => datedSolicitation (n+1))
  ⟨2025,{datedSolicitation 14 with costCents := 490000, intentionalDisregard := true} :: regular⟩

def serviceOffer (day cost : Nat) : Offer :=
  {datedSolicitation day with
    appeal := {fundraisingLetter with exempt := true, political := false}
    specificInformationOrRoutineServiceOfferedForMoney := true
    readilyAvailableToIndividualFromFederalAgency := true
    totalFederalChargeCents := some 0
    intentionalDisregard := true
    costCents := cost}

def fundraiserDays : Rule := rule (failuresByDay false) annualLetters
def governmentDays : Rule := rule (failuresByDay true) ⟨2025,[serviceOffer 1 160000, serviceOffer 2 200100]⟩

theorem reasonable_cause_before_daily_cap :
    let a := {datedSolicitation 1 with intentionalDisregard := true, costCents := 300000}
    offerPenalty false annualLetters = some ⟨13,1,2490000⟩ ∧
    offerPenalty false ⟨2025,[{a with cause := .established},datedSolicitation 1]⟩ = some ⟨1,0,200000⟩ ∧
    offerPenalty false ⟨2025,[{a with cause := .pending}]⟩ = none ∧
    offerPenalty false ⟨2025,[a,{datedSolicitation 1 with costCents := 150001}]⟩ = some ⟨0,1,450001⟩ :=
  by decide +kernel

theorem intentional_services_charged_by_day :
    let a := serviceOffer 1 160000
    let b := serviceOffer 2 200100
    offerPenalty true ⟨2025,[a,b]⟩ = some ⟨0,2,400100⟩ ∧
    offerPenalty true ⟨2025,[a,{b with means := .broadcast ⟨2025,1,1⟩}]⟩ = some ⟨0,1,360100⟩ ∧
    offerPenalty true ⟨2025,[{a with intentionalDisregard := false}]⟩ = some ⟨0,0,0⟩ ∧
    offerPenalty true ⟨2025,[{a with cause := .established}]⟩ = some ⟨0,1,200000⟩ :=
  by decide +kernel
end TaxLaw.ReviewCorporate
