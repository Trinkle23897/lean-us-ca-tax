import TaxLaw.Dependents

namespace TaxLaw.PersonalCredit
open SourceReading Lean TaxCode.Individual

theorem no_early_reinstatement (s : Denied) (v y : Nat) (fraud : s.fraud = some v)
    (within : v < y ∧ y ≤ v+10) :
    disallowed y {s with requiredEligibilityProofProvided := true} = true := by
  simp [disallowed,stillBarred,fraud,within.1,within.2]

structure CreditFiler where
  input : Personal.Input
  h : Household
  qualifications : Option (List Kin.Qualifications)
  timelyDependentsIdentifiedAndEligible : Bool
  fullYearOrClosedForDeath : Bool
  history : Denied
  agi : Int
  magi : Int
  earned : Int
  socialSecurityTaxes : Int
  earnedCredit : Int
  taxRoom : Int

def eligibleFiler (x : CreditFiler) :=
  x.timelyDependentsIdentifiedAndEligible && x.fullYearOrClosedForDeath && !disallowed 2025 x.history

def separateChildCredits (x : CreditFiler) :=
  let k := Personal.counts x.input x.h x.qualifications
  let f := x.h.filing
  let arg := D.actcStatute f x.magi k x.taxRoom x.earned x.socialSecurityTaxes x.earnedCredit
    (Personal.has2555 x.input)
  let form := if Personal.has2555 x.input then 0 else
    D.actcForm f x.magi k x.taxRoom x.earned x.socialSecurityTaxes x.earnedCredit
  (k,D.ctcNonrefundable f x.magi k x.taxRoom,Personal.RefundComparison.mk arg form)

def children : Article "US:24" := ⟨direct eligibleFiler separateChildCredits⟩
def federalEIC : Article "US:32" := ⟨direct eligibleFiler
  (fun x => Personal.earnedCredit x.input x.h x.earned x.agi x.qualifications)⟩

theorem both_numbers_for_eic (x : Personal.Input) (h : Household) (e agi : Int)
    (qs : Option (List Kin.Qualifications)) (joint : h.filing = .mfj)
    (one : x.elections.headEmploymentSSN) (missing : x.elections.spouseEmploymentSSN = false) :
    Personal.earnedCredit x h e agi qs = 0 ∧ Personal.taxId x h = true := by
  simp [Personal.earnedCredit,Personal.taxId,joint,one,missing]

structure FosterFacts where
  oldestFosterAge : Nat
  eligiblePlacement : Bool
  titleIVEThroughCountyOrTribalAgreement : Bool
  voluntaryPlacementOrCourtOrder : Bool
  deriving ToJson, FromJson, Repr

def historyOK (x : FosterFacts) :=
  x.oldestFosterAge ≥ 13 && x.eligiblePlacement && x.titleIVEThroughCountyOrTribalAgreement &&
    x.voluntaryPlacementOrCourtOrder

structure EarnedCA where
  household : Household
  income : California.EarnedClaim
  agi : Int
  share10000 : Int
  properCAIdsIncludingITIN : Bool
  filingResidenceAndClassificationOK : Bool
  disqualifyingHistory : Denied
  primaryFoster : Option FosterFacts
  spouseFoster : Option FosterFacts

def caEarnings (x : EarnedCA) : California.Refundables :=
  if !x.properCAIdsIncludingITIN || !x.filingResidenceAndClassificationOK ||
    disallowed 2025 x.disqualifyingHistory then {}
  else
    let c := {x.income with
                eligibleHeadFosterHistory := x.primaryFoster.any historyOK,
                eligibleSpouseFosterHistory := x.spouseFoster.any historyOK}
    California.refundables x.household x.agi c x.share10000

def californiaEIC : Article "CA:17052" := ⟨direct (fun _ => true) (fun q => (caEarnings q).eitc)⟩
def young : Article "CA:17052.1" := ⟨direct (fun _ => true) (fun q => (caEarnings q).young)⟩
def foster : Article "CA:17052.2" := ⟨direct (fun _ => true) (fun q => (caEarnings q).foster)⟩

theorem no_id (q : EarnedCA) (missing : q.properCAIdsIncludingITIN = false) :
    caEarnings q = {} := by simp [caEarnings,missing]

-- Scenario on the same full-year basis as Form 3514. No state or
-- federal disallowance is assumed solely from the other agency's records.
structure FosterApplicant where
  age : Nat
  placement : FosterFacts
  federalEmploymentNumber : Bool
  itinOrSSNAcceptedByCA : Bool
  wages : Nat
  federalHistory : Denied
  stateHistory : Denied
  verifiedUnmarriedIndependentResidentWagesNoOtherTests : Bool
  deriving Repr, ToJson, FromJson

def applyFoster (t : FosterApplicant) : Except String Personal.Output := do
  let valid := fun d : Denied => !d.fraud.any (· ≥ 2025) && !d.recklessNotFraud.any (· ≥ 2025)
  if !t.verifiedUnmarriedIndependentResidentWagesNoOtherTests ||
      !valid t.stateHistory || !valid t.federalHistory || t.age < 18 || t.placement.oldestFosterAge > t.age then
    throw "Check dates, SSN/ITIN, Form 8862 and history of any erroneous claim with each agency independently"
  let h : Household := {filing := .single,head := ⟨t.age,false⟩,wages := t.wages}
  let c : California.EarnedClaim := {
    earned := t.wages,investments := 0,daysInCalifornia := 365,qualifyingChildren := 0,
    compensation := t.wages,eligibleHeadFosterHistory := historyOK t.placement}
  let a := California.Examples.owner
  let e := if t.itinOrSSNAcceptedByCA && !disallowed 2025 t.stateHistory then some c else none
  let k := {a.california with claims := {earned := e}}
  let x : Personal.Input := {
    base := {a with household := h,california := k},elections := {headEmploymentSSN := t.federalEmploymentNumber},
    credits := {ineligibleForEIC := disallowed 2025 t.federalHistory}}
  let r ← Personal.calculate x
  let ca : EarnedCA := ⟨h,c,t.wages,10000,t.itinOrSSNAcceptedByCA,true,t.stateHistory,some t.placement,none⟩
  if r.california.refundable != caEarnings ca then throw "3514 credit reconciliation failed"
  return r

def formerYouth (n : Nat) : FosterApplicant :=
  let clear : Denied := ⟨none,none,false,false⟩
  ⟨25,⟨n,true,true,true⟩,true,true,10000,clear,clear,true⟩

set_option maxRecDepth 100000 in
theorem placement_age :
    (applyFoster (formerYouth 12)).toOption.map (·.california.refundable.foster) = some 0 ∧
    (applyFoster (formerYouth 13)).toOption.map (·.california.refundable.foster) = some 1189 := by decide +kernel

end TaxLaw.PersonalCredit
