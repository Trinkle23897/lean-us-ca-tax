import TaxLaw.Dependents

namespace TaxLaw.PersonalCredit
open Lean SourceReading TaxCode.Individual

structure CareEvent where
  paid : Nat
  under13AndEligibleAtService : Bool
  disabledSpouseOrEligiblePersonSharesHomeOverHalf : Bool
  caOnlyUnder13NeverMarriedParentsApartSupportCustodyAndLongerStay : Bool
  forGainfulWork : Bool
  inCA : Bool
  outsideHome : Bool
  eightHoursAtHomeRegularly : Bool
  overnightCamp : Bool
  nonresidentClientsAtFacility : Nat
  facilityCompensated : Bool
  compliesWithLocalRules : Bool
  paidDependentSpouseOrParentOfUnder13 : Bool
  paidOwnChildAge : Option Nat
  providerInfoOrDiligenceEstablished : Bool
  deriving ToJson, FromJson, Repr

def excludedProvider (e : CareEvent) :=
  e.paidDependentSpouseOrParentOfUnder13 || e.paidOwnChildAge.any (· < 19) ||
    !e.providerInfoOrDiligenceEstablished

def coveredCare (ca : Bool) (e : CareEvent) :=
  let child := e.under13AndEligibleAtService || (ca && e.caOnlyUnder13NeverMarriedParentsApartSupportCustodyAndLongerStay)
  let adult := e.disabledSpouseOrEligiblePersonSharesHomeOverHalf
  let center := e.nonresidentClientsAtFacility > 6 && e.facilityCompensated
  e.forGainfulWork && !excludedProvider e && !e.overnightCamp && (child || adult) &&
    (!ca || e.inCA) && (!center || e.compliesWithLocalRules) &&
    (!(center || e.outsideHome) || child || e.eightHoursAtHomeRegularly)

theorem local_only (e : CareEvent) (away : e.inCA = false) :
    coveredCare true e = false := by simp [coveredCare,away]

theorem overnight (ca : Bool) (e : CareEvent) (night : e.overnightCamp) :
    coveredCare ca e = false := by simp [coveredCare,night]

def deemed (persons : Nat) := 250 * min 2 persons
inductive Who where | neither | first | spouse
def monthlyEarnings (people a b : Nat) : Who → Nat × Nat
  | .neither => (a,b)
  | .first => (max a (deemed people),b)
  | .spouse => (a,max b (deemed people))

theorem never_deem_both (p x y : Nat) (s : Who) :
    (monthlyEarnings p x y s).1 = x ∨ (monthlyEarnings p x y s).2 = y := by
  cases s <;> simp [monthlyEarnings]

-- For 2025 only. The section's increased cap is first effective
-- after December 31, 2025 (P.L. 119-21 §70404(b)).
def benefitLimit (f : Filing) := if f == .mfs then 2500 else 5000

structure Plan where
  effectiveFiling : Filing
  qualifiedPlanAndProvider : Bool
  earned : Nat
  spouseEarned : Nat
  qualifiedCost : Nat
  paidByPlan : Nat

def excludable (b : Plan) :=
  let jointOrMarried := b.effectiveFiling == .mfj || b.effectiveFiling == .mfs
  let ceiling := if jointOrMarried then min b.earned b.spouseEarned else b.earned
  if b.qualifiedPlanAndProvider then min b.qualifiedCost
    (min b.paidByPlan (min ceiling (benefitLimit b.effectiveFiling))) else 0

def assistance : Article "US:129" := ⟨direct (fun _ : Plan => true)
  fun b => (excludable b,b.paidByPlan-excludable b)⟩

theorem benefit_paid_once (b : Plan) :
    excludable b + (b.paidByPlan-excludable b) = b.paidByPlan ∧ excludable b ≤ b.qualifiedCost := by
  unfold excludable; dsimp; split <;> omega

-- The section 21(c) dollar ceiling and the pool of uncredited
-- expenses are both reduced. Supplies must use different earnings
-- when only some income is taxable in CA.
structure CareBill where
  effectiveFiling : Filing
  federalAGI : Int
  persons : Nat
  bills : List CareEvent
  earned : Nat
  spouseEarned : Nat
  excludedBenefits : Nat
  offsetAgainstListedCosts : Nat
  priorYearCredit : Nat

def allowedCost (ca : Bool) (s : CareBill) :=
  ((s.bills.filter (coveredCare ca)).map (·.paid)).sum-s.offsetAgainstListedCosts

def caCareInput (s : CareBill) : California.Care :=
  ⟨s.persons,allowedCost true s,s.earned,s.spouseEarned,s.excludedBenefits,s.priorYearCredit⟩
def stateCare (s : CareBill) :=
  if s.effectiveFiling == .mfs then 0 else
    California.careCredit (caCareInput s) s.effectiveFiling s.federalAGI
def earnedCare (s : CareBill) :=
  if s.effectiveFiling == .mfs then 0 else
    D.cdcc2025 s.effectiveFiling s.persons (allowedCost false s)
      s.excludedBenefits s.earned s.spouseEarned s.federalAGI + s.priorYearCredit
def childCare : Article "US:21" := ⟨direct (fun _ => true) earnedCare⟩
def localCare : Article "CA:17052.6" := ⟨direct (fun _ => true) stateCare⟩

-- One domestic qualifying child age four, independent HOH, earnings
-- entirely taxable in California. §129 benefits paid on top of wages.
structure CareCase where
  baseWages : Nat
  verifiedHOHOneFourYearOldAndAllClaims : Bool
  event : CareEvent
  employerAssistance : Nat
  planQualified : Bool
  deriving Repr, ToJson, FromJson

structure CareReturn where
  fedCosts : Nat
  stateCosts : Nat
  excluded : Nat
  addedWages : Nat
  tentativeFederal : Int
  tentativeCA : Int
  owner : Personal.Output
  deriving Repr, ToJson

def claimCare (s : CareCase) : Except String CareReturn := do
  let e := s.event
  if !s.verifiedHOHOneFourYearOldAndAllClaims || s.baseWages < 40000 || s.baseWages > 150000 ||
    !e.under13AndEligibleAtService || e.caOnlyUnder13NeverMarriedParentsApartSupportCustodyAndLongerStay ||
    e.disabledSpouseOrEligiblePersonSharesHomeOverHalf || s.employerAssistance > e.paid ||
    (s.employerAssistance > 0 && (!s.planQualified || !coveredCare true e)) then
    throw "Verify ordinary in-state HOH wages and plan. Only ordinary nonoverlapping same-year expenses. Review benefits when services outside CA or otherwise ineligible."
  let k : Plan := ⟨.hoh,s.planQualified,s.baseWages,0,e.paid,s.employerAssistance⟩
  let excluded := excludable k
  let excess := s.employerAssistance-excluded
  let wages := s.baseWages+excess
  let z : CareBill := ⟨.hoh,wages,1,[e],wages,0,excluded,excluded,0⟩
  let input := Cases.derived .hoh (Cases.familyFacts Cases.daughter)
  let house := {input.base.household with wages := wages,childCareExpenses := allowedCost false z}
  let claims : California.Claims := {care := some {caCareInput z with persons := 0}}
  let st := {input.base.california with claims}
  let b := {input.base with household := house,california := st}
  let x := {input with base := b,credits := {excludedDependentCare := excluded}}
  let v ← Personal.calculate x
  return ⟨allowedCost false z,allowedCost true z,excluded,excess,earnedCare z,stateCare z,v⟩

def center (here : Bool) : CareCase :=
  let e : CareEvent := ⟨3000,true,false,false,true,here,true,true,false,12,true,true,false,none,true⟩
  ⟨70000,true,e,0,false⟩

set_option maxRecDepth 100000 in
theorem state_line :
    (claimCare (center false)).toOption.map (fun r => (r.owner.federal.line.cdcc,r.tentativeCA)) = some (600,0) ∧
    (claimCare (center true)).toOption.map (fun r => (r.owner.federal.line.cdcc,r.tentativeCA)) = some (600,258) := by decide +kernel

end TaxLaw.PersonalCredit
