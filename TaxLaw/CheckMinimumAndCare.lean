import TaxLaw.StatutoryCheck
import TaxLaw.Capital
import TaxLaw.DependentCare

namespace TaxLaw.CheckMinimumAndCare
open Lean StatutoryCheck
open TaxCode.Individual (Filing)
open California (percent pos)

structure Minimum where
  status : Filing
  residentTaxableBeforeZeroFloor : Int
  addsForStandardDeduction : Nat
  otherNetNonbusinessAdjustments : Int
  federalBondPreference : Nat
  minimumForeignCredit : Nat
  business : Option California.BusinessAMT
  childEarningsIfLimited : Option Nat
  taxBeforeCredits17041or17048 : Nat
  included17560d1AndE1 : Nat
  creditsExcludingBelowTMTAnd17039a7 : Nat
  availablePriorDeferralCredit : Nat
  deriving Repr, ToJson, FromJson

structure Tax where
  minimumBase : Int
  tentative : Int
  regularBeforeCredits : Nat
  additional : Int
  minimumCreditUsed : Int
  unusedPriorCredit : Int
  deriving Repr, ToJson, DecidableEq

def adjusted (m : Minimum) := California.fullAMTI m.status
  (m.residentTaxableBeforeZeroFloor + (m.addsForStandardDeduction:Int) + m.otherNetNonbusinessAdjustments +
    (m.business.map California.businessAMT).getD 0)

def regular (m : Minimum) := m.taxBeforeCredits17041or17048 - m.included17560d1AndE1

def credit (m : Minimum) (tentative : Int) :=
  Capital.minimumCredit (m.availablePriorDeferralCredit : Int)
    ((regular m : Int) - (m.creditsExcludingBelowTMTAnd17039a7 : Int)) tentative

private def gap : Outcome Tax := .needs "Reconcile §17560 components of regular tax."

def determine (m : Minimum) : Outcome Tax :=
  if m.included17560d1AndE1 > m.taxBeforeCredits17041or17048 then gap else
    let a := adjusted m
    let t := California.tentative m.status a m.childEarningsIfLimited
    let used := credit m t
    .ordinary ⟨a,t,regular m,California.addAMT (regular m) t,used,(m.availablePriorDeferralCredit:Int)-used⟩

def businessAmount : Option California.BusinessAMT → Int
  | none => 0
  | some b => if b.grossReceipts ≥ 1000000 then b.businessAdjustments else min 0 (-b.taxableBusinessIncome)

def Annual (m : Minimum) (y : Outcome Tax) :=
  let raw := m.residentTaxableBeforeZeroFloor + (m.addsForStandardDeduction:Int) +
    m.otherNetNonbusinessAdjustments + businessAmount m.business
  let a := California.fullAMTI m.status raw
  let t := percent (pos (a - California.amtExemption m.status a m.childEarningsIfLimited)) 7
  let r : Int := regular m
  let available : Int := m.availablePriorDeferralCredit
  let remaining := r - (m.creditsExcludingBelowTMTAnd17039a7 : Int)
  (m.taxBeforeCredits17041or17048 < m.included17560d1AndE1 ∧ y = gap) ∨
  (m.included17560d1AndE1 ≤ m.taxBeforeCredits17041or17048 ∧
    ∃ extra claim rest : Int, r + extra = max r t ∧
      claim = max 0 (min available (remaining - t)) ∧ claim + rest = available ∧
      y = .ordinary ⟨a,t,regular m,extra,claim,rest⟩)

theorem against_regular (m : Minimum) (y : Outcome Tax) : determine m = y ↔ Annual m y := by
  have amount : businessAmount m.business = (m.business.map California.businessAMT).getD 0 := by
    cases m.business <;> simp [businessAmount,California.businessAMT,pos]
    split <;> split <;> omega
  have diff (x t e : Int) : x+e = max x t ↔ e = California.addAMT x t := by
    have := California.higher_of_two x t
    omega
  have limit (t : Int) : max 0 (min (m.availablePriorDeferralCredit:Int)
      ((regular m:Int)-(m.creditsExcludingBelowTMTAnd17039a7:Int)-t)) = credit m t := by
    unfold credit Capital.minimumCredit
    omega
  have unused (a b n : Int) : a+b = n ↔ b = n-a := by omega
  simp only [Annual, amount, diff, limit, unused]
  by_cases valid : m.included17560d1AndE1 ≤ m.taxBeforeCredits17041or17048 <;>
    simp [determine,adjusted,California.tentative,valid] <;> grind

def stock : Minimum := ⟨.single,170000,5706,100000,700,1500,none,none,9600,0,100,2000⟩
def minimum := rule Annual determine against_regular stock
def prior := rule Annual determine against_regular {stock with otherNetNonbusinessAdjustments := 0}

theorem federal_only (m : Minimum) (bond foreign : Nat) :
    determine {m with federalBondPreference := bond,minimumForeignCredit := foreign} = determine m := rfl

structure Custody where
  under13WhenCaredFor : Bool
  incapableOfSelfCareAtService : Bool
  parentsNeverMarriedAndApartLastSixMonths : Bool
  parentSupport : Nat
  totalSupport : Nat
  nightsHere : Nat
  nightsOtherParent : Nat
  deriving Repr, ToJson, FromJson

def child (c : Custody) :=
  (c.under13WhenCaredFor || c.incapableOfSelfCareAtService) && c.parentsNeverMarriedAndApartLastSixMonths &&
  c.parentSupport*2 > c.totalSupport && c.nightsHere+c.nightsOtherParent ≥ 183 && c.nightsHere > c.nightsOtherParent

def Treated (c : Custody) :=
  (c.under13WhenCaredFor ∨ c.incapableOfSelfCareAtService) ∧ c.parentsNeverMarriedAndApartLastSixMonths ∧
  c.parentSupport > c.totalSupport/2 ∧ 365 < 2*(c.nightsHere+c.nightsOtherParent) ∧ c.nightsOtherParent < c.nightsHere

theorem custody_test (c : Custody) : child c ↔ Treated c := by
  simp [child,Treated]
  grind

structure Parent where
  specialChild : Custody
  cost : PersonalCredit.CareEvent
  adjustedFederalAGI : Int
  earningsSubjectToStateTax : Nat
  activePayNotAlreadyIncluded : Nat
  amountOfAvailableTax : Nat
  deriving Repr, ToJson, FromJson

def confirmed (p : Parent) :=
  p.specialChild.nightsHere+p.specialChild.nightsOtherParent ≤ 365 &&
    p.specialChild.parentSupport ≤ p.specialChild.totalSupport

def event (p : Parent) (qualifies : Bool) :=
  {p.cost with
    caOnlyUnder13NeverMarriedParentsApartSupportCustodyAndLongerStay :=
      qualifies && p.specialChild.under13WhenCaredFor
    disabledSpouseOrEligiblePersonSharesHomeOverHalf :=
      p.cost.disabledSpouseOrEligiblePersonSharesHomeOverHalf ||
      (qualifies && p.specialChild.incapableOfSelfCareAtService)}

def compute (p : Parent) : Outcome Int :=
  if !confirmed p then .needs "Check the support total and exclusive nights." else
  let v := if PersonalCredit.coveredCare true (event p (child p.specialChild)) then p.cost.paid else 0
  let earned := p.earningsSubjectToStateTax+p.activePayNotAlreadyIncluded
  let n := California.careCredit ⟨1,v,earned,0,0,0⟩ .single p.adjustedFederalAGI
  .ordinary (min n p.amountOfAvailableTax)

def allowance (p : Parent) (qualified : Bool) : Int :=
  let rate := max 20 (35-(pos (p.adjustedFederalAGI-15000)+1999)/2000)
  let cost := if PersonalCredit.coveredCare true (event p qualified) then p.cost.paid else 0
  let base := min (p.earningsSubjectToStateTax+p.activePayNotAlreadyIncluded) (min cost 3000)
  let state := if p.adjustedFederalAGI ≤ 40000 then 50 else if p.adjustedFederalAGI ≤ 70000 then 43 else 34
  min (p.amountOfAvailableTax:Int)
    (if p.adjustedFederalAGI > 100000 then 0 else percent (percent base rate) state)

def Taken (p : Parent) (y : Outcome Int) :=
  (¬confirmed p ∧ y = .needs "Check the support total and exclusive nights.") ∨
  (confirmed p ∧ ∃ b, (b = true ↔ Treated p.specialChild) ∧ y = .ordinary (allowance p b))

theorem local_service (p : Parent) (y : Outcome Int) : compute p = y ↔ Taken p y := by
  simp only [Taken,compute,←custody_test]
  cases confirmed p
  · simp
    exact eq_comm
  cases child p.specialChild <;>
    simp [allowance,California.careCredit,Nat.min_comm,Int.min_comm] <;> exact eq_comm

def family : Parent :=
  ⟨⟨true,false,true,7000,11000,201,160⟩,⟨3000,false,false,false,true,true,true,false,false,
     8,true,true,false,none,true⟩,40000,0,40000,1300⟩

def care := rule Taken compute local_service family
theorem paid_in_state :
    compute family = .ordinary 330 ∧
    compute {family with cost := {family.cost with inCA := false}} = .ordinary 0 ∧
    compute {family with specialChild := {family.specialChild with parentSupport := 5500}} = .ordinary 0 :=
    by decide +kernel

def older : Parent :=
  {family with
    specialChild := ⟨false,true,true,7000,11000,150,120⟩
    cost := {family.cost with outsideHome := false, nonresidentClientsAtFacility := 0}}

theorem care_after_thirteen :
    compute older = .ordinary 330 ∧
    compute {older with cost := {older.cost with outsideHome := true}} = .ordinary 0 :=
    by decide +kernel
end TaxLaw.CheckMinimumAndCare
