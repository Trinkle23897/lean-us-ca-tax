import TaxLaw.ReadingGroup
import TaxLaw.HousingCredit
namespace TaxLaw.StateCreditLaw
open Lean
open TaxCode.Individual (Filing)
open PersonalCredit (Premises renterEligible rentGiven)
inductive RentedPlace where
 | dwelling | lotWithoutHome | mobileHomeLot (homeExempt218 : Bool)
 deriving Repr,ToJson,FromJson,DecidableEq

def validPremises : RentedPlace → Bool
 | .dwelling | .mobileHomeLot false => true
 | _ => false

structure Tenant where
  place : RentedPlace
  occupancy : Premises
  informationUnderPerjuryInPrescribedForm : Bool
  deriving Repr,ToJson,FromJson

def eligibleTenant (t : Tenant) :=
  validPremises t.place && t.informationUnderPerjuryInPrescribedForm && renterEligible t.occupancy

/-- 2025 FTB qualification records require six full months for a
    part-year resident. Occupancy of the principal home is a separate test. -/
def OnLease (x : Tenant) : Prop :=
  let p := x.occupancy
  (x.place=.dwelling ∨ x.place=.mobileHomeLot false) ∧
  x.informationUnderPerjuryInPrescribedForm ∧ 6≤p.fullResidentMonths ∧ p.fullResidentMonths≤12 ∧
  p.principalCAAtLeastHalfYear ∧ (p.exemptMoreThanHalfYear → p.possessoryTaxOrEquivalent) ∧
  ¬p.majorityWithPersonWhoClaimedTenant ∧ ¬p.ownHomeownerExemption ∧
  (p.spouseHomeownerExemption → p.separateResidencesAllYear)

theorem dwelling_and_exclusions (x : Tenant) : eligibleTenant x ↔ OnLease x := by
  have h : validPremises x.place ↔ x.place=.dwelling ∨ x.place=.mobileHomeLot false := by
    cases x.place <;> simp [validPremises]
    rename_i b
    cases b <;> simp
  simp only [eligibleTenant,renterEligible,OnLease,Bool.and_eq_true,h]
  simp;grind

structure TenantYear where
  tenant : Tenant
  filing : Filing
  californiaAGIFromAllSources : Int
  electedShare : California.Rent
  deriving Repr,ToJson,FromJson

def singleLimit (filing : Filing) := if California.narrow filing then 53994 else 107988
def rental2025 (x : TenantYear) :=
  if eligibleTenant x.tenant then rentGiven x.tenant.occupancy x.filing x.californiaAGIFromAllSources x.electedShare
  else 0

def annualChoice (x : TenantYear) : Nat :=
   match x.electedShare with
   | .noClaim => 0
   | .ordinary => if x.filing=.single ∨ x.filing=.mfs then 60 else 120
   | .jointHalf => if x.filing=.mfj then 60 else 0
   | .separateFull => if x.filing=.mfs then 120 else 0

theorem annual_amount_before_net_tax (x : TenantYear) (v : Nat) :
    some (rental2025 x)=some v ↔
     Rules.Clauses (OnLease x.tenant) (x.californiaAGIFromAllSources>singleLimit x.filing)
       0 (annualChoice x*x.tenant.occupancy.fullResidentMonths/12) 0 v := by
  have a : (California.renter x.filing x.californiaAGIFromAllSources x.electedShare).toNat =
     if x.californiaAGIFromAllSources>singleLimit x.filing then 0 else annualChoice x := by
      cases h : x.electedShare <;> cases f : x.filing <;>
       simp [California.renter,California.narrow,annualChoice,singleLimit,f,h] <;> grind
  have b : eligibleTenant x.tenant → renterEligible x.tenant.occupancy := by simp [eligibleTenant]
  simp only [rental2025,rentGiven,PersonalCredit.monthly,←dwelling_and_exclusions,a,
             Rules.Clauses,Option.some.injEq]
  by_cases c : eligibleTenant x.tenant <;> simp [c] <;> grind

structure CPI where
  taxYear : Nat
  priorLowLimit : Nat
  juneToJuneChangeInBasisPoints : Int
  deriving Repr,ToJson,FromJson

/-- A whole-dollar result using the June change supplied by DIR. -/
def adjustedTenantLimits (r : CPI) :=
  if r.taxYear<1999 || r.juneToJuneChangeInBasisPoints< -10000 then none else
  let low := (r.priorLowLimit*(10000+r.juneToJuneChangeInBasisPoints).toNat+5000)/10000
  some (low,2*low,r.taxYear*10000+801)

theorem index_then_double (r : CPI) (v : Nat × Nat × Nat) :
    adjustedTenantLimits r=some v ↔ 1999≤r.taxYear ∧ -10000≤r.juneToJuneChangeInBasisPoints ∧
      let scaled := r.priorLowLimit*(10000+r.juneToJuneChangeInBasisPoints).toNat
      10000*v.1≤scaled+5000 ∧ scaled+5000<10000*(v.1+1) ∧ v.2.1=2*v.1 ∧ v.2.2=r.taxYear*10000+801 := by
  obtain ⟨a,b,c⟩:=v
  simp [adjustedTenantLimits];omega

structure BudgetYear where
  taxYear : Nat
  higherBracket : Bool
  dependents17056 : Nat
  annualBudgetAuthorizesExpansion : Option Bool
  deriving Repr,ToJson,FromJson

/-- Amount before threshold, residence proration and net tax limits.
    The report (claimant count and mean) goes to the named committees. -/
def rentBudget (x : BudgetYear) : Option (Nat × Option Nat) :=
  if x.taxYear<1998 then none
  else if x.taxYear<2026 || x.annualBudgetAuthorizesExpansion==some false then
     some (if x.higherBracket then 120 else 60,none)
  else if x.annualBudgetAuthorizesExpansion==some true then
     some (if x.dependents17056>0 then 500 else 250,some ((x.taxYear+2)*10000+701))
  else none

theorem appropriation_controls_enhancement (x : BudgetYear) (v : Nat × Option Nat) :
    rentBudget x=some v ↔ 1998≤x.taxYear ∧
     (((x.taxYear<2026 ∨ x.annualBudgetAuthorizesExpansion=some false) ∧
       v=(if x.higherBracket then 120 else 60,none)) ∨
      (2026≤x.taxYear ∧ x.annualBudgetAuthorizesExpansion=some true ∧
       v=(if x.dependents17056=0 then 250 else 500,some ((x.taxYear+2)*10000+701)))) := by
  simp [rentBudget];grind

def lease (months : Nat) : Tenant :=
   ⟨.dwelling,⟨true,false,false,false,false,false,false,months⟩,true⟩
def tenantSingle (agi : Int) : TenantYear := ⟨lease 12,.single,agi,.ordinary⟩
end TaxLaw.StateCreditLaw
