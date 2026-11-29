import TaxLaw.MovingResearchCreditsToPayroll
namespace TaxLaw.ExpenseLaw
open Lean
/-- §41(e) cash payment. Qualified entity excludes S,
    personal holding and service corporations. The state
    additionally recognizes certain organizations under
    §23609(e). Both components of the old base period
    amount have already been determined. -/
structure BasicPayment where
  eligibleCorporation : Bool
  writtenCashPayment : Bool
  performedByPayeeOrException6COrD : Bool
  qualifiesOrganizationFederal : Bool
  stateIndustryAndHospitalException : Bool
  usBasicInvestigationWithoutCommercialObjective : Bool
  basicOrAppliedResearchCalifornia : Bool
  commercialStyleOrMineralExploration : Bool
  socialSciencesArtsOrHumanities : Bool
  money : Nat
  minimumBasic : Nat
  maintenanceOfEffort : Nat
  deriving Repr, ToJson, FromJson

inductive ClaimType where | federal | caPerson | caCorp
  deriving DecidableEq, Repr

def basicEligible (r : ClaimType) (p : BasicPayment) :=
 p.eligibleCorporation && p.writtenCashPayment &&
 p.performedByPayeeOrException6COrD && !p.socialSciencesArtsOrHumanities &&
   match r with
   | .federal => p.qualifiesOrganizationFederal && p.usBasicInvestigationWithoutCommercialObjective
   | .caCorp => p.basicOrAppliedResearchCalifornia && !p.commercialStyleOrMineralExploration &&
        (p.qualifiesOrganizationFederal || p.stateIndustryAndHospitalException)
   | .caPerson => false

/-- Returns: amount subject to treatment as contract research,
    segregated excess, gross credit in cents. -/
structure ResearchSplit where
  contractPortion : Nat
  basicOnly : Nat
  creditInCents : Nat
  deriving DecidableEq,Repr,ToJson

def basic41 (r : ClaimType) (p : BasicPayment) :=
 let k := if basicEligible r p then p.money else 0
 let b := min k (p.minimumBasic+p.maintenanceOfEffort)
 ResearchSplit.mk b (k-b) ((k-b)*(if r=.caCorp then 24 else 20))

def MaySplit (r : ClaimType) (p : BasicPayment) :=
 p.eligibleCorporation ∧ p.writtenCashPayment ∧ p.performedByPayeeOrException6COrD ∧
  ¬p.socialSciencesArtsOrHumanities ∧
   (r=.federal ∧ p.qualifiesOrganizationFederal ∧ p.usBasicInvestigationWithoutCommercialObjective ∨
    r=.caCorp ∧ p.basicOrAppliedResearchCalifornia ∧ ¬p.commercialStyleOrMineralExploration ∧
      (p.qualifiesOrganizationFederal ∨ p.stateIndustryAndHospitalException))

theorem one_basic_pool (r : ClaimType) (p : BasicPayment) (v : ResearchSplit) :
   some (basic41 r p)=some v ↔
     (MaySplit r p → v.contractPortion+v.basicOnly=p.money) ∧
     (¬MaySplit r p → v.contractPortion+v.basicOnly=0) ∧
     v.contractPortion≤p.minimumBasic+p.maintenanceOfEffort ∧
     (v.basicOnly>0 → v.contractPortion=p.minimumBasic+p.maintenanceOfEffort) ∧
     v.creditInCents=(if r=.caCorp then 24 else 20)*v.basicOnly := by
  have gate : basicEligible r p ↔ MaySplit r p := by
     cases r <;> simp [basicEligible,MaySplit] <;> grind
  obtain ⟨b,c,d⟩ := v
  simp only [basic41,←gate]
  cases basicEligible r p <;> cases r <;> simp <;> omega

def grossBasic (commercial : Bool) : BasicPayment :=
  ⟨true,true,true,true,false,!commercial,true,false,false,90000,25000,5000⟩

open Research (Offset Coordination Kind)
deriving instance Repr, ToJson, FromJson for Kind

/-- Timely irrevocable §280C election, gross amount
    determined after any group rules. Rate by claimant.
    Individual rate uses §17041, without §17043. -/
def coordinated (r : ClaimType) (x : Kind × Offset) :=
  match r with
  | .federal => Research.coordinate 2100 x.2
  | .caPerson => Research.coordinate 1230 x.2
  | .caCorp => Research.caOffset x.1 x.2

def retainBP (r : ClaimType) (k : Kind) :=
 match r,k with
 | .federal,_ => 7900
 | .caPerson,_ => 8770
 | .caCorp,.regular => 9116
 | .caCorp,.bank => 8916
 | .caCorp,.sCorp => 9850

theorem reduce_credit_or_cost (r : ClaimType) (x : Kind × Offset) (v : Coordination) :
   some (coordinated r x)=some v ↔
     ((x.2.timelyReducedCreditElection ∧ v.reducesExpense=0 ∧
          v.earned=(x.2.gross*retainBP r x.1+5000)/10000) ∨
       (¬x.2.timelyReducedCreditElection ∧ v.reducesExpense=x.2.gross ∧ v.earned=x.2.gross)) := by
  obtain ⟨k,⟨amount,elected⟩⟩ := x
  obtain ⟨m,n⟩ := v
  cases r <;> cases k <;> cases elected <;> simp [coordinated,Research.caOffset,Research.coordinate,retainBP,eq_comm]
end TaxLaw.ExpenseLaw
