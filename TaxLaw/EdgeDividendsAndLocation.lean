import TaxLaw.EdgeContracts
import TaxLaw.DividendCalifornia
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Member Territory insideUS validShare)
open California.Enterprise (Factor)

structure SaleToUS where
   destination : Territory
   imposesNetIncomeTax : Bool
   hasApportionmentLaw : Bool
   sellerMayBeTaxed : Bool
   purchaserIncluded : Bool
   deriving Repr,ToJson,FromJson

def locationRule (x : SaleToUS) :=
   (Multistate.stateRules x.imposesNetIncomeTax x.hasApportionmentLaw,
    Multistate.usAssignedSale x.destination x.sellerMayBeTaxed x.purchaserIncluded)

theorem jurisdiction_before_sale (x : SaleToUS) (v : Bool × Bool) :
   some (locationRule x)=some v ↔ (v.1 ↔ x.imposesNetIncomeTax ∧ x.hasApportionmentLaw) ∧
     (v.2 ↔ (x.destination=.state ∨ x.destination=.dc) ∧ x.sellerMayBeTaxed ∧ ¬x.purchaserIncluded) := by
   obtain ⟨a,b⟩ := v
   simp only [locationRule,Option.some.injEq,Prod.mk.injEq]
   rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b)]
   have domain : insideUS x.destination ↔ x.destination=.state ∨ x.destination=.dc := by
     cases x.destination <;> simp +decide
   simp [Multistate.stateRules,Multistate.usAssignedSale,domain,and_assoc];grind

/-- Dividend portions at a common valuation after eliminations. All
    national factors are unrounded. Return units of one quarter dollar. -/
structure IncomingDividend where
    payor : Member
    includedRecipient : Bool
    groupVoting : Factor
    paid : Nat
    otherwiseRemoved : Nat
    projectRemainder : Nat
    project : DRD.Project
    deriving Repr,ToJson,FromJson

def admissibleDividend (x : IncomingDividend) :=
   validShare x.groupVoting && !(activeFactors x.payor).isEmpty &&
   [x.payor.usProperty,x.payor.usSales,x.payor.usPayroll].all (fun f => f.here≤f.total) &&
   x.otherwiseRemoved+x.projectRemainder≤x.paid &&
   x.project.costForRealAlteration≤x.project.totalPerformanceCost

def eligibleDividend (x : IncomingDividend) :=
    Multistate.qualifiedEdge x.payor.groupFacts ∧ x.includedRecipient ∧
    2*x.groupVoting.here>x.groupVoting.total ∧ 5*(usAverage x.payor).here<(usAverage x.payor).total
    deriving Decidable

def qualifiesBuilding (x : DRD.Project) :=
    x.unrelatedCommission ∧ x.siteDeterminedByNatureNotContract ∧
    ¬x.operationsRentLeaseOrDepletion ∧ x.totalPerformanceCost<2*x.costForRealAlteration
    deriving Decidable

def quartersDeducted (x : IncomingDividend) : Option Nat :=
    if !admissibleDividend x then none else
    let selected := if DRD.buildingProject x.project then x.projectRemainder else 0
    some (if eligibleDividend x then 4*selected+3*(x.paid-x.otherwiseRemoved-selected) else 0)

theorem three_quarters_and_project (x : IncomingDividend) (v : Nat) :
   quartersDeducted x=some v ↔ admissibleDividend x ∧
    ((eligibleDividend x ∧ v=3*(x.paid-x.otherwiseRemoved)+
       (if qualifiesBuilding x.project then x.projectRemainder else 0)) ∨
     (¬eligibleDividend x ∧ v=0)) := by
  have project : DRD.buildingProject x.project ↔ qualifiesBuilding x.project := by
    simp [DRD.buildingProject,qualifiesBuilding];grind
  have limit : admissibleDividend x → x.otherwiseRemoved+x.projectRemainder≤x.paid := by
    simp [admissibleDividend];grind
  simp [quartersDeducted,project];grind

theorem never_taken_twice (x : IncomingDividend) (v : Nat)
    (ok : quartersDeducted x=some v) : v+4*x.otherwiseRemoved≤4*x.paid := by
    obtain ⟨h,e⟩ := (three_quarters_and_project ..).mp ok
    simp [admissibleDividend] at h
    grind

def bridgeProject (bp realCost : Nat) : IncomingDividend :=
   ⟨Multistate.abroad bp false,true,⟨51,100⟩,100000,20000,30000,
    ⟨true,realCost,100,false,true⟩⟩
end TaxLaw.CompanyGroupLaw
