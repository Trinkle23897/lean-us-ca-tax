import TaxLaw.PropertyAndPayInState
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (WhereSold Sale groupSales assigned netPart aggregate)
open California.Enterprise (Factor tangibleSaleHere)

inductive ExclusionReason where
  | exclusion | deduction | exemption | elimination | nonrecognition | other
  deriving Repr,ToJson,FromJson

structure FactorItem where
  before : Factor
  attributableToUnapportionedIncomeOrLoss : Factor
  reason : ExclusionReason
  deriving Repr,ToJson,FromJson

/-- §25128.9 applies to every factor and to prior formulas. A
    disallowed item in one place cannot remove weight in another. -/
def stripItem (x : FactorItem) : Option Factor :=
  let t := x.before
  let n := x.attributableToUnapportionedIncomeOrLoss
  if t.here>t.total || n.here>n.total || n.here>t.here || n.total-n.here>t.total-t.here then none
  else some ⟨t.here-n.here,t.total-n.total⟩

theorem only_apportioned_net (x : FactorItem) (v : Factor) :
   stripItem x=some v ↔
   let n := x.attributableToUnapportionedIncomeOrLoss
   n.here≤n.total ∧ v.here≤v.total ∧
    v.here+n.here=x.before.here ∧ v.total+n.total=x.before.total := by
  cases v
  simp [stripItem];grind

structure Shipment where
  deliveredHere : Bool
  shippedFromHere : Bool
  usGovernment : Bool
  sellerTaxableAtDestination : Bool
  otherMemberTaxableAtDestination : Bool
  sellerTaxableHere : Bool
  deriving Repr,ToJson,FromJson

/-- Post-2010. For the combined group, throwback depends on any
    member at destination. The seller may itself have no CA tax. -/
def goods (combined : Bool) (x : Shipment) : WhereSold :=
   .goods x.usGovernment x.deliveredHere x.shippedFromHere
     (x.sellerTaxableAtDestination || (combined && x.otherMemberTaxableAtDestination))

def location (x : Shipment) := (assigned (goods false x),assigned (goods true x))

def InState (combined : Bool) (x : Shipment) : Prop :=
  if x.usGovernment then x.shippedFromHere
  else x.deliveredHere ∨ (x.shippedFromHere ∧ ¬x.sellerTaxableAtDestination ∧
     (combined → ¬x.otherMemberTaxableAtDestination))

theorem group_destination (x : Shipment) (v : Bool × Bool) :
   some (location x)=some v ↔
   (v.1 ↔ InState false x) ∧ (v.2 ↔ InState true x) := by
  obtain ⟨a,b⟩ := v
  simp only [location,Option.some.injEq,Prod.mk.injEq]
  rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b)]
  cases g : x.usGovernment <;> simp [InState,assigned,goods,tangibleSaleHere,g,iff_comm]

theorem member_nexus_not_required (s : Shipment) :
   (location {s with sellerTaxableHere:=false}).2 = (location s).2 := rfl

/-- An entry represents a disjoint part of a receipt attributable
    to one service benefit, use, customer, or physical location. -/
def marketLocation (x : Nat × WhereSold) :=
   if x.1<2013 || Multistate.physical x.2 then none else some (assigned x.2)

def MarketResult (place : WhereSold) (v : Bool) : Prop :=
   match place with
   | .goods .. => False
   | .service b | .intangible b | .marketable b | .realEstate b | .rentedTangible b => v=b

theorem use_benefit_or_situs (x : Nat × WhereSold) (v : Bool) :
   marketLocation x=some v ↔ 2013≤x.1 ∧ MarketResult x.2 v := by
  cases h : x.2 <;> simp [marketLocation,Multistate.physical,assigned,MarketResult,h] <;> grind

def usableSale (x : Sale) :=
   x.amountOutsideNetIncome≤x.amount && (!x.qualifiesForHalf || !Multistate.physical x.route)

def totalSales (xs : List Sale) :=
   if xs.all usableSale then some (groupSales xs) else none

theorem sales_without_rounding (xs : List Sale) (v : Factor) :
   totalSales xs=some v ↔ (∀ x∈xs,usableSale x) ∧
      v.total=(xs.map fun x => 2*netPart x).sum ∧
      v.here=(xs.map fun x => if assigned x.route then
             if x.qualifiesForHalf then netPart x else 2*netPart x else 0).sum := by
   cases v
   simp [totalSales,groupSales,aggregate,Function.comp_def,Multistate.salesTimesTwo];grind

theorem sales_bounded (xs : List Sale) : (groupSales xs).here≤(groupSales xs).total := by
  apply Multistate.total_factor
  simp [Multistate.salesTimesTwo];grind

def goodsOut (taxable : Bool) : Shipment := ⟨false,true,false,false,taxable,true⟩
end TaxLaw.CompanyGroupLaw
