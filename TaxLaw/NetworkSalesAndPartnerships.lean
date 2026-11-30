import TaxLaw.ThrowbackForTheGroup
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Sale)
open California.Enterprise (Factor)

/-- Use a shared denominator for every interest. Corporations own
    all units. Partnership amounts count at the member's interest
    only if the partnership income and factors are included. -/
structure NetworkEntity where
  wholeMemberOrQualifiedPartnership : Bool
  interestUnits : Nat
  memberNow : Bool
  member2006 : Bool
  nonIntercompanyUSNetwork2006 : Nat
  nonIntercompanyUSCable2006 : Nat
  placedInServiceCAThisCalendarYear : Nat
  CAbenefitQualifiedOther : Nat
  eligibleLocalIndependentContractors : Nat
  deriving Repr,ToJson,FromJson

def amount2006 (cable : Bool) (x : NetworkEntity) :=
   if x.wholeMemberOrQualifiedPartnership && (x.memberNow || x.member2006) then
      x.interestUnits*(if cable then x.nonIntercompanyUSCable2006 else x.nonIntercompanyUSNetwork2006)
   else 0
def expendituresCA (x : NetworkEntity) :=
   if x.wholeMemberOrQualifiedPartnership && x.memberNow
   then x.interestUnits*(x.placedInServiceCAThisCalendarYear+x.CAbenefitQualifiedOther+
     x.eligibleLocalIndependentContractors) else 0

structure CableNetwork where
   year : Nat
   combinedMemberApportionedBySales : Bool
   commonUnit : Nat
   contributions : List NetworkEntity
   interestInSale : Nat
   providesVideoCableVoiceOrData : Bool
   premisesEquipment : Bool
   sale : Sale
   deriving Repr,ToJson,FromJson

def permitNetwork (p : CableNetwork) :=
   p.year≥2013 && p.commonUnit>0 && p.interestInSale≤p.commonUnit &&
   p.sale.amountOutsideNetIncome≤p.sale.amount &&
   p.contributions.all fun m => m.interestUnits≤p.commonUnit &&
        m.nonIntercompanyUSCable2006≤m.nonIntercompanyUSNetwork2006

def receipts2006 (x : CableNetwork) (c : Bool) := (x.contributions.map (amount2006 c)).sum
def investments (x : CableNetwork) := (x.contributions.map expendituresCA).sum

def QualifiedNetwork (x : CableNetwork) :=
   x.combinedMemberApportionedBySales ∧
   250000000*x.commonUnit≤investments x ∧
   receipts2006 x false < 2*receipts2006 x true ∧
   x.providesVideoCableVoiceOrData ∧ ¬x.premisesEquipment ∧ ¬Multistate.physical x.sale.route
   deriving Decidable

structure CableAmount where
   half : Bool
   sales : Factor
   unitsPerDollar : Nat
   deriving DecidableEq,Repr,ToJson

def cableSale (x : CableNetwork) : Option CableAmount :=
  if !permitNetwork x then none else
  let half := decide (QualifiedNetwork x)
  let combined := Multistate.salesTimesTwo {x.sale with qualifiesForHalf:=half}
  some ⟨half,⟨combined.here*x.interestInSale,combined.total*x.interestInSale⟩,2*x.commonUnit⟩

theorem half_of_assigned_sales (x : CableNetwork) (v : CableAmount) :
    cableSale x=some v ↔
      permitNetwork x ∧ (v.half ↔ QualifiedNetwork x) ∧
      v.unitsPerDollar=2*x.commonUnit ∧
      v.sales.total=2*Multistate.netPart x.sale*x.interestInSale ∧
      v.sales.here=(if Multistate.assigned x.sale.route then
          (if v.half then Multistate.netPart x.sale else 2*Multistate.netPart x.sale)*x.interestInSale
        else 0) := by
    obtain ⟨b,⟨h,t⟩,d⟩ := v
    simp [cableSale,Multistate.salesTimesTwo,Multistate.netPart]
    grind

def networkExample (partnerCost : Nat) : CableNetwork :=
  ⟨2025,true,2,[⟨true,2,true,true,100,50,200000000,0,0⟩,
     ⟨true,1,true,false,120,80,0,0,partnerCost⟩],1,true,false,
     ⟨101,0,.service true,false⟩⟩
end TaxLaw.CompanyGroupLaw
