import TaxLaw.SupplementInDisaster
import TaxLaw.HistoricalGrants
namespace TaxLaw.DamageLaw
open Lean
open California Parcel
structure Submitted where
 amountOnEligibleProperty : Nat
 regularUnder194or195 : Bool
 supplementalUnder194point9 : Bool
 submissionStamp : Nat
 minuteOfDay : Nat
 deriving Repr,FromJson,ToJson
structure CountyReport where
 eligibleCounty : Bool
 ordinance194point9 : Bool
 mostRecentInstallment : Date
 distinctDeferralsForThisInstallment : List Submitted
 deriving Repr,FromJson,ToJson
def acceptedFor (supp : Bool) (d : Date) (r : Submitted) :=
 if supp then r.supplementalUnder194point9 && (r.submissionStamp<d.stamp ||
   (r.submissionStamp==d.stamp && r.minuteOfDay≤17*60)) else r.regularUnder194or195
def batch (s : Bool) (x : CountyReport) := x.distinctDeferralsForThisInstallment.filter (acceptedFor s x.mostRecentInstallment)
def toDirector (s : Bool) (x : CountyReport) :=
 if x.eligibleCounty && (!s || x.ordinance194point9) then
  let day:=if s then 31 else 15
  some (following 1 day 5 day x.mostRecentInstallment,((batch s x).map Submitted.amountOnEligibleProperty).sum)
 else none
theorem by_five (x : CountyReport) (t : Submitted) :
 t∈batch true x ↔ t∈x.distinctDeferralsForThisInstallment ∧ t.supplementalUnder194point9 ∧
 t.submissionStamp≤x.mostRecentInstallment.stamp ∧
 (x.mostRecentInstallment.stamp=t.submissionStamp → t.minuteOfDay≤1020) := by
 simp [batch,acceptedFor];grind
theorem tax_collector_certifies (s : Bool) (x : CountyReport) (v : Option (Date × Nat)) :
 some (toDirector s x)=some v ↔
 if ¬x.eligibleCounty ∨ (s ∧ ¬x.ordinance194point9) then v=none else
 v=some ((if s then following 1 31 5 31 else following 1 15 5 15) x.mostRecentInstallment,
   ((batch s x).map Submitted.amountOnEligibleProperty).sum) := by
 cases s <;>simp [toDirector] <;>grind
structure Certified where
 qualifyingCountyAmount194point2or3 : Nat
 countyCertified : Date
 financeVerified : Bool
 certificationReceivedByController : Option Date
 specifiedNonworkingDays : List Date
 deriving Repr,FromJson,ToJson
def cashAid (x : Certified) :=
 let endDate:=Statute.plusDays 30 x.countyCertified
 if !x.financeVerified then some (endDate,0,none) else
 match x.certificationReceivedByController with
 | none=>some (endDate,x.qualifyingCountyAmount194point2or3,none)
 | some d=>(TraderRights.businessAfter d 10 x.specifiedNonworkingDays).map
       (fun day=>(endDate,x.qualifyingCountyAmount194point2or3,some day))
theorem on_receipt (x : Certified) (v : Date × Nat × Option Date) :
 cashAid x=some v ↔
 v.1=Statute.plusDays 30 x.countyCertified ∧
 (if x.financeVerified then
    v.2.1=x.qualifyingCountyAmount194point2or3 ∧
    (match x.certificationReceivedByController with
     | none=>v.2.2=none
     | some d=> v.2.2.isSome ∧ TraderRights.businessAfter d 10 x.specifiedNonworkingDays=v.2.2)
 else v.2=(0,none)) := by
 rcases v with ⟨a,b,c⟩
 cases h:x.certificationReceivedByController with
 | none=>simp [cashAid,h];grind
 | some d=>
   cases z:TraderRights.businessAfter d 10 x.specifiedNonworkingDays <;>
     simp [cashAid,h,z] <;>grind
def debtToState (x : Date × Nat) := (following 4 30 12 31 x.1,x.2)
theorem same_allocation (x : Date × Nat) (v : Date × Nat) :
 some (debtToState x)=some v ↔ v.2=x.2 ∧ v.1=following 4 30 12 31 x.1 := by
 rcases v with ⟨a,b⟩;simp [debtToState];grind
inductive Matter where
 | allocation | repayment | chapterGuidelines | eligibleCountyClaimReview | other
 deriving Repr,FromJson,ToJson,DecidableEq
def agency (director : Bool) (m : Matter) :=
 if director then m==.chapterGuidelines || m==.eligibleCountyClaimReview else m==.allocation || m==.repayment
theorem responsibility (director : Bool) (m : Matter) (v : Bool) :
 some (agency director m)=some v ↔
 (v ↔ (director ∧ (m=.eligibleCountyClaimReview ∨ m=.chapterGuidelines)) ∨
   (¬director ∧ (m=.allocation ∨ m=.repayment))) := by
 cases director <;>simp [agency,ExclusionLaw.sameAnswer v] <;>grind
def deferredClaims (m : Nat) : CountyReport :=
 ⟨true,true,⟨2025,4,10⟩,[⟨4800,true,false,20250408,837⟩,⟨6000,false,true,20250410,m⟩]⟩
end TaxLaw.DamageLaw
