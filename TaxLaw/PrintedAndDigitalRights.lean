import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
def publishingTerms : Publications → Terms
 | .subscription duringTerm made paid => claim "6362.3" duringTerm
    (made≥19910715 || paid≥19910715)
 | .circular ordered delivered owned => claim "6379.5" (ordered && delivered) (!owned)
 | .addresses list oneUse => claim "6379.8" list (!oneUse)
 | .digitalCopy year reproduction => claim "6362.4" reproduction (year<2027)
 | .service y human afterRequest cloud => claim "6372.1" (y≥2027 && human && afterRequest) cloud

theorem publishing_result (x : Publications) : published x = (publishingTerms x).classify := by
 cases x <;> simp [publishingTerms,published,claim,Terms.classify,on] <;> grind

def publicationsAt (k : String) (x : Publications) := byNumber k (published x)

theorem terms_of_publication (k : String) (x : Publications) (v : Effect) :
 publicationsAt k x=some v ↔ entitlement (publishingTerms x) k v := by
 rw [publicationsAt,publishing_result,authorized_effect]

def issueSubject (x : Paper) := x.issueOrIngredient && x.averageAtMostThreeMonths &&
   (x.isNewspaper || periodical x)
def byCirculation (x : Paper) := x.free || (!x.isNewspaper && x.soldOnSubscriptionMailedOrCarrier)
def byAssociation (x : Paper) := (x.publisherOrPurchaser501c3 &&
    (x.memberDuesOrContributor || x.publisherNoAdvertisingOrAdRevenue)) ||
    (x.nonprofitDistributionForMembership && 100*x.printingCost < 10*x.periodDues)

def issueSubjectTo (org : Bool) (x : Paper) := if org then forMembers x else circulate x

theorem distributed_edition (club : Bool) (x : Paper) (b : Bool) :
 some (issueSubjectTo club x)=some b ↔
   (b ↔ issueSubject x ∧ (if club then byAssociation x else byCirculation x)) := by
 have distinct : periodical x → ¬x.isNewspaper := by simp [periodical];grind
 cases club <;>
   simp [issueSubjectTo,issueSubject,forMembers,circulate,coversIssues,byAssociation,byCirculation] <;> grind

theorem ad_area (issuesIn12Months : List (Nat × Nat)) :
 excessiveAdvertising issuesIn12Months ↔
   (issuesIn12Months.filter (fun x => 90*x.2 < 100*x.1)).length > issuesIn12Months.length/2 := by
 have scale : (fun a : Nat × Nat => decide (90*a.2 < 100*a.1))=
              (fun (ads,total) => decide (10*ads>9*total)) := by
   funext a
   cases a; simp;omega
 unfold excessiveAdvertising
 rw [scale]
 simp;omega

def newsletter (cost : Nat) : Paper :=
 ⟨false,4,true,false,false,true,true,false,true,false,true,false,true,cost,10000⟩

structure MasterSound where
 recordingIndustrySoundMaster : Bool
 customerProducesMaster : Bool
 paidToRecordingStudio : Bool
 grossCents : Nat
 otherwiseTaxableTangibleCents : Nat
 artisticCopyrightAndIntangibleServicesCents : Nat
 deriving Repr, ToJson, FromJson

def masterGrant (x : MasterSound) : Option Nat :=
 if !x.recordingIndustrySoundMaster ||
     x.otherwiseTaxableTangibleCents + x.artisticCopyrightAndIntangibleServicesCents>x.grossCents
 then none
 else some (if x.customerProducesMaster && x.paidToRecordingStudio
            then x.grossCents-x.otherwiseTaxableTangibleCents else x.grossCents)

theorem studio_elements (x : MasterSound) (v : Nat) :
 masterGrant x=some v ↔
   x.recordingIndustrySoundMaster ∧
   x.otherwiseTaxableTangibleCents+x.artisticCopyrightAndIntangibleServicesCents≤x.grossCents ∧
   x.artisticCopyrightAndIntangibleServicesCents≤v ∧
   v+(if x.customerProducesMaster ∧ x.paidToRecordingStudio then x.otherwiseTaxableTangibleCents else 0)
     =x.grossCents := by
 simp [masterGrant];grind
end TaxLaw.SaleExemptionsLaw
