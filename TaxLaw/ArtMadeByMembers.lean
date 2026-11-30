import TaxLaw.ReliefForNonprofitSales
import TaxLaw.ExemptMemberCategories
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
/-! §6361.1(b)(1) imports the federal category. Factual determinations
of current status outside the category test are separate. -/
structure Organization where
 federal : TaxExempt.Entity
 otherStatusConditionsMet : Bool
 discriminatesRaceSexNationalityOrReligion : Bool
 primaryServiceForDevelopmentallyDisabledOrChildrenWithSevereEmotionalDisturbance : Bool
 deriving Repr, ToJson, FromJson

def cThree (g : Organization) :=
 TaxExempt.code g.federal == 3 && TaxExempt.satisfies false g.federal && g.otherStatusConditionsMet

theorem federal_dependency (g : Organization) : cThree g ↔
 TaxExempt.code g.federal=3 ∧ EntityIncomeLaw.categoryFact false g.federal ∧ g.otherStatusConditionsMet := by
 simp [cThree,EntityIncomeLaw.by_category,and_assoc]

structure Artwork where
 seller : Organization
 artisticOrHandcrafted : Bool
 madeOrCreatedOrDesignedByMemberOrClient : Bool
 makerDevelopmentallyDisabled : Bool
 makerChildWithSevereEmotionalDisturbance : Bool
 occasionalSale : Bool
 profitExclusivelyForPurpose : Bool
 itemPrice : Nat
 deriving Repr, ToJson, FromJson

def artGroup (x : Organization) := cThree x &&
 x.primaryServiceForDevelopmentallyDisabledOrChildrenWithSevereEmotionalDisturbance &&
 !x.discriminatesRaceSexNationalityOrReligion

def artWorkEligible (x : Artwork) :=
 x.artisticOrHandcrafted && x.madeOrCreatedOrDesignedByMemberOrClient &&
 (x.makerDevelopmentallyDisabled || x.makerChildWithSevereEmotionalDisturbance)

def maker (x : Artwork) := Seller.art (artGroup x.seller) (artWorkEligible x)
 x.occasionalSale x.profitExclusivelyForPurpose x.itemPrice

def artResult (x : Artwork) := (charity (maker x)).effect

theorem joint_federal_status (x : Artwork) (v : Effect) :
 some (artResult x)=some v ↔
 v=(if artGroup x.seller ∧ artWorkEligible x ∧ x.occasionalSale ∧
        x.profitExclusivelyForPurpose ∧ x.itemPrice≤2000 then .consumer else .noGrant) := by
 simp [artResult,maker,charity,on,and_assoc] <;> grind

theorem art_depends_on_c3 (x : Artwork) (h : artResult x = .consumer) :
 EntityIncomeLaw.categoryFact false x.seller.federal ∧ TaxExempt.code x.seller.federal=3 ∧
 x.itemPrice ≤ 2000 := by
 have := (joint_federal_status x .consumer).mp (by rw [h])
 simp [artGroup,federal_dependency] at this
 grind

def artsCenter (campaign : Bool) : Artwork :=
 ⟨⟨.charity true true campaign false false true,true,false,true⟩,true,true,true,false,true,true,2000⟩

theorem artist_campaign_boundary :
 artResult (artsCenter false)=.consumer ∧ artResult (artsCenter true)=.noGrant := by decide +kernel
end TaxLaw.SaleExemptionsLaw
