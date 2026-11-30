import TaxLaw.AbatingAnInactiveEntity
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open CompanyLife (Subsidiary SubsidiaryClaim Railroad coveredRail railGroup affiliated consolidated several)
deriving instance Repr,ToJson,FromJson for Subsidiary, SubsidiaryClaim, Railroad

/-- Nonvoting stock limited and preferred as to dividends is
    excluded only in the stock tests. Rents count for carriers
    leasing properties used as such by other railroad carriers. -/
def railCompanies (xs : List Subsidiary) :=
   (∀ c∈xs,0<c.eligibleStock ∧ c.parentOwnedDirectly≤c.groupOwnedDirectly ∧
      c.groupOwnedDirectly≤c.eligibleStock ∧ 4*c.eligibleStock≤5*c.groupOwnedDirectly ∧
      (c.railOrRentsForRail ∨ c.holdsRailNoOtherTrade)) ∧
   ∃ c∈xs,4*c.eligibleStock≤5*c.parentOwnedDirectly

theorem two_direct_tests (xs : List Subsidiary) :
   railGroup xs ↔ railCompanies xs := by
    simp [railGroup,coveredRail,railCompanies,and_assoc];grind

def atBothDates (x : Railroad) :=
   x.connectedChainsWithSameParent ∧ x.periodsOfIncome≠[] ∧
   (∀ k∈x.periodsOfIncome,railCompanies k) ∧ railCompanies x.day16OfMonthAfterClose

structure RailElection where
  facts : Railroad
  commenceThisYear : Option Date
  necessaryRules : Bool
  deriving Repr,ToJson,FromJson

structure RailReceipt where
   affiliatedCanElect : Bool
   priorRulesConsentedAllMembers : Bool
   groupNet : Option Int
   prescribeRulesDuringAndAfter : Bool
   chapter17Available : Bool
   commencementTax23151_1ab : Bool
   deriving Repr,DecidableEq,ToJson

def stateRail (p : RailElection) : Option RailReceipt :=
   if !p.commenceThisYear.all Date.valid then none else
   let can := affiliated p.facts
   let file := can && p.facts.filesAsGroup
   some ⟨can,file,if file then some (consolidated p.facts) else none,
     file && p.necessaryRules,true,file && p.commenceThisYear.any (fun d => d.stamp>19370827)⟩

def railBase (x : Railroad) :=
    x.subsidiaryIncomeWhileAffiliated.sum + x.parentFromAffiliatedCarriers +
       if x.parentIsCarrier then x.otherParentIncome else 0

theorem consolidated_rail_income (x : RailElection) (v : RailReceipt) :
   stateRail x=some v ↔ x.commenceThisYear.all Date.valid ∧
    (v.affiliatedCanElect ↔ atBothDates x.facts) ∧
    (v.priorRulesConsentedAllMembers ↔ v.affiliatedCanElect ∧ x.facts.filesAsGroup) ∧
    v.groupNet=(if v.priorRulesConsentedAllMembers then some (railBase x.facts) else none) ∧
    (v.prescribeRulesDuringAndAfter ↔ v.priorRulesConsentedAllMembers ∧ x.necessaryRules) ∧
    v.chapter17Available ∧
    (v.commencementTax23151_1ab ↔ v.priorRulesConsentedAllMembers ∧
      ∃ d,x.commenceThisYear=some d ∧ d.stamp>19370827) := by
   have link : affiliated x.facts ↔ atBothDates x.facts := by
     simp [affiliated,atBothDates,and_assoc,two_direct_tests]
   have total : consolidated x.facts=railBase x.facts := by unfold consolidated railBase; omega
   rcases v with ⟨a,b,i,c,d,e⟩
   simp [stateRail,total,←link]
   rw [Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c),Bool.eq_iff_iff (b:=e)]
   cases x.commenceThisYear <;> simp <;> grind

structure RailMember where
   consolidatedAnyPartOfPeriod : Bool
   claim : SubsidiaryClaim
   deriving Repr,ToJson,FromJson

/-- 'disposed' requires that this former subsidiary's membership
    ended by bona fide sale of stock at fair value. -/
def railDemand (x : RailMember) : Option (Option (Nat × Nat × Bool)) :=
   if x.claim.allocableDeficiency>x.claim.wholeDeficiency then none else
   some (if x.consolidatedAnyPartOfPeriod then some (several x.claim) else none)

theorem wait_to_collect_from_sold_sub (x : RailMember) (v : Option (Nat × Nat × Bool)) :
    railDemand x=some v ↔ x.claim.allocableDeficiency≤x.claim.wholeDeficiency ∧
     ((¬x.consolidatedAnyPartOfPeriod ∧ v=none) ∨
      (x.consolidatedAnyPartOfPeriod ∧ ∃ b,v=some (x.claim.wholeTax,
       if x.claim.saleBeforeAssessment ∧ x.claim.disposedForFairValue then x.claim.allocableDeficiency
         else x.claim.wholeDeficiency,b) ∧ (b ↔ x.claim.disposedForFairValue → x.claim.ftbFoundGroupUncollectible))) := by
    cases a : x.consolidatedAnyPartOfPeriod <;> cases d : x.claim.disposedForFairValue <;>
       simp [railDemand,several,a,d] <;> grind

def railSample (vote : Nat) (carrier : Bool) : RailElection :=
   let x : Subsidiary := ⟨100,80,80,true,false⟩
   ⟨⟨true,[[x]],[{x with parentOwnedDirectly:=vote}],true,carrier,12000,45000,[53000]⟩,
      some ⟨2025,1,8⟩,true⟩
end TaxLaw.CompanyGroupLaw
