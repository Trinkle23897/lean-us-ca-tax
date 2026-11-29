import TaxLaw.AcquiringControl
namespace TaxLaw.ReplacementLaw
open Lean
open Rebuilding (Policy Statement Settlement insurance event claim settle)
def coveredPolicy (x : Policy) :=
 Rebuilding.withinScope x && x.mainHomeOwner.all (Rebuilding.ownerScope x)
def claimAmounts (x : Policy) := (insurance x).toOption
def Aggregate (ca : Bool) (p : Policy) (s : Settlement) :=
 s.pooled.homeExcluded+s.pooled.currentlyRecognized+s.pooled.deferred=Rebuilding.grossGain ca p ∧
 s.adjustedBasesInSameOrder.numerators.sum+s.pooled.deferred*s.adjustedBasesInSameOrder.denominator=
    s.acceptedCosts.sum*s.adjustedBasesInSameOrder.denominator
def OnPolicy (x : Policy) (v : Statement) :=
 coveredPolicy x ∧ v=Rebuilding.statements x ∧
 v.unscheduledProceedsWithNoRecognizedGain+v.federal.pooled.grossRealized=v.grossInsurance ∧
 v.grossInsurance=((Rebuilding.insured x).map Rebuilding.Recovery.toClaimant).sum +
    v.paidDirectToCreditor+v.unscheduledProceedsWithNoRecognizedGain ∧
 (x.mainHomeOwner=none → x.federalDisasterAreaAndDamageFromThatEvent) ∧
 Aggregate false x v.federal ∧ Aggregate true x v.california
theorem distribution_after_exclusion (x : Policy) (v : Statement) :
 claimAmounts x=some v ↔ OnPolicy x v := by
 have both:∀ k,Aggregate k x (settle k x):=by
   intro k
   obtain ⟨_,d,f,g⟩:=Rebuilding.conversion_ledger k x
   refine ⟨f,?_⟩
   rw [d];exact g
 have a:claimAmounts x=some v ↔ coveredPolicy x ∧ v=Rebuilding.statements x:=by
   unfold claimAmounts insurance coveredPolicy
   split
   · rename_i h
     simp only [Except.toOption,h,true_and,Option.some.injEq];exact eq_comm
   · rename_i h
     simp only [Except.toOption,h];simp
 rw [a]
 constructor
 · rintro ⟨t,rfl⟩
   refine ⟨t,rfl,Nat.add_comm ..,Rebuilding.creditor_paid x,?_,both false,both true⟩
   intro n
   have i:insurance x=.ok (Rebuilding.statements x):=ite_eq_left t
   exact (Rebuilding.scheduled_only x _ i (.inr (.inr n))).1
 · intro f;exact ⟨f.1,f.2.1⟩

def under121 (p : Policy) (o : Rebuilding.Owner) := Rebuilding.asSale p.destroyed o
/-- The disaster designation and cause are required together.
    Rental as principal residence is permitted for this subsection.
    The second component describes §1033(h)(2), without requiring
    actual use of the replacement when type alone suffices. -/
structure DisasterArea where
 definition165i5Area : Bool
 resultantCompulsoryConversion : Bool
 homeUnder121ExceptOwnershipOrContents : Bool
 tradeOrInvestmentAffected : Bool
 tangibleProductiveType : Bool
 deriving Repr,ToJson,FromJson
def afterEvent (p : DisasterArea) :=
 let e:=p.definition165i5Area && p.resultantCompulsoryConversion
 (e && p.homeUnder121ExceptOwnershipOrContents,e && p.tradeOrInvestmentAffected && p.tangibleProductiveType)
theorem declaration_and_location (p : DisasterArea) (v : Bool × Bool) :
 some (afterEvent p)=some v ↔
 (v.1=true ↔ p.definition165i5Area ∧ p.resultantCompulsoryConversion ∧ p.homeUnder121ExceptOwnershipOrContents) ∧
 (v.2=true ↔ p.definition165i5Area ∧ p.resultantCompulsoryConversion ∧ p.tradeOrInvestmentAffected ∧ p.tangibleProductiveType) := by
 rcases v with ⟨a,b⟩;simp [afterEvent];grind
end TaxLaw.ReplacementLaw
