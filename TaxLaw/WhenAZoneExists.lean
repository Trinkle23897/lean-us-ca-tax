import TaxLaw.PartBefore2019
namespace TaxLaw.StockExclusionLaw
open Lean
open California (Date)
inductive Round where
 | community | first | added951 | second | third
 deriving DecidableEq,Repr,FromJson,ToJson
def supplemental (k : Round) := k==.second || k==.third
def timeOf : Round → Date → Bool
 | .community,d | .first,d =>d.year≥1994 && d.year≤1995
 | .added951,d=>d.stamp≥19970805 && civilDay d < civilDay ⟨1997,8,5⟩+180
 | .second,d=>d.stamp>19970805 && d.year<1999
 | .third,d=>d.stamp>20001221 && d.year<2002

/-- Requires a designation by the appropriate Secretary.
    Nominations, geography and quotas alone do not establish it. -/
structure Term where
 round : Round
 designation : Date
 dateEffective : Date
 governmentLimitAsValidlyExtended : Option Date
 revoked : Option Date
 actuallyGranted : Bool
 query : Date
 deriving Repr,FromJson,ToJson
def lastDate (x : Term) :=
 Elections.ending (x.round != .community) x.designation x.governmentLimitAsValidlyExtended x.revoked
def possibleTerm (x : Term) :=
 x.query.valid && x.dateEffective.valid && x.designation.valid &&
 x.governmentLimitAsValidlyExtended.all Date.valid && x.revoked.all Date.valid &&
 x.designation.stamp≤x.dateEffective.stamp && timeOf x.round x.designation &&
 (x.round != .added951 || x.dateEffective.stamp≥20000101)
def term (x : Term) :=
 if possibleTerm x then some (lastDate x,x.actuallyGranted && x.dateEffective.stamp≤x.query.stamp && x.query.stamp≤lastDate x) else none
theorem through_earliest (x : Term) (v : Nat × Bool) :
 term x=some v ↔ possibleTerm x ∧ v.1=lastDate x ∧
 (v.2=true ↔ x.actuallyGranted ∧ x.dateEffective.stamp≤x.query.stamp ∧ x.query.stamp≤v.1) ∧
 (∀ d,x.revoked=some d ∨ x.governmentLimitAsValidlyExtended=some d → v.1≤d.stamp) := by
 have h:∀ d,x.revoked=some d ∨ x.governmentLimitAsValidlyExtended=some d → lastDate x≤d.stamp:=by
   rintro d (g|g) <;>simp [lastDate,Elections.ending,g] <;>omega
 rcases v with ⟨a,b⟩
 by_cases w:a=lastDate x
 · subst a
   cases b <;>simp [term,and_assoc] <;>grind
 · simp [term,w,Ne.symm w]
def canRevoke (q : Bool × Bool × Bool) := q.1|| !q.2.1 || !q.2.2
theorem may_revoke (q : Bool × Bool × Bool) (v : Bool) :
 some (canRevoke q)=some v ↔ (v=false ↔ ¬q.1 ∧ q.2.1 ∧ q.2.2) := by
 cases v <;>simp [canRevoke] <;>grind
def zoneExpires (y m d : Nat) : Term :=
 ⟨.third,⟨2001,12,17⟩,⟨2002,1,1⟩,none,none,true,⟨y,m,d⟩⟩

structure Sponsors where
 round : Round
 inReservation : Bool
 reservationBodyInterior : Bool
 developmentCorpStateChartered : Bool
 allStates : Bool
 localOrRecognizedCombination : Bool
 powersAndSatisfactoryWrittenAssurancesFromAll : Bool
 determinedAccurate : Bool
 governmentsCertifyNoOverlap : Bool
 previouslyDesignatedEnterpriseCommunity : Bool
 planContainsRequiredDevelopmentParticipationResourcesFundingBenchmarks : Bool
 aidForLocationChange : Bool
 newBranchAffiliateOrSubsidiary : Bool
 employmentLossElsewhere : Bool
 reasonToBelieveClosing : Bool
 demonstratesEligibilityAndIncludesOtherRequiredInformation : Bool
 deriving Repr,ToJson,FromJson
def sponsors (x : Sponsors) :=
 (!x.inReservation || supplemental x.round) &&
 ((x.allStates && x.localOrRecognizedCombination) || x.developmentCorpStateChartered ||
     (x.inReservation && x.reservationBodyInterior && supplemental x.round))
def noWrongMove (q : Sponsors) :=
 !q.aidForLocationChange || (q.newBranchAffiliateOrSubsidiary && !q.employmentLossElsewhere && !q.reasonToBelieveClosing)
def nomination (x : Sponsors) :=
 (sponsors x,sponsors x && x.powersAndSatisfactoryWrittenAssurancesFromAll && x.determinedAccurate &&
 (x.governmentsCertifyNoOverlap || (supplemental x.round && x.previouslyDesignatedEnterpriseCommunity)) &&
 x.planContainsRequiredDevelopmentParticipationResourcesFundingBenchmarks &&
 x.demonstratesEligibilityAndIncludesOtherRequiredInformation && noWrongMove x)
theorem who_can_nominate (x : Sponsors) (v : Bool × Bool) :
 some (nomination x)=some v ↔
 (v.1=true ↔ (x.inReservation → supplemental x.round) ∧
   (x.allStates ∧ x.localOrRecognizedCombination ∨ x.developmentCorpStateChartered ∨
       (x.inReservation ∧ x.reservationBodyInterior))) ∧
 (v.2=true ↔ v.1 ∧ x.powersAndSatisfactoryWrittenAssurancesFromAll ∧ x.determinedAccurate ∧
   (x.governmentsCertifyNoOverlap ∨ supplemental x.round ∧ x.previouslyDesignatedEnterpriseCommunity) ∧
   x.planContainsRequiredDevelopmentParticipationResourcesFundingBenchmarks ∧
   x.demonstratesEligibilityAndIncludesOtherRequiredInformation ∧
   (x.aidForLocationChange → x.newBranchAffiliateOrSubsidiary ∧ ¬x.employmentLossElsewhere ∧ ¬x.reasonToBelieveClosing)) := by
 have k:sponsors x=true ↔ (x.inReservation → supplemental x.round) ∧
   (x.allStates ∧ x.localOrRecognizedCombination ∨ x.developmentCorpStateChartered ∨
       (x.inReservation ∧ x.reservationBodyInterior)):=by simp [sponsors];grind
 have e:noWrongMove x=true ↔ (x.aidForLocationChange →
       x.newBranchAffiliateOrSubsidiary ∧ ¬x.employmentLossElsewhere ∧ ¬x.reasonToBelieveClosing):=by
   simp [noWrongMove];grind
 rw [←k,←e]
 rcases v with ⟨a,b⟩
 cases a <;>cases b <;> simp [nomination] <;>grind
def tribal (r : Round) : Sponsors :=
 ⟨r,true,true,false,false,false,true,true,true,false,true,true,true,false,false,true⟩
end TaxLaw.StockExclusionLaw
