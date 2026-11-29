import TaxLaw.ReceiptsOfNonresidents
namespace TaxLaw.MembersLaw
open Lean
open Team
deriving instance Repr,ToJson,FromJson for Team.Mixed
deriving instance Repr,ToJson,DecidableEq for Team.Method

def clubRule (x : Mixed) :=
  if x.nonresidentComputation17041i1 && x.sourcesWithinAndWithout then some (select x) else none
theorem method_when_mixed (x : Mixed) (v : Method) :
    clubRule x = some v ↔ x.nonresidentComputation17041i1 ∧ x.sourcesWithinAndWithout ∧
    ((¬appliesProfessional x ∧ v=.ftbAllocationAndApportionment) ∨
      ∃ c, x.professionalOperations=some c ∧ professional c.operator ∧ v=.athletic (team c)) := by
  unfold clubRule select operations appliesProfessional
  cases x.professionalOperations <;> simp <;> grind

def league (x : Team.Case) := if professional x.operator then some (team x) else none
theorem territory (x : Team.Case) (v : Allocation) :
    league x = some v ↔
      5 ≤ x.operator.concurrentCompensatedParticipantsPublicContests ∧
      5 ≤ x.operator.teamEntitiesInLeague ∧ x.operator.caAndInterstateOrInternationalLeague ∧
      40000 ≤ x.operator.aggregatePaidAttendance ∧ 100000 ≤ x.operator.annualGrossIncomeDollars ∧
      (x.operator.leagueTerritorialRightsInCalifornia →
        v = ⟨.allThreeHere,some (x.activityIncome-relief x),true,x.entityPaidMinimumTax && !x.corporateOwnerOtherwiseDoesBusinessHere⟩) ∧
      (¬x.operator.leagueTerritorialRightsInCalifornia → ¬x.sameLeagueReciprocity.any covered →
        v = ⟨.allThreeElsewhere,some 0,true,x.entityPaidMinimumTax && !x.corporateOwnerOtherwiseDoesBusinessHere⟩) ∧
      (¬x.operator.leagueTerritorialRightsInCalifornia → x.sameLeagueReciprocity.any covered →
        v = ⟨.otherJurisdictionMethod,x.imposedMethodResult,false,false⟩) := by
  unfold league professional team Team.reciprocal ordinary alternative
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  grind
def licensedClub (n : Nat) : Team.Case :=
  ⟨⟨5,5,true,n,100000,true⟩,74000,[⟨true,true,14000⟩],none,none,true,false⟩
end TaxLaw.MembersLaw
