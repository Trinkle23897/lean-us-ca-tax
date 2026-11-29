import TaxLaw.RebuildingTheRoll
namespace TaxLaw.DamageLaw
open Lean
open Calamity
deriving instance ToJson, FromJson for BaseYear.CPI
deriving instance Repr,FromJson,ToJson for BaseYear.Annual,Adjustment,Appeal,Repair,Restored
deriving instance Repr,ToJson for Addition
deriving instance Repr,ToJson,DecidableEq for Calamity.Procedure
def readFiling (x : Filing) := (calculate x).toOption
theorem validated_roll (x : Filing) (v : Response) :
 readFiling x=some v ↔ (calculate x).isOk ∧ v=decideRelief x := by
 simp only [readFiling,calculate,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure]
 split
 · change none=some v ↔ false=true ∧ v=decideRelief x
   simp
 · change some (decideRelief x)=some v ↔ true=true ∧ v=decideRelief x
   simp [eq_comm]
def payable (s : Adjustment) :=
 if s.spanMonths>0 && s.spanMonths≤12 && s.monthsBeforeDamage<s.spanMonths then some (adjustedBill s) else none
theorem fiscal_months (s : Adjustment) (v : Nat × Nat × Nat) :
 payable s=some v ↔ s.monthsBeforeDamage<s.spanMonths ∧ s.spanMonths≤12 ∧
 v.1=prorate s.preEventTaxForSpan s.damagedTaxForSpan s.spanMonths s.monthsBeforeDamage ∧
 v.1+v.2.1=s.alreadyPaid+v.2.2 ∧ (v.2.1=0 ∨ v.2.2=0) := by
 rcases v with ⟨a,b,c⟩;simp [payable,adjustedBill];grind
def followingFY (x : California.Date × Nat × Nat × Option Nat) :=
 if !x.1.valid || x.2.2.2.any (·>12) then none else some (nextFY x.1 x.2.1 x.2.2.1 x.2.2.2)
theorem roll_over (x : California.Date × Nat × Nat × Option Nat) (v : Option Nat) :
 followingFY x=some v ↔ x.1.valid ∧ x.2.2.2.all (·≤12) ∧
 (if x.1.month≥7 ∨ x.1.month*100+x.1.day≤101 then v=none
 else v=some ((x.2.2.2.map (prorate x.2.1 x.2.2.1 12)).getD x.2.1)) := by
 cases g:x.2.2.2 <;>simp [followingFY,nextFY,useNextFY,g] <;>grind
theorem notice_and_hearing (x : Appeal) (v : Calamity.Procedure) :
 some (procedure x)=some v ↔
 v.assessorWrittenNoticeAndAppealThrough=ISO.afterMonths x.mailed 6 ∧
 v.appealsBoardInsteadOfSupervisors=x.appealsBoardEstablished1620 ∧
 (v.hearAsOutOfPeriod ↔ ∃ d,x.requested=some d ∧ ISO.within x.mailed 6 d) ∧
 (v.damagedDecisionFinal ↔ v.hearAsOutOfPeriod ∧ x.decided) ∧ ¬v.presumesSubsequentValue ∧
 v.clerkRatherThanAssessorForwardsToAuditorToEnroll=v.damagedDecisionFinal ∧
 v.judicialReviewOnly=x.reductionEntered ∧ v.mayUseSupplementalProcedure=x.supplementalProcedureConsistent ∧
 v.excessRefundUnder5096OrBoardOrderWithoutClaim := by
 cases v;cases h:x.requested <;>simp [procedure,h] <;>grind
def repaired (x : Repair) :=
 if x.completionPPM>1000000 || x.damagedAssessment>x.previousFactored then none else partialValue x
theorem on_lien (x : Repair) (v : Nat) :
 repaired x=some v ↔ x.completionPPM≤1000000 ∧ x.damagedAssessment≤x.previousFactored ∧
 ∃ n,BaseYear.compound x.damagedAssessment x.annualIndices=some n ∧
 v=n+California.ppm (x.previousFactored-x.damagedAssessment) x.completionPPM := by
 cases h:BaseYear.compound x.damagedAssessment x.annualIndices <;>simp [repaired,partialValue,h] <;>grind
theorem after_work (x : Restored) (v : Addition) :
 some (complete x)=some v ↔ v.enrollRevisedAtNextLien ∧
 v.newTaxable=min x.factoredAsAdjusted70c x.fullCash ∧ v.currentDelta+x.currentRoll=v.newTaxable ∧
 (if x.completion.month<6 then v.preparedDelta=some ((v.newTaxable:Int)-x.rollBeingPrepared)
  else v.preparedDelta=none) := by
 cases v;simp [complete];grind
def finished (month : Nat) : Restored := ⟨⟨2025,month,1⟩,670000,500000,180000,186000⟩
end TaxLaw.DamageLaw
