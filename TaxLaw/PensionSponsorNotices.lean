import TaxLaw.InsolventMultiemployer
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
/-- §418E(d)-(e). In the ordinary calendar plan year, the PBGC
    may separately change the two deadlines. Recipients include
    the Secretary, PBGC, plan participants and beneficiaries and
    the statutory parties for the corresponding notice. -/
structure Forecast where
 critical432 : Bool
 nextYearInsufficientByExperience : Bool
 mayBecomeInsolventD1or2 : Bool
 insolvencyYear : Bool
 expectsPossiblyNoMoreThanBasic : Bool
 pbgcDeterminationOverride : Option Date
 pbgcNoticeOverride : Option Date
 deriving Repr, ToJson, FromJson

structure SponsorDuty where
 makeAvailable : Bool
 notifyAndExplainBasicContinues : Bool
 warnPBGCAboutBasicLevel : Bool
 writtenLevelsBy : Option Date
 resourceNoticeBy : Option Date
 deriving Repr, DecidableEq, ToJson

def prescribedNotice (q : Forecast) : Option SponsorDuty :=
  if q.pbgcDeterminationOverride.all Date.valid && q.pbgcNoticeOverride.all Date.valid then
    let timed := q.critical432 && q.insolvencyYear
    some ⟨q.critical432 && q.nextYearInsufficientByExperience,
         q.critical432 && (q.mayBecomeInsolventD1or2 || q.nextYearInsufficientByExperience),
         q.expectsPossiblyNoMoreThanBasic,
         if timed then some (q.pbgcDeterminationOverride.getD ⟨2024,10,1⟩) else none,
         if timed then some (q.pbgcNoticeOverride.getD ⟨2024,11,1⟩) else none⟩
  else none

def InsolvencyNotice (q : Forecast) (v : SponsorDuty) :=
  q.pbgcDeterminationOverride.all Date.valid ∧ q.pbgcNoticeOverride.all Date.valid ∧
  (v.makeAvailable ↔ q.critical432 ∧ q.nextYearInsufficientByExperience) ∧
  (v.notifyAndExplainBasicContinues ↔ v.makeAvailable ∨ (q.critical432 ∧ q.mayBecomeInsolventD1or2)) ∧
   v.warnPBGCAboutBasicLevel=q.expectsPossiblyNoMoreThanBasic ∧
  if q.insolvencyYear ∧ q.critical432 then
   v.writtenLevelsBy=some (q.pbgcDeterminationOverride.getD ⟨2024,10,1⟩) ∧
   v.resourceNoticeBy=some (q.pbgcNoticeOverride.getD ⟨2024,11,1⟩)
  else v.writtenLevelsBy=none ∧ v.resourceNoticeBy=none

theorem three_and_two_months (q : Forecast) (v : SponsorDuty) :
    prescribedNotice q=some v ↔ InsolvencyNotice q v := by
  cases v; simp [prescribedNotice,InsolvencyNotice];grind

/-- End-of-year §418E(c)(4)-(6). Use uniform units. If all
    basic benefits were payable within the resource level, first
    catch up payments toward that level. Additional resources
    certified in writing cannot raise total above plan benefits. -/
structure CatchBenefit where
 yearInsolventAndSubsectionCOperative : Bool
 totalPlan : Nat
 availableForBenefits : Nat
 neededForResourceLevel : Nat
 alreadyPaid : Nat
 writtenExcessResourcesDetermination : Bool
 deriving Repr, ToJson, FromJson

def toBeneficiaries (p : CatchBenefit) : Option (Nat × Nat) :=
  let allowed := min p.availableForBenefits p.totalPlan
  if !p.yearInsolventAndSubsectionCOperative || p.alreadyPaid > min p.neededForResourceLevel allowed then none
  else some (min allowed p.neededForResourceLevel-p.alreadyPaid,
             if p.writtenExcessResourcesDetermination then allowed-p.neededForResourceLevel else 0)

theorem arrears_before_excess (q : CatchBenefit) (v : Nat × Nat) :
    toBeneficiaries q=some v ↔ q.yearInsolventAndSubsectionCOperative ∧
     q.alreadyPaid+v.1 = min (min q.availableForBenefits q.totalPlan) q.neededForResourceLevel ∧
     (q.writtenExcessResourcesDetermination → q.alreadyPaid+v.1+v.2=min q.availableForBenefits q.totalPlan) ∧
     (¬q.writtenExcessResourcesDetermination → v.2=0) := by
  cases v; simp [toBeneficiaries];grind
end TaxLaw.RetirementLaw
