import TaxLaw.EarthquakeDeduction
namespace TaxLaw.DamageLaw
open Lean
open Calamity
-- R&TC §170(a),(d),(j)-(m). Former ordinances count while
-- in force. The same rule applies to charter/general counties.
def canSeek (x : Damage) :=
 (eligible x,deadline x)
theorem county_authority (x : Damage) (v : Bool × California.Date) :
 some (canSeek x)=some v ↔
 let o:=x.ordinance
 (v.1 ↔ x.taxableLocalPropertyNoClaimantFault ∧ o.currentOrPreservedBy170k ∧ o.inEffectivePeriodOrNotRepealed ∧
    ((o.majorDeclared ∧ x.cause=.majorDeclaredSameCauseIncludingRestrictedAccess) ∨
      (o.misfortune ∧ (x.cause=.misfortuneOrCalamity ∨
       (o.publicLand ∧ x.cause=.publicLandPossessoryEntryRestrictedIncludingDrought))))) ∧
 v.2=untilDate x (if extended x then 24 else 12) := by
 rcases v with ⟨a,b⟩
 cases k:x.cause <;>simp [canSeek,eligible,deadline,k] <;>grind
def Processed (x : Claim) (v : Processing) : Prop :=
 let d:=x.damage
 if ¬eligible d then v=.notEligible else
 match x.application with
 | some a=>if ¬a.assesseeOrLiablePerson ∨ ¬a.writtenConditionValueAndDamageAmount ∨
              (¬a.perjuryDeclaration ∧ ¬a.signedOutsideAndAffidavit) ∨ a.received.stamp<d.day.stamp ∨
              (deadline d).stamp<a.received.stamp then v=.lateOrIncomplete
            else if a.ownerRespondingUnderD1 ∧ ¬ISO.within d.day 12 a.received then v=.review
            else v=.appraise
 | none=>
   let past:=x.assessorFindsPotentialReliefOn.any (ISO.within d.day 12)
   if x.assessorInitiated then
      if past ∧ (x.boardApprovedParticularProperty ∨ d.ordinance.assessorGeneralAuthorityIncludingDate)
      then v=.initiateAndNotifyOwner else v=.review
   else if past then v=.sendLastOwnerForm (ISO.afterMonths d.day 12) (assessorMay x)
   else v=.noApplicationYet
theorem initiate_or_apply (x : Claim) (v : Processing) :
 some (process x)=some v ↔ Processed x v := by
 cases h:x.application <;>simp [Processed,process,officer,assessorMay,regular,h] <;>grind
-- Appraisals are component-specific. Caps and amounts in cents.
def reduced (i : Inventory) := (reduces i,enrolled i-reduces i)
theorem each_component (i : Inventory) (v : Nat × Nat) :
 some (reduced i)=some v ↔
 v.1+v.2=enrolled i ∧
 v.1=(if actual i≥10000 then
   min (reduction i.personal+reduction i.improvements+reduction i.land) (100*actual i) else 0) := by
 have k:= (hard_limits i).1
 rcases v with ⟨a,b⟩;simp [reduced,reduces] at *;grind
-- Called only on established appraisals and proper dates.
theorem complete_response (x : Filing) (v : Response) :
 some (decideRelief x)=some v ↔
 v.applicationDeadline=deadline x.claim.damage ∧ v.extendedWindow=extended x.claim.damage ∧
 Processed x.claim v.status ∧ v.fullCashDeclineDollars=actual x.components ∧
 (v.thresholdMet ↔ v.fullCashDeclineDollars≥10000) ∧
 v.revised=(if eligible x.claim.damage ∧ v.thresholdMet ∧
     (v.status=.appraise ∨ v.status=.initiateAndNotifyOwner) then some (revise x) else none) := by
 rw [←initiate_or_apply]
 have h:=no_silent_relief x
 cases v;simp [decideRelief] at *;grind
end TaxLaw.DamageLaw
