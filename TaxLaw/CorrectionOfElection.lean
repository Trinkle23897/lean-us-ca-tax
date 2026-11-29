import TaxLaw.TerminationTaxYear
namespace TaxLaw.SubSLaw
open Lean
-- The stated Secretary determination and the specified relief
-- period must be verified. Neither permission nor the duration
-- of discretionary relief is inferred from reasonable cause alone.
inductive ErrorKind where
 | lateOrMissing | invalidOwnerOrConsent | endedForFailureOrIncome
 | invalidOrTerminatedSubsidiary | deliberateRevocation
 deriving Repr,DecidableEq,ToJson,FromJson
structure Cure where
 kind : ErrorKind
 yearStart : Nat
 electionYearStart : Nat
 reasonableCauseDetermined : Bool
 untimelyElectionAccepted : Bool
 solelyUntimely2553 : Bool
 completeProcedure199748 : Bool
 noticeAcceptedByIRS : Bool
 ftbRequestsCopy : Bool
 inadvertenceDetermined : Bool
 promptlyQualifiedOrGotConsent : Bool
 companyAndEveryOwnerAgreedAdjustments : Bool
 withinSpecifiedPeriod : Bool
 deriving Repr,ToJson,FromJson
def specialLate (ca : Bool) (x : Cure) :=
 ca && x.yearStart≥20030101 && x.electionYearStart≥20030101 &&
 x.solelyUntimely2553 && x.completeProcedure199748 && x.noticeAcceptedByIRS
def after97 (ca : Bool) (x : Cure) :=
 !ca || (x.yearStart≥19970101 && x.electionYearStart≥19970101)
def cure (ca : Bool) (x : Cure) : Bool × Bool × Bool :=
 let s:=x.kind==.lateOrMissing && specialLate ca x
 let late:=x.kind==.lateOrMissing && x.reasonableCauseDetermined && x.untimelyElectionAccepted
 let restored:=x.kind != .deliberateRevocation && x.kind != .lateOrMissing &&
    x.inadvertenceDetermined && x.promptlyQualifiedOrGotConsent &&
    x.companyAndEveryOwnerAgreedAdjustments && x.withinSpecifiedPeriod
 (s || (after97 ca x && late),after97 ca x && restored,s && x.ftbRequestsCopy)
theorem two_cures (ca : Bool) (x : Cure) (v : Bool × Bool × Bool) :
 some (cure ca x)=some v ↔
 (v.1=true ↔ x.kind=.lateOrMissing ∧
    (specialLate ca x ∨ (after97 ca x ∧ x.reasonableCauseDetermined ∧ x.untimelyElectionAccepted))) ∧
 (v.2.1=true ↔ (x.kind=.invalidOwnerOrConsent ∨ x.kind=.endedForFailureOrIncome ∨
     x.kind=.invalidOrTerminatedSubsidiary) ∧ after97 ca x ∧ x.inadvertenceDetermined ∧
     x.promptlyQualifiedOrGotConsent ∧ x.companyAndEveryOwnerAgreedAdjustments ∧ x.withinSpecifiedPeriod) ∧
 (v.2.2=true ↔ x.kind=.lateOrMissing ∧ specialLate ca x ∧ x.ftbRequestsCopy) := by
 rcases v with ⟨a,b,c⟩
 cases h:x.kind <;>simp [cure,h] <;>grind
def reliefFor (k : ErrorKind) : Cure :=
 ⟨k,20250101,20090101,false,false,true,true,true,true,true,true,true,true⟩
structure Group where
 validFederalElection : Bool
 lostSmallStatusOn : Option Nat
 inadvertenceCureHere : Bool
 asOf : Nat
 groupUnder25105 : Bool
 distortionOrEvasionDetermined : Bool
 comparableUncontrolledPriceImpracticalDetermined : Bool
 validRevocationFederalDue : Option Nat
 deriving Repr,FromJson,ToJson
def effectiveNow (x : Group) :=
 x.validFederalElection && (x.inadvertenceCureHere || !x.lostSmallStatusOn.any (· ≤x.asOf))
def ftb (x : Group) :=
 (effectiveNow x,effectiveNow x && x.groupUnder25105 &&
     x.distortionOrEvasionDetermined && x.comparableUncontrolledPriceImpracticalDetermined,
   x.validRevocationFederalDue)
theorem termination_day (x : Group) (v : Bool) :
 some (effectiveNow x)=some v ↔
 (v=true ↔ x.validFederalElection ∧
    (x.inadvertenceCureHere ∨ ∀ d,x.lostSmallStatusOn=some d → x.asOf<d)) := by
 cases v <;>cases d:x.lostSmallStatusOn <;>simp [effectiveNow,d] <;>grind
theorem group_adjustment (x : Group) (v : Bool × Bool × Option Nat) :
 some (ftb x)=some v ↔ v.1=effectiveNow x ∧
 (v.2.1=true ↔ v.1 ∧ x.groupUnder25105 ∧ x.distortionOrEvasionDetermined ∧
  x.comparableUncontrolledPriceImpracticalDetermined) ∧ v.2.2=x.validRevocationFederalDue := by
 rcases v with ⟨a,b,c⟩
 simp [ftb];grind
def determination (day : Nat) : Group :=
 ⟨true,some 20250821,false,day,true,true,true,none⟩
end TaxLaw.SubSLaw
