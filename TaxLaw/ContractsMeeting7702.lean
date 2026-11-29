import TaxLaw.RiderBeforeAndAfter844
namespace TaxLaw.DefinitionLaw
open Lean
open Conform (Policy Snapshot TestedPolicy)
inductive Form where
 | localLife | localEndowment
 | employeeDeathPlan (churchIncludingAssociation itsEmployeesAndBeneficiaries
       directOrAuthorized414eOrganization : Bool)
 | other
 deriving Repr,DecidableEq,ToJson,FromJson
def localGate : Form → Bool
 | .localLife | .localEndowment => true
 | .employeeDeathPlan a b c => a && b && c
 | .other => false
structure Lifetime where
  contract : Form
  issued : California.Date
  surrenderLimitedByTerms : Bool
  historyToRelevantDate : List Snapshot
  deathChangesAndEachTwelveMonthsCheckedIfVariable : Bool
  cashValueBenefitsPremiumsIncludingResetsAndHistoryComplete : Bool
  reasonableError : Bool
  remedySteps : Bool
  waiverActuallyGranted : Bool
  fromPreviousMEC : Bool
  deriving Repr,ToJson,FromJson
def convert (p : Lifetime) : Policy :=
 ⟨localGate p.contract,p.issued.stamp,p.surrenderLimitedByTerms,p.historyToRelevantDate,
  p.reasonableError && p.remedySteps && p.waiverActuallyGranted,p.fromPreviousMEC,
  p.cashValueBenefitsPremiumsIncludingResetsAndHistoryComplete && p.deathChangesAndEachTwelveMonthsCheckedIfVariable⟩
def fits7702 (x : Lifetime) :=
 x.issued.valid && 1985≤x.issued.year && x.historyToRelevantDate.all (fun s => s.age>0) && Conform.viable (convert x)
def lifeAt (x : Lifetime) : Option TestedPolicy :=
 if fits7702 x then some (Conform.policyResults (convert x)) else none
def PremiumAndCorridor (s : Snapshot) :=
   (s.adjustedPremiumsPaid≤s.guidelineSingle ∨ s.adjustedPremiumsPaid≤s.sumGuidelineLevel) ∧
    Conform.corridor s.age * s.cashSurrender ≤ 100*s.deathBenefit
def MustCount (x : Lifetime) (t : TestedPolicy) :=
  fits7702 x ∧
  t.corridorPercent=x.historyToRelevantDate.map (fun b => Conform.corridor b.age) ∧
  (t.cashValueRoute=true ↔ x.surrenderLimitedByTerms ∧
    ∀ s∈x.historyToRelevantDate, s.cashSurrender≤s.netSinglePremium) ∧
  (t.premiumAndCorridor=true ↔ ∀ s∈x.historyToRelevantDate,PremiumAndCorridor s) ∧
  (t.qualifies=true ↔ (x.contract=.localLife ∨ x.contract=.localEndowment ∨
     x.contract=.employeeDeathPlan true true true) ∧
      (t.cashValueRoute ∨ t.premiumAndCorridor ∨ x.reasonableError ∧ x.remedySteps ∧ x.waiverActuallyGranted)) ∧
  (t.sevenPayExceeded=true ↔ ∃ s∈x.historyToRelevantDate,
     s.contractYear≥1 ∧ s.contractYear≤7 ∧ s.mecPaid>s.sevenNetLevelDue) ∧
  (t.modifiedEndowment=true ↔ t.qualifies ∧ (x.fromPreviousMEC ∨ x.issued.stamp≥19880621 ∧ t.sevenPayExceeded))
theorem required_times (x : Lifetime) (v : TestedPolicy) :
 lifeAt x=some v ↔ MustCount x v := by
 have ok : localGate x.contract=true ↔ x.contract=.localLife ∨ x.contract=.localEndowment ∨
     x.contract=.employeeDeathPlan true true true := by cases x.contract <;>simp [localGate,and_assoc]
 have prem (s : Snapshot) : Conform.gpt s=true ↔ PremiumAndCorridor s := by
    simp [Conform.gpt,PremiumAndCorridor,Nat.mul_comm];grind
 have a : Conform.valueRoute (convert x)=true ↔ x.surrenderLimitedByTerms ∧
      ∀ s∈x.historyToRelevantDate, s.cashSurrender≤s.netSinglePremium := by
        simp [Conform.valueRoute,convert,Conform.cvat]
 have b : Conform.premiumRoute (convert x)=true ↔ ∀ s∈x.historyToRelevantDate, PremiumAndCorridor s := by
        simp [Conform.premiumRoute,convert,prem]
 have c : (convert x).snapshots.any Conform.overSevenPay=true ↔ ∃ s∈x.historyToRelevantDate,
     s.contractYear≥1 ∧ s.contractYear≤7 ∧ s.mecPaid>s.sevenNetLevelDue := by
        simp [Conform.overSevenPay,convert,and_assoc]
 unfold MustCount
 rw [←ok,←a,←b,←c]
 let d:=convert x
 have e : Conform.life d=true ↔ localGate x.contract ∧
        (Conform.valueRoute d ∨ Conform.premiumRoute d ∨ x.reasonableError ∧ x.remedySteps ∧ x.waiverActuallyGranted) := by
         simp [Conform.life,d,convert,and_assoc,or_assoc]
 have f : Conform.mec d=true ↔ Conform.life d ∧
        (x.fromPreviousMEC ∨ x.issued.stamp≥19880621 ∧ d.snapshots.any Conform.overSevenPay) := by
         simp [Conform.mec,d,convert]
 unfold lifeAt
 split
 next h =>
  rw [Option.some.injEq]
  constructor
  · intro eq;subst v;exact ⟨h,rfl,Iff.rfl,Iff.rfl,e,Iff.rfl,f⟩
  · rintro ⟨_,co,vr,pr,l,s,m⟩
    have u := Bool.eq_iff_iff.mpr vr
    have z := Bool.eq_iff_iff.mpr pr
    have k := Bool.eq_iff_iff.mpr s
    rw [u,z] at l
    have b := Bool.eq_iff_iff.mpr (l.trans e.symm)
    rw [b,k] at m
    have j := Bool.eq_iff_iff.mpr (m.trans f.symm)
    cases v
    simp only [Conform.policyResults]
    simp_all [d,convert]
 next h => simp [h]
def testedLife (paid : Nat) : Lifetime :=
 ⟨.localLife,⟨2020,1,1⟩,false,(Conform.examplePolicy 215000 paid).snapshots,true,true,false,false,false,false⟩
end TaxLaw.DefinitionLaw
