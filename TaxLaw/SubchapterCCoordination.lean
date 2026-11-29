import TaxLaw.CashAfterTheTransition
namespace TaxLaw.SubSLaw
open Lean
structure CrossRules where
 otherProvisionOrInconsistency : Bool
 yearBegin : Nat
 transactionOn : Nat
 valid338ElectionUS : Bool
 transactionOfCChapter : Bool
 dividend1368c2 : Bool
 credit49bOr50aFromNonSYear : Nat
 lifoRecaptureIncrease : Bool
 deriving Repr,ToJson,FromJson
def linked338 (ca : Bool) (x : CrossRules) :=
 ca && 19970101≤x.yearBegin && 19980101≤x.transactionOn
def applies1371d (ca : Bool) (x : CrossRules) := !ca || x.yearBegin<19970101
structure AsC where
 cRulesGenerally : Bool
 mustUseSame338Election : Option Bool
 electionMereChangeFor50 : Bool
 remainsLiableUnder1371d : Nat
 epAdjustmentUnderException : Bool
 deriving Repr,DecidableEq,ToJson
def cTreatment (ca : Bool) (x : CrossRules) : AsC :=
 let i:=if applies1371d ca x then x.credit49bOr50aFromNonSYear else 0
 ⟨!x.otherProvisionOrInconsistency,
  if linked338 ca x then some x.valid338ElectionUS else none,
  applies1371d ca x,i,x.transactionOfCChapter || x.dividend1368c2 || i>0 || x.lifoRecaptureIncrease⟩
theorem california_bindings (ca : Bool) (x : CrossRules) (v : AsC) :
 some (cTreatment ca x)=some v ↔
 (v.cRulesGenerally=true ↔ ¬x.otherProvisionOrInconsistency) ∧
 (v.mustUseSame338Election=(if ca ∧ 19970101≤x.yearBegin ∧ 19980101≤x.transactionOn
  then some x.valid338ElectionUS else none)) ∧
 (v.electionMereChangeFor50=true ↔ ¬ca ∨ x.yearBegin<19970101) ∧
 v.remainsLiableUnder1371d=(if v.electionMereChangeFor50 then x.credit49bOr50aFromNonSYear else 0) ∧
 (v.epAdjustmentUnderException=true ↔ x.transactionOfCChapter ∨ x.dividend1368c2 ∨
   v.remainsLiableUnder1371d>0 ∨ x.lifoRecaptureIncrease) := by
 rcases v with ⟨c,b,e,n,f⟩
 simp [cTreatment,linked338,applies1371d];grind
/-- Ordinary NOLs at entity level for current S year. No §1374
    or credit exception. Amounts are after all other limits.
    Member NOL contribution is before RTC §17276(b). -/
structure Carry where
 priorC : Nat
 priorSAllowedHere : Nat
 californiaLossOfCurrentS : Nat
 ownerShareAllowedApartFrom17276b : Nat
 shortByEndingS : Bool
 deriving Repr,ToJson,FromJson
def lossesInS (ca : Bool) (q : Carry) :=
 (0,if ca then q.priorSAllowedHere else 0,if ca then q.californiaLossOfCurrentS else 0,
   q.ownerShareAllowedApartFrom17276b,!q.shortByEndingS)
theorem no_ordinary_carry (ca : Bool) (q : Carry) (v : Nat × Nat × Nat × Nat × Bool) :
 some (lossesInS ca q)=some v ↔
 v.1=0 ∧ (if ca then v.2.1=q.priorSAllowedHere ∧ v.2.2.1=q.californiaLossOfCurrentS
    else v.2.1=0 ∧ v.2.2.1=0) ∧
 v.2.2.2.1=q.ownerShareAllowedApartFrom17276b ∧ (v.2.2.2.2=true ↔ ¬q.shortByEndingS) := by
 rcases v with ⟨a,b,c,d,e⟩
 cases ca <;> simp [lossesInS] <;>grind
def choice338 (elected : Bool) : CrossRules := ⟨false,20250101,20250117,elected,false,false,7600,false⟩
end TaxLaw.SubSLaw
