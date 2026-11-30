import TaxLaw.ParagraphJudgments
import TaxLaw.FiduciaryDuty
import TaxLaw.SelfEarnings
import TaxLaw.BusinessDays
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Returns (IndividualTest Taxpayer)
deriving instance Repr, ToJson, FromJson for IndividualTest, Taxpayer
deriving instance Repr, ToJson, DecidableEq for Returns.Filer

-- Inputs for §§6012(a)(1)(A)-(D) when (f) is outside its date window.
-- The exemption and §63 amounts are dated inputs, not backfilled using
-- 2025 figures for earlier or later tax years.
structure OrdinaryThresholds where
  exemption151d : Nat
  basicOwn : Nat
  basicJoint : Nat
  ownAgeAddition : Nat
  spouseAgeAddition : Nat
  allAdditionalForTaxpayer : Nat
  head2b : Bool
  surviving2a : Bool
  exemptionForSpouseAllowedAnother : Bool
  covered151d2 : Bool
  dependent63c5 : Bool
  unearned : Nat
  minimum63c5A : Nat
  zero63c6 : Bool
  deriving Repr, ToJson, FromJson

def exemptionAmount (t : OrdinaryThresholds) :=
  if t.covered151d2 then 0 else t.exemption151d

def individualThreshold (t : OrdinaryThresholds) :=
  exemptionAmount t + t.basicOwn + t.ownAgeAddition

def jointThreshold (t : OrdinaryThresholds) :=
  2*exemptionAmount t + t.basicJoint + t.ownAgeAddition + t.spouseAgeAddition

def deniedExclusion (s : IndividualTest) (t : OrdinaryThresholds) :=
  t.zero63c6 || (t.dependent63c5 && (t.unearned>t.minimum63c5A+t.allAdditionalForTaxpayer ||
                                     s.ownGross>s.standard63))

def jointThresholdMet (s : IndividualTest) (t : OrdinaryThresholds) :=
  s.jointPermitted && s.homeTogetherAtClose && s.ownGross+s.otherGross<jointThreshold t &&
    !s.spouseFilesSeparately && !t.exemptionForSpouseAllowedAnother

def generalExcuse (s : IndividualTest) (t : OrdinaryThresholds) :=
  !deniedExclusion s t &&
    (((!s.married7703 || t.head2b || t.surviving2a) && s.ownGross<individualThreshold t) ||
      jointThresholdMet s t)

def sectionRequires (t : OrdinaryThresholds) : Taxpayer → Bool
 | .individual s excusedByRegulation =>
   let duty := if Returns.within6012f s then Returns.incomeDuty s
               else s.ownGross≥exemptionAmount t && !generalExcuse s t
   !excusedByRegulation && duty
 | entity => (Returns.duty entity).getD false

theorem special_controls (t : OrdinaryThresholds) (s : IndividualTest) (waiver : Bool)
   (h : Returns.within6012f s) :
   Returns.duty (.individual s waiver) = some (sectionRequires t (.individual s waiver)) := by
  simp [Returns.duty,sectionRequires,h]

def unshielded (ordinary excluded121 excluded911 : Nat) := ordinary + excluded121 + excluded911

structure ReturnFile where
  subject : Taxpayer
  ordinary : OrdinaryThresholds
  -- Individual gross income before applying the add-backs below; exclude
  -- no amount twice. For a trust, exclude the separately supplied shares.
  addGain121 : Nat
  addIncome911 : Nat
  spouseAdd121and911 : Nat
  exemptTrust408e : Bool
  chapter63CDPartnershipGross : Nat
  chapter63CDPartnershipTaxable : Int
  deceased : Bool
  unable : Bool
  partialReceiverByLaw : Bool
  officerControlsAllOrSubstantiallyAll : Bool
  jointFiduciaryCount : Nat
  statementAndRegulationsSatisfied : Bool
  exemptInterest : Nat
  affiliatedCorporation : Bool
  deriving Repr, ToJson, FromJson

def sharesFor6012 (t : ReturnFile) : Int :=
    if t.exemptTrust408e then t.chapter63CDPartnershipTaxable else t.chapter63CDPartnershipGross

def subject6012 (q : ReturnFile) : Taxpayer :=
  let gross := fun n => unshielded n q.addGain121 q.addIncome911
  match q.subject with
  | .individual s waived =>
     .individual {s with ownGross:=gross s.ownGross,otherGross:=s.otherGross+q.spouseAdd121and911} waived
  | .trust n taxable alien => .trust ((gross n : Int)+sharesFor6012 q).toNat taxable alien
  | .estate n alien => .estate (gross n) alien
  | .bankruptcy7or11 n threshold => .bankruptcy7or11 (gross n) threshold
  | v => v

def orderedFiler (q : ReturnFile) : Option Returns.Filer :=
  let p := subject6012 q
  if sectionRequires q.ordinary p then
    some (Returns.acts p q.deceased q.unable q.partialReceiverByLaw q.officerControlsAllOrSubstantiallyAll)
  else none

def soleFiler2025 (income : Nat) : IndividualTest :=
   ⟨20250101,income,0,false,15750,31500,false,false,false,false⟩

def thresholdExample (income : Nat) : ReturnFile :=
   ⟨.individual (soleFiler2025 income) false,⟨0,15750,31500,0,0,0,false,false,false,false,false,0,1350,false⟩,
    0,0,0,false,0,0,false,false,false,false,0,false,0,false⟩

theorem separation_of_chart_a (wages : Nat) :
   (orderedFiler (thresholdExample wages)).isSome ≠ Returns.chartA wages 15750 ↔ wages=15750 := by
   have decides (b : Bool) (f : Returns.Filer) : (if b then some f else none).isSome=b := by
     cases b <;> rfl
   simpa [orderedFiler,decides,thresholdExample,soleFiler2025,subject6012,unshielded,sectionRequires,
         Returns.within6012f,Returns.acts] using
    Returns.exact_disagreement (soleFiler2025 wages) rfl rfl

def gainDespiteExclusion : ReturnFile :=
   {thresholdExample 1600 with addGain121:=14500,exemptInterest:=37}

theorem excluded_gain_still_counts :
    orderedFiler (thresholdExample 1600)=none ∧ orderedFiler gainDespiteExclusion=some .taxpayer :=
   by decide +kernel

inductive FilingEffect where
 | dutyToFile (required : Bool)
 | filingAgent (person : Returns.Filer)
 | includeDollars (purpose : String) (dollars : Int)
 | boundary (purpose : String) (dollars : Nat)
 | lastDate (due : Option California.Date)
 | instruction (rule : String)
 | seTaxDollars (first second total : Int)
 | caThresholds (limits : Returns.Cutoffs)
 deriving Repr, ToJson, DecidableEq
abbrev FilingRows := List (List (Norm FilingEffect))

def fileNotice (subject barred : Bool) (text : String) : Norm FilingEffect :=
    clause subject barred (.instruction text)
end TaxLaw.CodeConstructionLaw
