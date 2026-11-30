import TaxLaw.UnrelatedBusinessGroups
namespace TaxLaw.EntityIncomeLaw
open Lean
structure Filing where
   recognition : Application
   fiduciary : Bool
   federalLines : StatementOfTrades
   californiaLines : StatementOfTrades
   foreignTaxes : Nat
   allowable901OnUBTI : Nat
   fullYearDomesticFullCAAllBasesAndAllocationsResolved : Bool
   onlyOrdinaryUBITNoOtherTaxesOrCredits : Bool
   deriving Repr,ToJson,FromJson

/-- Recognized domestic entities with ordinary unrelated income.
    The special gross-income classes, 512(a)(3), are considered
    separately. Costs on each side are independently allocated. -/
def eligibleFiling (x : Filing) :=
   x.recognition.eventStamp/10000==2025 && x.fullYearDomesticFullCAAllBasesAndAllocationsResolved &&
      x.onlyOrdinaryUBITNoOtherTaxesOrCredits &&
      ![7,9,17].contains (TaxExempt.code x.recognition.facts.organization)

def usCharacter (x : Filing) (z : ElectionResult) : Status511 :=
   ⟨z.recognition.selectedFederalCategory,x.fiduciary,false,false,false,
       TaxExempt.code x.recognition.facts.organization==2,false,false⟩
def caCharacter (x : Filing) (z : ElectionResult) : Status23731 :=
   ⟨2025,z.stateStatusAfterReinstatementTest==some true,false,
       if x.fiduciary then .ordinaryTrust else .corporation⟩

def taxedAs (trust : Bool) : Tariff := if trust then .fiduciary else .corporate
def subjectOnBoth (x : Filing) (z : ElectionResult) :=
   eligibleFiling x && impose511 (usCharacter x z)==some (taxedAs x.fiduciary,false) &&
     imposeCA (caCharacter x z)==taxedAs x.fiduciary

theorem dual_exemption (x : Filing) (z : ElectionResult) :
    subjectOnBoth x z ↔ eligibleFiling x ∧ z.recognition.selectedFederalCategory ∧
       z.stateStatusAfterReinstatementTest=some true := by
    cases h : x.fiduciary <;> simp [subjectOnBoth,impose511,corporation511,fiduciary511,
        usCharacter,imposeCA,caCharacter,caTariff,subject23731,taxedAs,h] <;> grind

structure TaxOnActivity where
   federal : UnrelatedAmounts
   california : UnrelatedAmounts
   foreignCredit : Nat
   federalNet : Nat
   californiaTax : Nat
   combinedOrdinary : Nat
   reachesFederalGross990T : Bool
   state109GrossTest : Option Bool
   deriving Repr,ToJson,DecidableEq

def earnedCredit (x : Filing) (base : Nat) : ForeignCredit :=
    ⟨true,x.foreignTaxes,x.allowable901OnUBTI,TaxExempt.ordinary false x.fiduciary base⟩

def jointAssessment (x : Filing) (f s : UnrelatedAmounts) : TaxOnActivity :=
   let credit := exemptForeignCredit (earnedCredit x f.taxable)
   let us := TaxExempt.ordinary false x.fiduciary f.taxable-credit
   let state := TaxExempt.ordinary true x.fiduciary s.taxable
   ⟨f,s,credit,us,state,us+state,f.gross≥1000,TaxExempt.needs109 s.gross⟩

def computeUBIT (x : Filing) : Option TaxOnActivity := do
   let r ← readApplication false x.recognition
   if !subjectOnBoth x r then none else
   let u ← groupedTaxable false x.federalLines
   let c ← groupedTaxable true x.californiaLines
   return jointAssessment x u c

def recognizedOnBoth (x : Filing) :=
   ∃ r,readApplication false x.recognition=some r ∧
       eligibleFiling x ∧ r.recognition.selectedFederalCategory ∧
       r.stateStatusAfterReinstatementTest=some true

theorem amounts_on_both_forms (x : Filing) (v : TaxOnActivity) :
    computeUBIT x=some v ↔ recognizedOnBoth x ∧
    siloAmounts false x.federalLines v.federal ∧ siloAmounts true x.californiaLines v.california ∧
    v.foreignCredit=exemptForeignCredit (earnedCredit x v.federal.taxable) ∧
    v.federalNet+v.foreignCredit=TaxExempt.ordinary false x.fiduciary v.federal.taxable ∧
    v.californiaTax=TaxExempt.ordinary true x.fiduciary v.california.taxable ∧
    v.combinedOrdinary=v.federalNet+v.californiaTax ∧
    (v.reachesFederalGross990T ↔ v.federal.gross≥1000) ∧
    v.state109GrossTest=TaxExempt.needs109 v.california.gross := by
   have maxCredit (w : Nat) : exemptForeignCredit (earnedCredit x w) ≤ TaxExempt.ordinary false x.fiduciary w := by
       exact Nat.min_le_left ..
   unfold computeUBIT recognizedOnBoth
   rw [←separate_less_one_deduction,←separate_less_one_deduction]
   cases hr : readApplication false x.recognition with
   | none => simp
   | some r =>
      have ok := dual_exemption x r
      cases h : subjectOnBoth x r with
      | false => simp [h]; grind
      | true =>
        cases u : groupedTaxable false x.federalLines <;>
          cases c : groupedTaxable true x.californiaLines <;>
          cases v <;> simp [h,jointAssessment] <;> grind

def onBothForms (x : Filing) : Except String TaxOnActivity :=
   match computeUBIT x with
   | none => .error "Resolve 2025 recognition and continued exemption on each return, group trades and allocate costs, or use the applicable special or ordinary return."
   | some a => .ok a

def jointUBIT (x : StatementOfTrades) : Filing :=
    ⟨notifyLoss false .noLoss false,false,x,x,0,0,true,true⟩

def bothSilos (one : Bool) := jointUBIT (storeItems one)

def rentalReturn (qualified : Bool) := jointUBIT
    ⟨[[.lease ⟨true,true,qualified,true,26000⟩ 18000 true 5000]],false,[],true⟩

def fairReturn (maximumDays : Nat) :=
    jointUBIT ⟨[[.event (businessEvent (.fair 3 true true (.reducedShareLicense maximumDays)))
                        7800 2100]],false,[],true⟩
end TaxLaw.EntityIncomeLaw
