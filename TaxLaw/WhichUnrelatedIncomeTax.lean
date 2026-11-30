import TaxLaw.AcknowledgedExemptions
import TaxLaw.UnrelatedIncome
namespace TaxLaw.EntityIncomeLaw
open Lean
inductive Tariff where
   | outside | corporate | fiduciary
   deriving Repr,ToJson,DecidableEq

structure Status511 where
   exempt501aApartFromNamedParts : Bool
   trustSubjectToJButForExemption : Bool
   instrumentality501c1 : Bool
   governmentCollegeOrUniversity : Bool
   corporationWhollyOwnedBySuchColleges : Bool
   titleCorporation501c2 : Bool
   netPaidToExempt501aOrCollectionCostsExceedReceipts : Bool
   filesConsolidatedWithExemptRecipient : Bool
   deriving Repr,ToJson,FromJson

def fiduciary511 (s : Status511) :=
    s.exempt501aApartFromNamedParts && s.trustSubjectToJButForExemption
def corporation511 (s : Status511) :=
    (s.exempt501aApartFromNamedParts && !fiduciary511 s && !s.instrumentality501c1) ||
       s.governmentCollegeOrUniversity || s.corporationWhollyOwnedBySuchColleges

def impose511 (s : Status511) : Option (Tariff × Bool) :=
   if fiduciary511 s && corporation511 s then none else
   if fiduciary511 s then some (.fiduciary,false)
   else if corporation511 s then
      some (.corporate,s.titleCorporation501c2 &&
       s.netPaidToExempt501aOrCollectionCostsExceedReceipts && s.filesConsolidatedWithExemptRecipient)
   else some (.outside,false)

theorem federal_imposition (s : Status511) (v : Tariff × Bool) :
   impose511 s=some v ↔
    (v.1 = .fiduciary ↔ s.exempt501aApartFromNamedParts ∧ s.trustSubjectToJButForExemption) ∧
    (v.1 = .corporate ↔ (s.exempt501aApartFromNamedParts ∧ ¬s.trustSubjectToJButForExemption ∧
       ¬s.instrumentality501c1) ∨ s.governmentCollegeOrUniversity ∨ s.corporationWhollyOwnedBySuchColleges) ∧
    (v.2 ↔ v.1 = .corporate ∧ s.titleCorporation501c2 ∧
        s.netPaidToExempt501aOrCollectionCostsExceedReceipts ∧ s.filesConsolidatedWithExemptRecipient) := by
   rcases v with ⟨a,b⟩
   cases a <;> simp [impose511,corporation511,fiduciary511] <;> grind

inductive FormOfTaxpayer where
   | corporation | bankOrFinancialCorporation | association | businessTrust | ordinaryTrust | other
   deriving Repr,ToJson,FromJson,DecidableEq
structure Status23731 where
   began : Nat
   exemptUnderChapter : Bool
   articleException : Bool
   form : FormOfTaxpayer
   deriving Repr,ToJson,FromJson

def caTariff : FormOfTaxpayer → Tariff
   | .corporation | .association | .businessTrust => .corporate
   | .ordinaryTrust => .fiduciary
   | _ => .outside

def subject23731 (s : Status23731) : Bool := s.began>1970 && s.exemptUnderChapter

def imposeCA (s : Status23731) :=
   if subject23731 s && !s.articleException then caTariff s.form else .outside

theorem ca_imposition (s : Status23731) (v : Tariff) :
   some (imposeCA s)=some v ↔
    (v = .fiduciary ↔ s.began≥1971 ∧ s.exemptUnderChapter ∧ ¬s.articleException ∧ s.form = .ordinaryTrust) ∧
    (v = .corporate ↔ s.began≥1971 ∧ s.exemptUnderChapter ∧ ¬s.articleException ∧
         s.form∈[.corporation,.association,.businessTrust]) := by
   cases h : s.form <;> cases v <;> simp [imposeCA,subject23731,caTariff,h] <;> grind

structure ForeignCredit where
   subject511 : Bool
   taxesOfForeignCountriesOrUSPossessions : Nat
   maximum901ComputedUsingUBTI : Nat
   beforeCredit : Nat
   deriving Repr,ToJson,FromJson

def exemptForeignCredit (q : ForeignCredit) :=
    if !q.subject511 then 0 else
      TaxExempt.restrictedFTC q.beforeCredit
         (min q.taxesOfForeignCountriesOrUSPossessions q.maximum901ComputedUsingUBTI)

theorem foreign_credit_for_ubti (q : ForeignCredit) (n : Nat) :
    some (exemptForeignCredit q)=some n ↔
    (¬q.subject511 ∧ n=0) ∨ (q.subject511 ∧
        n≤q.beforeCredit ∧ n≤q.taxesOfForeignCountriesOrUSPossessions ∧ n≤q.maximum901ComputedUsingUBTI ∧
         (n=q.beforeCredit ∨ n=q.taxesOfForeignCountriesOrUSPossessions ∨ n=q.maximum901ComputedUsingUBTI)) := by
     simp [exemptForeignCredit,TaxExempt.restrictedFTC];grind

/-- Which §512 cross-reference applies in California? The printed
    substitution for former (c)(20) does not revive a repealed class. -/
inductive IncomeProvision where
   | foreign | special (paragraph : Nat) | farmDues | remainder
   deriving Repr,ToJson,FromJson,DecidableEq
inductive StateTreatment where
   | omit | adoptSubjectToOtherLaw | referTo (sectionNumber : String)
   deriving Repr,ToJson,DecidableEq
def incorporate : IncomeProvision → StateTreatment
   | .foreign => .omit
   | .special 7 => .referTo "23701g"
   | .special 9 => .referTo "23701i"
   | .special 17 => .referTo "23701n"
   | .special 20 => .referTo "23701q"
   | .farmDues => .referTo "23701a"
   | _ => .adoptSubjectToOtherLaw

def substitutions : List (IncomeProvision × StateTreatment) :=
   [(.foreign,.omit),(.special 7,.referTo "23701g"),(.special 9,.referTo "23701i"),
    (.special 17,.referTo "23701n"),(.special 20,.referTo "23701q"),(.farmDues,.referTo "23701a")]

theorem which_512 (p : IncomeProvision) (v : StateTreatment) :
    some (incorporate p)=some v ↔
    (p,v)∈substitutions ∨ (p∉substitutions.map Prod.fst ∧ v = .adoptSubjectToOtherLaw) := by
   simp [substitutions]
   unfold incorporate; split <;> grind
end TaxLaw.EntityIncomeLaw
