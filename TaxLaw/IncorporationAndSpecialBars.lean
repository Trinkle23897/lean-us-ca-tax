import TaxLaw.CalendarOfConformity
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (Reference Test Result prelim omitted readVersion specified byDate)
def commonDisregards : List Reference :=
 [.disc,.personalHolding,.foreignPersonalHolding,.foreignTrust,.foreignTaxesOrCredit,.federalCreditOrCarry]
def personalDisregards : List Reference :=
 [.electingSmallBusiness false,.earned911,.foreignCorporation false,.nonresidentAlien,
    .personalExemption151,.generationSkipping2601,.estate2001or2101]
theorem two_omission_lists (company : Bool) (x : Reference) (v : Bool) :
  some (omitted company x)=some v ↔
   (v=true ↔ x∈commonDisregards ∨ (¬company ∧ x∈personalDisregards) ∨ (company ∧ x=.fsc)) := by
  cases company <;> cases x <;> cases v <;> simp [commonDisregards,personalDisregards,omitted]

/-- A state adopts a rule only after testing the reference itself,
    operative period, exceptions, selection of a version and any
    related uncodified provision. A special state adoption can even
    admit a newer enactment. Neither date alone establishes that. -/
def Dated (t : Test) (d : California.Date) : Prop :=
  t.kind = .corrective101_508 ∨ t.kind = .sunset107_16 ∨
  (t.kind = .debt98_369or99_121 ∧ t.yearBegins.year ≥ 1987) ∨
  ((t.kind = .codified ∨ (t.kind=.relatedUncodified ∧ 1987≤t.federalEnactment.year)) ∧
      t.federalEnactment.stamp ≤ d.stamp)
def AppliesByReference (company : Bool) (t : Test) :=
  t.yearBegins.valid ∧ t.federalEnactment.valid ∧ t.incorporatesProvision=some true ∧
  t.applicableToEventAndPeriod=some true ∧ t.specific≠.speciallyDisallowed ∧ t.specific≠.unsettled ∧
  (t.specific=.speciallyAdopted ∨
     (¬omitted company t.reference ∧ ∃ d, specified t=some d ∧ Dated t d))
theorem by_enactment (c : Bool) (t : Test) (d : California.Date) :
   byDate c t d=.appliesSubjectToModifications ↔ ¬omitted c t.reference ∧ Dated t d := by
  cases e:t.kind <;> simp [byDate,Dated,e] <;> grind
theorem additional_requirements (t : Test) :
   prelim t=none ↔ t.yearBegins.valid ∧ t.federalEnactment.valid ∧
       t.incorporatesProvision=some true ∧ t.applicableToEventAndPeriod=some true ∧
       t.specific≠.speciallyDisallowed ∧ t.specific≠.unsettled := by
  have states : ∀ k : Option Bool, k=none ∨ k=some true ∨ k=some false := by
    intro s; cases s with
    | none => simp
    | some t => cases t <;>simp
  have a := states t.incorporatesProvision
  have o := states t.applicableToEventAndPeriod
  simp [prelim];grind
theorem code_is_adopted (company : Bool) (t : Test) :
   readVersion company t=.appliesSubjectToModifications ↔ AppliesByReference company t := by
  have a := additional_requirements t
  have p : prelim t ≠ some .appliesSubjectToModifications := by unfold prelim;grind
  cases r:prelim t <;> cases d:specified t <;>
     simp [AppliesByReference,readVersion,r,Conform.defaultResult,d] <;>grind [by_enactment]
theorem explanation_of_version (company : Bool) (t : Test) (v : Result) :
    some (readVersion company t)=some v ↔
     (v=.appliesSubjectToModifications ∧ AppliesByReference company t) ∨
     (v≠.appliesSubjectToModifications ∧
       (prelim t=some v ∨
         (prelim t=none ∧ t.specific ≠ .speciallyAdopted ∧
          ((specified t=none ∧ v=.checkVersion) ∨
            ∃ d, specified t=some d ∧ byDate company t d=v)))) := by
   rw [←code_is_adopted]
   cases r:prelim t <;> cases d:specified t <;>
     simp [readVersion,r,Conform.defaultResult,d] <;>grind
end TaxLaw.ConstructionLaw
