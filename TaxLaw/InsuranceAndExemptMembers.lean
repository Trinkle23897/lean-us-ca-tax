import TaxLaw.GroupStockAndVoting
namespace TaxLaw.CompanyGroupLaw
open Lean
/-- §1504(b) through (f). Ownership and the separate regulation
    determining which companies make a valid election are upstream. -/
inductive CorporateClass where
  | domestic
  | exempt (holding501c2 incomeFromSuch : Bool)
  | life (fullPriorAffiliatedYears : Nat)
  | borderEntity (contiguous whollyControlled otherSharesOnlyDirectors
                   solePropertyCompliance domesticOption : Bool)
  | foreign | subM | disc | sElection
  | formerDisc
  deriving Repr,ToJson,FromJson,DecidableEq

def titleEntity : CorporateClass → Bool
  | .exempt holding _ => holding
  | _ => false

def relatedExempt : CorporateClass → Bool
  | .exempt holding draws => holding || draws
  | _ => false

def lifeInsurer : CorporateClass → Bool
  | .life _ => true
  | _ => false

structure EntitySet where
  members : List CorporateClass
  effectiveElection1504c2 : Bool
  deriving Repr,ToJson,FromJson

def lifeAlone (x : EntitySet) := x.members.length≥2 && x.members.all lifeInsurer
def exemptAlone (x : EntitySet) :=
  x.members.length≥2 && x.members.any titleEntity && x.members.all relatedExempt

def admitted (x : EntitySet) : CorporateClass → Bool
  | .domestic | .formerDisc => true
  | .life n => lifeAlone x || (x.effectiveElection1504c2 && n≥5)
  | .exempt .. => exemptAlone x
  | .borderEntity c w d s e => c && w && d && s && e
  | .foreign | .subM | .disc | .sElection => false

def MemberEligible (x : EntitySet) : CorporateClass → Prop
  | .domestic | .formerDisc => True
  | .life n => (2≤x.members.length ∧ ∀ m∈x.members, lifeInsurer m) ∨
              (x.effectiveElection1504c2 ∧ 5≤n)
  | .exempt .. => 2≤x.members.length ∧ (∃ m∈x.members,titleEntity m) ∧
                    ∀ m∈x.members,relatedExempt m
  | .borderEntity c w d s e => c ∧ w ∧ d ∧ s ∧ e
  | .foreign | .subM | .disc | .sElection => False

theorem eligible_class (x : EntitySet) (m : CorporateClass) :
  admitted x m ↔ MemberEligible x m := by
  cases m <;> simp [admitted,MemberEligible,lifeAlone,exemptAlone,and_assoc]

/-- Inoperative parts while the mixed-group election is effective.
    The §243(b)(2) part is its insurance exception only. -/
def inoperative :=
  ["243(b)(3)","243(b)(2) insurance exception","542(b)(5)","1563(a)(4)",
   "1563(b)(2)(D)","1563(b)(3)(C) reference to 1563(b)(2)(D)"]

def including (x : EntitySet) :=
   (x.members.map (admitted x),if x.effectiveElection1504c2 then inoperative else [])

theorem company_classes (x : EntitySet) (v : List Bool × List String) :
    some (including x)=some v ↔
    v.1.length=x.members.length ∧
    (∀ (i : Nat) m, x.members[i]?=some m → (v.1[i]?=some true ↔ MemberEligible x m)) ∧
    v.2=(if x.effectiveElection1504c2 then inoperative else []) := by
  constructor
  · intro h; cases h
    simp [including,←eligible_class];grind
  · rintro ⟨len,each,turnedOff⟩
    have a : v.1=x.members.map (admitted x) := by
      apply List.ext_getElem
      · simp [len]
      intro i h _
      have b : i < x.members.length := by omega
      have c := each i _ (List.getElem?_eq_getElem b)
      rw [←eligible_class, List.getElem?_eq_getElem h] at c
      rw [List.getElem_map,Bool.eq_iff_iff]
      simpa using c
    cases v; simp_all [including]

structure FormerExport where
  formerlyDISCAndOtherwiseMember : Bool
  taxYear : Nat
  unpreviouslyTaxedAccumulatedDistribution : Nat
  deemed1984act805b3 : Nat
  deriving Repr,ToJson,FromJson

def removeDisc (x : FormerExport) :=
  if x.formerlyDISCAndOtherwiseMember && x.taxYear≥1985
  then x.unpreviouslyTaxedAccumulatedDistribution+x.deemed1984act805b3 else 0

theorem two_export_items (x : FormerExport) (v : Nat) :
   some (removeDisc x)=some v ↔
   v=if 1984<x.taxYear ∧ x.formerlyDISCAndOtherwiseMember
     then x.unpreviouslyTaxedAccumulatedDistribution+x.deemed1984act805b3 else 0 := by
  simp [removeDisc];grind
end TaxLaw.CompanyGroupLaw
