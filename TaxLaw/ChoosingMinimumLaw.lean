import TaxLaw.RankingMinimumCredits
namespace TaxLaw.MinimumLaw
open Lean
/-- §53 lies in part IV, §59A in part VII. The blanket
    part VI date does not by itself incorporate either one. -/
inductive Subject where
 | minimumCredit53e | capitalCeiling55b3 | afsi56A | smallCompany55e
 | privateActivityInterest57a5 | foreignCredit59a | possessions59b | otherPartVI
 | outsidePartVI
 deriving Repr,DecidableEq,ToJson,FromJson
inductive Version where
 | noTaxHere | excludedHere | differentPartOrTaxpayer | asOf20150101
 | specificModification
 deriving Repr,DecidableEq,ToJson
structure LookUp where
  subject : Subject
  electedChapter45 : Bool
  otherSpecificChangesApply : Option Bool
  deriving Repr,ToJson,FromJson
def express (co : Bool) (s : Subject) : Bool :=
  s==.minimumCredit53e || s==.afsi56A || s==.privateActivityInterest57a5 ||
  s==.foreignCredit59a || (co && (s==.smallCompany55e || s==.possessions59b)) ||
  (!co && s==.capitalCeiling55b3)
def different (co : Bool) (s : Subject) :=
 s==.outsidePartVI || (co && s==.capitalCeiling55b3) || (!co && (s==.smallCompany55e || s==.possessions59b))
def whichText (co : Bool) (p : LookUp) : Option Version :=
 if co && p.electedChapter45 then some .noTaxHere
 else if express co p.subject then some .excludedHere
 else if different co p.subject then some .differentPartOrTaxpayer
 else p.otherSpecificChangesApply.map (fun v => if v then .specificModification else .asOf20150101)
def Departures (co : Bool) : List Subject :=
 [.minimumCredit53e,.afsi56A,.privateActivityInterest57a5,.foreignCredit59a] ++
   if co then [.smallCompany55e,.possessions59b] else [.capitalCeiling55b3]
def Chosen (co : Bool) (p : LookUp) (v : Version) :=
  if co ∧ p.electedChapter45 then v=.noTaxHere else
  if p.subject∈Departures co then v=.excludedHere else
  if p.subject≠.otherPartVI then v=.differentPartOrTaxpayer else
  (p.otherSpecificChangesApply=some true ∧ v=.specificModification) ∨
  (p.otherSpecificChangesApply=some false ∧ v=.asOf20150101)
theorem override_before_date (co : Bool) (p : LookUp) (v : Version) :
 whichText co p=some v ↔ Chosen co p v := by
 have a : express co p.subject=true ↔ p.subject∈Departures co := by
   cases co <;>simp [express,Departures] <;>grind
 have b : ¬ express co p.subject → (different co p.subject=true ↔ p.subject≠.otherPartVI) := by
   cases co <;> cases p.subject <;> simp [express,different]
 unfold Chosen
 simp only [←a]
 unfold whichText
 cases p.otherSpecificChangesApply <;>simp <;>grind
inductive Jurisdiction where
 | personalCA | corporateCA | federal | elsewhere
 deriving Repr,DecidableEq,ToJson,FromJson
abbrev WhereAndWhat := Jurisdiction × Subject
/-- Did this particular section exclude the provision? "false"
    does not establish that some other law makes it applicable. -/
def prohibited (target : WhereAndWhat) (subject : WhereAndWhat) := decide (target=subject)
theorem only_this_exclusion (target x : WhereAndWhat) (v : Bool) :
 some (prohibited target x)=some v ↔ (v=true ↔ target.1=x.1 ∧ target.2=x.2) := by
 rw [Option.some.injEq,Bool.eq_iff_iff];cases target;cases x;simp [prohibited,iff_comm]

end TaxLaw.MinimumLaw
