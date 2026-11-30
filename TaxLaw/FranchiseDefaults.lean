import TaxLaw.ActivityAfterInterruption
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open CompanyLife (Entity Taxpayer Default Notice cutoff monthEnd reachable timelyNotice)

structure BusinessForm where
   corporationTaxedUnderChapter : Bool
   describedAsLLCByOrganizingStatute : Bool
   foreignEntityIdentifiedAsLLCByRegulation : Bool
   domestic : Bool
   requiredToRegister : Bool
   actuallyRegisteredOrQualified : Bool
   deriving Repr,ToJson,FromJson

def treatsLLC (x : BusinessForm) :=
   x.describedAsLLCByOrganizingStatute || x.foreignEntityIdentifiedAsLLCByRegulation

def businessForm (x : BusinessForm) : Taxpayer :=
   ⟨if treatsLLC x then .stateTribalOrForeignLLC else
       if x.corporationTaxedUnderChapter then .taxableCorporation else .other,
    x.domestic,x.actuallyRegisteredOrQualified⟩

/-- Comprises corporate taxpayers and statutory, tribal, and
    regulation-identified foreign LLCs. For LLCs the articles and
    debt terms cover organization, §§17941–42 and former §§23091–92. -/
def classAndReach (x : BusinessForm) :=
   ((businessForm x).form != .other,treatsLLC x,reachable (businessForm x))

theorem actual_registration (x : BusinessForm) (v : Bool × Bool × Bool) :
   some (classAndReach x)=some v ↔
    (v.1 ↔ v.2.1 ∨ x.corporationTaxedUnderChapter) ∧
    (v.2.1 ↔ x.describedAsLLCByOrganizingStatute ∨ x.foreignEntityIdentifiedAsLLCByRegulation) ∧
    (v.2.2 ↔ v.1 ∧ (x.domestic ∨ x.actuallyRegisteredOrQualified)) := by
   rcases v with ⟨a,b,c⟩
   simp only [classAndReach,Option.some.injEq,Prod.mk.injEq]
   rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c)]
   simp [reachable,businessForm,treatsLLC];grind

/-- 'amount' means remaining unpaid at 18:00 local time including
    any amount of penalty, interest or other Article 7 liability. -/
inductive DueItem where
   | returnOrEarly19001OrPart11 (yearEnd due : Date) (atFilingDate : Bool) (amount : Nat)
   | noticeDemand19001OrPart11 (due : Date) (amount : Nat)
   | articleSeven (payable : Date) (amount : Nat)
   | missingPart11Return | established23775 | curedOrOther
   deriving Repr,ToJson,FromJson

def ninth (d : Date) := {Procedure.months d 9 with day:=15}

def violation : DueItem → Option Default
  | .returnOrEarly19001OrPart11 endDate due atFiling amt =>
     if (atFiling || due.stamp≤(ninth endDate).stamp) && amt>0
     then some (.returnOrEarlyDebt endDate) else none
  | .noticeDemand19001OrPart11 day amt | .articleSeven day amt =>
     if amt>0 then some (.demandedOrArticle7 day) else none
  | .missingPart11Return => some .missingRequiredReturn
  | .established23775 => some .section23775
  | .curedOrOther => none

def datedDefault : DueItem → Bool
  | .returnOrEarly19001OrPart11 e d .. => e.valid && d.valid
  | .noticeDemand19001OrPart11 d _ | .articleSeven d _ => d.valid
  | _ => true

inductive DefaultClock where
   | noCause | nonpaymentAtSix (day : Date) | nonmonetary
   deriving Repr,DecidableEq,ToJson

def defaultDay (x : DueItem) : Option DefaultClock :=
    if !datedDefault x then none else
    some (match (violation x).map cutoff with
        | none => .noCause
        | some none => .nonmonetary
        | some (some day) => .nonpaymentAtSix day)

def timeOfDefault : DueItem → DefaultClock
  | .returnOrEarly19001OrPart11 e d atFiling n =>
     if n=0 ∨ (¬atFiling ∧ (ninth e).stamp<d.stamp) then .noCause else .nonpaymentAtSix (monthEnd e 12)
  | .noticeDemand19001OrPart11 d n | .articleSeven d n =>
     if n=0 then .noCause else .nonpaymentAtSix (monthEnd d 11)
  | .missingPart11Return | .established23775 => .nonmonetary
  | _ => .noCause

theorem year_end_or_demand (x : DueItem) (v : DefaultClock) :
    defaultDay x=some v ↔ datedDefault x ∧ v=timeOfDefault x := by
   cases x <;> simp [defaultDay,violation,timeOfDefault,cutoff] <;> grind

def debtExample (day : Nat) : DueItem :=
    .returnOrEarly19001OrPart11 ⟨2024,12,31⟩ ⟨2025,9,day⟩ false 1
end TaxLaw.CompanyGroupLaw
