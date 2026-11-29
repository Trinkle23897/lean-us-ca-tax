import TaxLaw.AuthorityShares
namespace TaxLaw.BondLaw
open Lean
inductive Objective where
 | facility (paragraph142 : Nat) | mortgageOrCertificate | student | redevelopment | other
 deriving Repr,DecidableEq,FromJson,ToJson
def authorized : Objective → Bool
 | .facility n=>1≤n && n≤17
 | .other=>false
 | _=>true
structure Election where
 year : Nat
 cap : Nat
 used : Nat
 alreadyIrrevocablyElected : Bool
 forEach : List (Objective × Nat)
 deriving Repr,FromJson,ToJson
def canElect (x : Election) :=
 let n:=(x.forEach.map Prod.snd).sum
 x.year>1985 && !x.alreadyIrrevocablyElected && x.forEach.all (fun a=>authorized a.1) &&
 n>0 && n≤x.cap-x.used
theorem match_excess (x : Election) (v : Bool) :
 some (canElect x)=some v ↔
 let n:=(x.forEach.map Prod.snd).sum
 (v ↔ x.year≥1986 ∧ ¬x.alreadyIrrevocablyElected ∧ (∀ a∈x.forEach, authorized a.1) ∧
   n>0 ∧ x.used+n≤x.cap) := by
 simp [canElect,ExclusionLaw.sameAnswer v];grind
def additional2008 (x : Nat × Nat) : Option (Nat × Nat) :=
 if x.1>x.2 || x.2=0 then none else some (11000000000*x.1,x.2)
theorem national_supplement (x v : Nat × Nat) :
 additional2008 x=some v ↔ v.2=x.2 ∧ 0<v.2 ∧ x.1≤v.2 ∧ v.1=11000000000*x.1 := by
 rcases v with ⟨a,b⟩;simp [additional2008];grind
structure CarryLot where
 year : Nat
 housing2008 : Bool
 purpose : Objective
 amountRemaining : Nat
 deriving Repr,FromJson,ToJson
structure CarryClaim where
 year : Nat
 purpose : Objective
 qualifiedHousingReplacing42MonthsWith12 : Bool
 lots : List CarryLot
 needed : Nat
 deriving Repr,FromJson,ToJson
def supplemental (x : CarryClaim) := x.year≤2010 &&
 (x.purpose==.facility 7 || (x.purpose==.mortgageOrCertificate && x.qualifiedHousingReplacing42MonthsWith12))
def transferable (q : CarryClaim × CarryLot) :=
 let (x,l):=q
 l.year>1985 && x.year>l.year && x.year≤l.year+3 && x.purpose==l.purpose && authorized l.purpose &&
 (!l.housing2008 || (l.year==2008 && supplemental x))
theorem carry_expiration (q : CarryClaim × CarryLot) (v : Bool) :
 some (transferable q)=some v ↔
 let x:=q.1
 let l:=q.2
 (v ↔ x.purpose=l.purpose ∧ authorized x.purpose ∧ l.year≥1986 ∧
    (x.year=l.year+1 ∨ x.year=l.year+2 ∨ x.year=l.year+3) ∧
    (l.housing2008→l.year=2008 ∧ x.year≤2010 ∧ (x.purpose=.facility 7 ∨
        (x.purpose=.mortgageOrCertificate ∧ x.qualifiedHousingReplacing42MonthsWith12)))) := by
 rcases q with ⟨x,l⟩;simp [transferable,supplemental,ExclusionLaw.sameAnswer v];grind
def fromYear (x : CarryClaim) (age : Nat) :=
 ((x.lots.filter (fun l=> l.year+age==x.year && transferable (x,l))).map CarryLot.amountRemaining).sum
def consumed (x : CarryClaim) :=
 let a:=min x.needed (fromYear x 3)
 let b:=min (x.needed-a) (fromYear x 2)
 let c:=min (x.needed-a-b) (fromYear x 1)
 (a,b,c,x.needed-a-b-c)
theorem older_purpose_first (x : CarryClaim) (v : Nat × Nat × Nat × Nat) :
 some (consumed x)=some v ↔
 let (a,b,c,d):=v
 a≤fromYear x 3 ∧ b≤fromYear x 2 ∧ c≤fromYear x 1 ∧ a+b+c+d=x.needed ∧
 (a<fromYear x 3→b+c+d=0) ∧ (b<fromYear x 2→c+d=0) ∧ (c<fromYear x 1→d=0) := by
 rcases v with ⟨a,b,c,d⟩;simp [consumed];omega
def carryExample (old : Nat) : CarryClaim :=
 ⟨2025,.student,false,[⟨2024,false,.student,1000⟩,⟨old,false,.student,6000⟩,
 ⟨2022,false,.mortgageOrCertificate,70000⟩],6500⟩
end TaxLaw.BondLaw
