import TaxLaw.WorthlessnessChoice
namespace TaxLaw.DamageLaw
open Lean
open Financial
structure MemberAssets where
 taxableYearBegan : Nat
 ownBasis : Nat
 group1563a1Average? : Option Nat
 intercompanyInterestNotEliminated : Nat
 deriving Repr,FromJson,ToJson
def aggregate (x : MemberAssets) :=
 max x.ownBasis (x.group1563a1Average?.getD 0-x.intercompanyInterestNotEliminated)
def over500 (x : MemberAssets) := decide (aggregate x>500000000)
structure Banksize where
 present : MemberAssets
 previous : List MemberAssets
 reserveLastYear : Bool
 deriving Repr,FromJson,ToJson
def coveredSize (x : MemberAssets) :=
 x.taxableYearBegan>19861231 && over500 x
def disqualified (x : Banksize) :=
 let before:=x.previous.any coveredSize
 (over500 x.present || before,coveredSize x.present && !before && x.reserveLastYear)
theorem threshold_in_group (x : MemberAssets) (v : Bool) :
 some (over500 x)=some v ↔ (v ↔ x.ownBasis>500000000 ∨
 ∃ n,x.group1563a1Average?=some n ∧ n>500000000+x.intercompanyInterestNotEliminated) := by
 cases a:x.group1563a1Average? <;>simp [over500,aggregate,a,ExclusionLaw.sameAnswer v] <;>omega
theorem first_disqualification (x : Banksize) (v : Bool × Bool) :
 some (disqualified x)=some v ↔
 (v.1 ↔ over500 x.present ∨ ∃ k∈x.previous,coveredSize k) ∧
 (v.2 ↔ x.reserveLastYear ∧ coveredSize x.present ∧ ∀ k∈x.previous,¬coveredSize k) := by
 rcases v with ⟨a,b⟩;simp [disqualified,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
def baseYear (x : Nat × Nat × Nat) := if x.1>19871231 then x.2.2 else x.2.1
theorem fix_1987 (x : Nat × Nat × Nat) (v : Nat) :
 some (baseYear x)=some v ↔ (x.1≤19871231 ∧ v=x.2.1) ∨ (x.1>19871231 ∧ v=x.2.2) := by
 simp [baseYear];grind
structure Reserve where
 loans : History
 domesticExceptForForeignAndRestrictedToECI : Bool
 electInsteadOfDirect : Bool
 FTBapproved : Bool
 deriving Repr,FromJson,ToJson
def usableReserve (ca : Bool) (s : Reserve) :=
 s.electInsteadOfDirect && !large s.loans &&
 (if ca then s.FTBapproved && institution s.loans.charter
  else institution s.loans.charter || s.domesticExceptForForeignAndRestrictedToECI)
def termHistory (x : History) :=
 x.current.closing>0 && (x.preceding.length==5 || (x.preceding.length<5 && x.shorterPeriodApproved))
-- At most the eligible whole-dollar addition elected. Basis
-- reported for the correct base year, only qualifying loans.
def addReserve (ca : Bool) (s : Reserve) : Option (Bool × Nat) :=
 if !usableReserve ca s then some (false,0)
 else if termHistory s.loans then some (true,allowed s.loans) else none
theorem experience_method (ca : Bool) (s : Reserve) (v : Bool × Nat) :
 addReserve ca s=some v ↔
 if usableReserve ca s then termHistory s.loans ∧ v.1 ∧
 (if estimate s.loans≤s.loans.beforeAddition then v.2=0
  else v.2+s.loans.beforeAddition=min (s.loans.beforeAddition+s.loans.requested) (estimate s.loans))
 else v=(false,0) := by
 have h:usableReserve ca s → ¬large s.loans:=by simp [usableReserve];grind
 rcases v with ⟨a,b⟩;simp [addReserve,allowed];grind
def fundReserve (assets : Nat) : Reserve := ⟨(loanBook assets).loans,false,true,true⟩
structure BankTransition where
 changeRequiredBy2002Act : Bool
 firstYearStartingIn2002OrLater : Bool
 largeOrFinancialCorporationCannotUse585 : Bool
 atCloseLastYearBeginningBefore2002 : Nat
 deriving Repr,FromJson,ToJson
-- True denotes taxpayer/member initiated, approved accounting
-- change at year end. Report recognized and extinguished amounts
-- in half-dollars. Neither changes the §24348(a)(1) limit.
def transition (x : BankTransition) :=
 let a:=x.changeRequiredBy2002Act && x.firstYearStartingIn2002OrLater
 let n:=if a && x.largeOrFinancialCorporationCannotUse585 then x.atCloseLastYearBeginningBefore2002 else 0
 (a,n,n)
theorem half_at_close (x : BankTransition) (v : Bool × Nat × Nat) :
 some (transition x)=some v ↔
 (v.1 ↔ x.firstYearStartingIn2002OrLater ∧ x.changeRequiredBy2002Act) ∧
 v.2.1=v.2.2 ∧ v.2.1+v.2.2=(if v.1 ∧ x.largeOrFinancialCorporationCannotUse585 then
    2*x.atCloseLastYearBeginningBefore2002 else 0) := by
 rcases v with ⟨a,b,c⟩;simp [transition];grind
end TaxLaw.DamageLaw
