import TaxLaw.SafetyAnnuity
namespace TaxLaw.ProtectedLaw
open Lean
open Alt California.Enterprise
deriving instance Repr,ToJson for Alt.Recovery
def separateACE (x : Allocated) := if allocable x then some (adjusted x) else none
theorem local_first (x : Allocated) (v : CAEarnings) :
 separateACE x=some v ↔ x.denominator>0 ∧ x.numerator≤x.denominator ∧
 v.before=portionCA x x.beforeACEWorld x.beforeACEHere ∧
 v.earnings=portionCA x x.aceWorld x.aceHere ∧
 v.current=aceAdjustment v.before v.earnings x.priorNetCaliforniaIncrease ∧
 (v.accumulated:Int)=x.priorNetCaliforniaIncrease+v.current := by
 have l:=ace_floor (portionCA x x.beforeACEWorld x.beforeACEHere)
                   (portionCA x x.aceWorld x.aceHere) x.priorNetCaliforniaIncrease
 cases v;simp [separateACE,allocable,adjusted];grind

-- §23456(e). Election for residential rental property
-- under former §24349.5. The selected straight line method
-- ignores §24354.2, or starts with year-end 1989 AMT basis.
def recoveryOf (x : Nat × Bool) := aceDepreciation x.1 x.2
theorem asset_year (x : Nat × Bool) (v : Alt.Recovery) :
 some (recoveryOf x)=some v ↔ match v with
 | .normal => x.2=true ∨ x.1≤1980 ∨ 1990≤x.1
 | .entireLifeStraightLine => x.2=false ∧ 1981≤x.1 ∧ x.1≤1986
 | .year1989AMTBasisRemainingADS => x.2=false ∧ 1987≤x.1 ∧ x.1≤1989 := by
 cases v <;> simp [recoveryOf,aceDepreciation] <;> grind

inductive AMTReference
 | mining (expenseYear : Nat)
 | pollution (allowed24372_3 : Bool)
 | december1986 | january1987 | applies25108
 | lastSentence (taxYear : Nat)
 | specialAmount (sectionNumber : Nat) (creditUnion : Bool) (during regularDeduction : Nat)
 | exceptionForDividends56g4CiiToIv
 | development24364or24407 (expenseYear : Nat)
 | interest (chapterTwo : Bool) (regularTaxable aceBeforeThisCap : Nat)
 | deductedInterest (before after24344 after24425 : Nat)
 deriving Repr,ToJson,FromJson
inductive Modification
 | applies (yes : Bool)
 | amount (dollars : Nat)
 | stamp (yyyymmdd : Nat)
 deriving DecidableEq,Repr,ToJson
def adapt56 : AMTReference → Modification
 | .mining y => .applies (section56CA y false).1
 | .pollution p => .applies p
 | .december1986 => .stamp 19871231
 | .january1987 => .stamp 19880101
 | .applies25108 => .applies true
 | .lastSentence y => .applies (y≥1998)
 | .specialAmount n u y a => .amount (if specialACEDeduction2025 n (u && y≥1990) then a else 0)
 | .exceptionForDividends56g4CiiToIv => .applies false
 | .development24364or24407 y => .applies (y<1990)
 | .interest t a b => .amount (specialACEInterest t a b)
 | .deductedInterest a b c => .amount (min a (min b c))
theorem deviations_from_2015 (p : AMTReference) (v : Modification) :
 some (adapt56 p)=some v ↔ match p with
 | .mining y => v=.applies (y>1987)
 | .pollution b => v=.applies b
 | .december1986 => v=.stamp 19871231
 | .january1987 => v=.stamp 19880101
 | .applies25108 => v=.applies true
 | .lastSentence y => v=.applies (y>1997)
 | .specialAmount n u y a => v=.amount
   (if n∈[24402,24410,24411,25106] ∨ (u=true ∧ n=24405 ∧ y>1989) then a else 0)
 | .exceptionForDividends56g4CiiToIv => v=.applies false
 | .development24364or24407 y => v=.applies (y≤1989)
 | .interest t a b => v=.amount (if t then b else min b a)
 | .deductedInterest a b c => v=.amount (min (min a b) c) := by
 cases p <;> simp [adapt56,section56CA,specialACEDeduction2025,specialACEInterest] <;> grind
end TaxLaw.ProtectedLaw
