import TaxLaw.MultipleIntangibles
namespace TaxLaw.AssetCharacterLaw
open Lean
deriving instance Repr,ToJson for Assets.Amortization
def localChange (x : Nat × String) := Assets.depreciation x.1 x.2
theorem omit_or_add (x : Nat × String) (v : Assets.Amortization) :
some (localChange x)=some v ↔ v =
  (if (x.1<19830101 ∧ (x.2="former17226" ∨ x.2="former17227")) ∨
      (19830101≤x.1 ∧ (x.2="17251" ∨ x.2="IRC188")) then .removeAdjustment
   else if (x.1<19830101 ∧ (x.2="former17211.7" ∨ x.2="former17228.5")) ∨
      (19830101≤x.1 ∧ x.2="IRC167k") then .additional else .unchanged) := by
 by_cases h:x.1<19830101
 · have n:¬19830101≤x.1:=by omega
   simp [localChange,Assets.depreciation,h,n]
   exact eq_comm
 · have n:19830101≤x.1:=by omega
   simp [localChange,Assets.depreciation,h,n]
   exact eq_comm

def replacementDate (x : Nat) := Assets.replacementDate x
theorem five_dates (x v : Nat) :
 some (replacementDate x)=some v ↔
   (x=19690724 ∨ x=19691231 → v=19701231) ∧ (x=19700101→v=19710101) ∧
   (x=19751231→v=19761231) ∧ (x=19760101→v=19770101) ∧
   (x≠19690724 ∧ x≠19691231 ∧ x≠19700101 ∧ x≠19751231 ∧ x≠19760101→v=x) := by
 simp only [replacementDate,Assets.replacementDate,Option.some.injEq]; split <;>grind

inductive Era where | first | intermediate | last
 deriving DecidableEq, Repr, FromJson, ToJson
def shift (ca : Bool) (n : Nat) := if ca then replacementDate n else n
def era (ca : Bool) (stamp : Nat) :=
 if stamp < shift ca 19700101 then Era.first else if stamp<shift ca 19760101 then .intermediate else .last

structure Housing where
 attributedStamp : Nat
 fullMonths : Nat
 fullMonthsAfterService : Nat
 qualifyingMortgageAndRestrictions : Bool
 contractBindingFrom : Option Nat
 qualifies167kRehabilitation : Bool
 b4Adjustment : Bool
 residentialRental : Bool
 individualEligibleDwelling : Bool
 eligibleUnitsAverage : Nat
 residentialUnits : Nat
 loanUnderHousingActTitleV : Bool
 deriving Repr,ToJson,FromJson

def many (h : Housing) :=
 h.residentialUnits>0 && 100*h.eligibleUnitsAverage≥85*h.residentialUnits
def shortBase (ca : Bool) (h : Housing) :=
 era ca h.attributedStamp == .first ||
  (era ca h.attributedStamp == .intermediate && !h.b4Adjustment &&
     (h.qualifyingMortgageAndRestrictions || h.contractBindingFrom.any (· ≤ shift ca 19690724)))
def longBase (ca : Bool) (h : Housing) :=
 !h.b4Adjustment && (
    (era ca h.attributedStamp == .intermediate && h.residentialRental) ||
    (era ca h.attributedStamp == .last && (h.qualifyingMortgageAndRestrictions ||
       h.individualEligibleDwelling || many h || h.loanUnderHousingActTitleV)))

/-- One separated element and period in a 2025 disposition. The
    §167(k) limb is applied separately to rehabilitation expenditure. -/
def rate (ca : Bool) (h : Housing) : Option Nat :=
 if h.eligibleUnitsAverage>h.residentialUnits then none
 else if shortBase ca h then some (100-(h.fullMonths-20))
 else if h.qualifies167kRehabilitation then some (100-(h.fullMonthsAfterService-100))
 else if longBase ca h then some (100-(h.fullMonths-100))
 else some 100

theorem full_months (ca : Bool) (q : Housing) (v : Nat) :
 rate ca q=some v ↔ q.eligibleUnitsAverage≤q.residentialUnits ∧ v≤100 ∧
    (shortBase ca q → v=min 100 (120-q.fullMonths)) ∧
    (¬shortBase ca q →
       (q.qualifies167kRehabilitation → v=min 100 (200-q.fullMonthsAfterService)) ∧
       (¬q.qualifies167kRehabilitation → v=(if longBase ca q then min 100 (200-q.fullMonths) else 100))) := by
 unfold rate;grind

def housing (n : Nat) : Housing := ⟨20150202,129,110,false,none,false,false,true,false,n,100,false⟩
def rental1976 : Housing := {housing 0 with attributedStamp:=19760504,fullMonths:=592}
end TaxLaw.AssetCharacterLaw
