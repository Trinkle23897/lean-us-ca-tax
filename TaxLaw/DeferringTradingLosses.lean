import TaxLaw.OffsettingPositions
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Straddle LossYear LossTerms lossYear appliesToStraddle identified ordinaryLoss asAdditions)
def weights (z : LossYear) :=
 let w:=z.positions.map (fun s=>s.valueWhenDetermined-s.valueWhenIdentified)
 if 0<w.sum then w else z.positions.map (·.fallbackWeight)
def supportedYear (z : LossYear) :=
 let rising:=0<(z.positions.map (fun p=>p.valueWhenDetermined-p.valueWhenIdentified)).sum
 z.verifiedSubjectLossOneOffsetGroupNotHedgeNoOtherOverrides && !z.positions.isEmpty &&
 (!identified z.id || rising || (z.fallbackReasonableConsistentVerified && 0<(weights z).sum))
def ResolvedLoss (z : LossYear) (a : LossTerms) :=
 let n:=z.totalLossIncludingUnidentifiedCarry
 supportedYear z ∧
 a=(if identified z.id then asAdditions n (weights z)
       else ordinaryLoss n (z.positions.map (·.unrealizedOnLastBusinessDayOrRealizedUnrecognized)).sum) ∧
  0<a.denominator ∧
  (a.availableNow+a.succeedingYearSubjectToSameLimit)*a.denominator+a.basisIncreaseNumerators.sum=a.denominator*n
theorem no_immediate_and_basis_deduction (z : LossYear) (a : LossTerms) :
 lossYear z=.ok a ↔ ResolvedLoss z a := by
 have h:=Disposition.allocation_balance z a
 have spec:lossYear z=.ok a ↔ supportedYear z ∧
   a=(if identified z.id then asAdditions z.totalLossIncludingUnidentifiedCarry (weights z)
        else ordinaryLoss z.totalLossIncludingUnidentifiedCarry (z.positions.map (·.unrealizedOnLastBusinessDayOrRealizedUnrecognized)).sum):=by
   clear h
   simp only [lossYear]
   split
   · change (Except.error _ : Except _ LossTerms)=.ok a ↔ _
     simp [supportedYear];grind
   · split
     · change Except.ok (ordinaryLoss ..)=(.ok a : Except String LossTerms) ↔ _
       simp [supportedYear];grind
     · split
       · change Except.ok (asAdditions ..)=(.ok a : Except String LossTerms) ↔ _
         simp [supportedYear,weights];grind
       · split
         · change (Except.error _ : Except _ LossTerms)=.ok a ↔ _
           simp [supportedYear,weights];grind
         · change Except.ok (asAdditions ..)=(.ok a : Except String LossTerms) ↔ _
           simp [supportedYear,weights];grind

 unfold ResolvedLoss;grind only

def affects (s : Straddle) :=
 present s.positions ∧ ¬s.hedging1256eAfterAffiliatedRule ∧ ¬s.coveredCallExclusionAppliesForLoss ∧
    (s.all1256 → identified s.year.id)
def lossAllowed (s : Straddle) :=
 if appliesToStraddle s then (lossYear s.year).toOption.map some else some none
theorem loss_after_exclusions (s : Straddle) (v : Option LossTerms) :
 lossAllowed s=some v ↔ (¬affects s ∧ v=none) ∨
   ∃ a, affects s ∧ v=some a ∧ ResolvedLoss s.year a := by
 have e:appliesToStraddle s ↔ affects s:=by
   simp [appliesToStraddle,affects,present];grind
 simp only [lossAllowed,←no_immediate_and_basis_deduction,←e]
 cases appliesToStraddle s <;> cases lossYear s.year <;> simp [Except.toOption] <;>grind

structure OpenPosition where
 heldYearEndAndWouldRecognizeLastBusinessDay : Option Nat
 realizedButUnrecognizedYearEnd : Nat
 notPartOfStraddle : Bool
 nonExcludedLossInYear : Bool
 identified : Bool
 section1221a1or2Or1256eHedge : Bool
 deriving Repr,ToJson,FromJson
-- Input amounts must not overlap. Report a gain even on a
-- position outside a straddle when required by §1092(a)(3)(C).
def gainsByYear (x : OpenPosition) :=
 let g:=x.heldYearEndAndWouldRecognizeLastBusinessDay.getD 0+x.realizedButUnrecognizedYearEnd
 (g,x.nonExcludedLossInYear && !x.identified && !x.section1221a1or2Or1256eHedge && 0<g)
theorem report_even_other_positions (x : OpenPosition) (v : Nat × Bool) :
 some (gainsByYear x)=some v ↔
 v.1=x.heldYearEndAndWouldRecognizeLastBusinessDay.getD 0+x.realizedButUnrecognizedYearEnd ∧
 (v.2=true ↔ v.1>0 ∧ x.nonExcludedLossInYear ∧ ¬x.identified ∧ ¬x.section1221a1or2Or1256eHedge) := by
 rcases v with ⟨n,r⟩;simp [gainsByYear];grind
def options (k : Nat) : Straddle := ⟨shortPut,false,false,false,Disposition.straddleExample k⟩
end TaxLaw.ReplacementLaw
