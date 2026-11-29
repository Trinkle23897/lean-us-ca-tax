import TaxLaw.StateImposed
namespace TaxLaw.Assess
open Lean
open TaxCode.Individual (Filing)
open Taxable (StateQuery StateReply)
deriving instance Repr,ToJson,FromJson for Taxable.Minor,Taxable.DualSource,Taxable.FamilyTax,Taxable.Election,StateQuery
deriving instance Repr,ToJson for Taxable.ParentAmounts,StateReply
-- Use the prescribed return's precision. The rate numerator uses
-- all-resident history, the second column uses California history.
def residentRate (f : Filing) (i : Nat) :=
  California.schedule (PriceIndex.stateBands f) (California.taxInput i)
def rateNR (f : Filing) (world assigned : Nat) :=
  if world = 0 then 0 else
    California.portion assigned (California.nearest (10000*residentRate f world) world)
def ratesBase (head : Bool) := if head then [7300,17300,22300,27600,32600] else [3650,8650,13650,18950,23950]
def shift (year : Nat) := if 2009 ≤ year ∧ year < 2011 then 25 else 0
def eligibleParent (e : Taxable.Election) :=
   Taxable.minor e.child ∧ e.onlyInterestDividendsIncludingAlaska ∧
     ¬e.estimateInChildNameOr3406 ∧ e.properParentElects ∧ 1350 < e.gross ∧ e.gross < 13500
instance (q : Taxable.Election) : Decidable (eligibleParent q) := inferInstanceAs (Decidable (_ ∧ _))
def StateTerms (q : StateQuery) (a : StateReply) : Prop :=
   match q with
   | .individual f total none => a = .regularDollars (residentRate f total)
   | .individual f total (some n) => (0 < total ∨ n = 0) ∧ a = .regularDollars (rateNR f total n)
   | .trustEstateCommonFund t => a = .regularDollars (California.schedule (PriceIndex.stateBands .single) t)
   | .family t => a = .regularDollars (Taxable.allocation t) ∧ t.childTax ≤ Taxable.allocation t
   | .elect e => a = .parent (if eligibleParent e then
           some ⟨e.gross-2700,min 1350 (e.gross-1350),e.interestPreference57a5,true⟩ else none)
   | .apportion s => a = .bases s.worldWithAllResidentHistory
       (s.currentResidentInterval + s.currentSourcedNonresidentInterval + s.sourcedDeferredAndSuspendedNonresidentHistory)
       (s.residentIntervalNOL + s.nonresidentSourceNOL)
   | .printedBase h y => a = .baseAndMarginalsBeforeIndexAndConstitution (ratesBase h)
       ([100,200,400,600,800,930].map fun k => k + shift y) false
   | .recompute bp xs => bp ≥ -10000 ∧
       a = .dirByAugust1AndFTBReindexesFrom1988 (xs.map fun (k : Nat) => (California.nearest ((k:Int)*(10000+bp)) 10000).toNat)

def rateDecision (q : StateQuery) :=
  match q with
  | .individual _ i (some y) => if 0 < i ∨ y = 0 then some (Taxable.inCalifornia q) else none
  | .recompute bp _ => if bp < -10000 then none else some (Taxable.inCalifornia q)
  | _ => some (Taxable.inCalifornia q)
theorem rate_by_income (f : Filing) (i j : Nat) :
     Taxable.caRateAmount (California.regularTax f i) i j = rateNR f i j := by
  simp only [rateNR,residentRate,PriceIndex.reaches540,Taxable.caRateAmount]
  by_cases h : i = 0
  · simp [h,California.portion,California.nearest]
  · simp [h,Int.mul_comm]
theorem ruling_by_branch (q : StateQuery) (r : StateReply) :
    rateDecision q = some r ↔ StateTerms q r := by
  cases q with
  | individual f i c => cases c <;>
      simp [StateTerms,rateDecision,Taxable.inCalifornia,rate_by_income,residentRate,PriceIndex.reaches540,eq_comm]
  | family t => simp [StateTerms,rateDecision,Taxable.inCalifornia,(Taxable.child_and_parent t).1,eq_comm]
  | elect t => simp [StateTerms,rateDecision,Taxable.inCalifornia,Taxable.elect,eligibleParent,and_assoc]; exact eq_comm
  | printedBase h y =>
     have e : (if y == 2009 || y == 2010 then 25 else 0) = shift y := by unfold shift;grind
     simp only [StateTerms,rateDecision,Taxable.inCalifornia,ratesBase,Option.some.injEq,e];exact eq_comm
  | apportion q => simp [StateTerms,rateDecision,Taxable.inCalifornia,Taxable.columnsCA,eq_comm]
  | trustEstateCommonFund t => simp [StateTerms,rateDecision,Taxable.inCalifornia,PriceIndex.print_schedule,eq_comm]
  | recompute b k =>
     unfold rateDecision StateTerms;dsimp
     split <;> simp [Taxable.inCalifornia,Definitions.indexCA,California.nearest,eq_comm] <;> grind
end TaxLaw.Assess
