import TaxLaw.StockReading
import TaxLaw.ReadingGroup
import TaxLaw.TransferRights
namespace TaxLaw.StockExclusionLaw
open Lean
open California (Date)
open QSBS (Stock)

/-- A series of group valuations under §1202(d), after eliminating
    intercompany duplication and identifying each predecessor. The
    contribution substitution changes the *starting* basis. Subsequent
    basis adjustments must be computed from the substituted amount. -/
inductive Property where
 | cash (value : Nat)
 | other (basis : Nat)
 | contributionOrLinkedBasis (actualBasis fmvAtContribution : Nat) (changeUsingFMV : Int)
 deriving Repr,ToJson,FromJson
def countAs : Property → Int
 | .cash n | .other n => n
 | .contributionOrLinkedBasis _ v k => v+k
def group (a : List (List Property)) := (a.flatten.map countAs).sum
def valuation (a : List (List Property)) :=
 if !a.isEmpty && a.flatten.all (fun x=>0≤countAs x) then some (group a).toNat else none
theorem gross_measures (a : List (List Property)) (n : Nat) :
 valuation a=some n ↔ a≠[] ∧ (∀ x∈a.flatten,0≤countAs x) ∧ n=(group a).toNat := by
 simp [valuation];grind
theorem substitution (a b v : Nat) (d : Int) :
 countAs (.contributionOrLinkedBasis a v d) = countAs (.contributionOrLinkedBasis b v d) := rfl

/-- Only the ownership comparison, after the appropriate attribution
    rules. §1563(a)(1) also requires a qualifying chain. -/
def voting (x : Markets.Fraction × Markets.Fraction) :=
 if x.1.valid && x.2.valid then some (x.1.majority||x.2.majority) else none
theorem greater_half (x : Markets.Fraction × Markets.Fraction) (v : Bool) :
 voting x=some v ↔ x.1.valid ∧ x.2.valid ∧
 (v=true ↔ x.1.total < 2*x.1.owned ∨ x.2.total < 2*x.2.owned) := by
 cases v <;>simp [voting,Markets.Fraction.majority] <;>grind

def directConsideration (s : Stock) :=
 s.acquisition == .money || s.acquisition == .nonStockProperty || s.acquisition == .services
def sizeLimit (modern : Bool) (d : Date) :=
 if modern then QSBS.assetsLimit d else 50000000
def issuer (modern : Bool) (s : Stock) :=
 s.issued.stamp>19930810 && s.atIssue == .domesticC && s.reportingAgreement &&
    directConsideration s && s.groupMaximumBefore≤sizeLimit modern s.issued &&
    s.groupImmediatelyAfter≤sizeLimit modern s.issued
def issueWindow (s : Stock) := s.issued.valid && s.issued.year≤2026
def issued (modern : Bool) (s : Stock) :=
 if issueWindow s then some (issuer modern s) else none
theorem ceiling_in_effect (m : Bool) (s : Stock) (v : Bool) :
 issued m s=some v ↔ issueWindow s ∧
 (v=true ↔ s.issued.stamp>19930810 ∧ s.atIssue=.domesticC ∧ s.reportingAgreement ∧
    directConsideration s ∧ max s.groupMaximumBefore s.groupImmediatelyAfter≤sizeLimit m s.issued) := by
 cases v <;>simp [issued,issuer] <;>grind
theorem previous_calculator (s : Stock) : issuer true s=QSBS.issueTest s := rfl

def sizeDifference (s : Stock) :=
 s.issued.stamp>20250704 ∧ s.atIssue=.domesticC ∧ s.reportingAgreement ∧ directConsideration s ∧
  50000000 < max s.groupMaximumBefore s.groupImmediatelyAfter ∧
  max s.groupMaximumBefore s.groupImmediatelyAfter ≤ 75000000
theorem change_at_issuance (s : Stock) :
 issued true s≠issued false s ↔ issueWindow s ∧ sizeDifference s := by
 simp only [issued,issuer,sizeLimit,QSBS.assetsLimit,sizeDifference]
 by_cases h:issueWindow s <;>by_cases d:s.issued.stamp≤20250704 <;>
   simp [h,d] <;>grind

def afterRaise (day : Nat) : Stock :=
 {Cases.startup ⟨2025,7,day⟩ with
   issueBasisForLimit:=180000,groupMaximumBefore:=59820000,
   groupImmediatelyAfter:=60000000,openingValueBeforeRedemptions:=57500000}
def atValue : List (List Property) := [[.other 20000000,.cash 180000],[.contributionOrLinkedBasis 40000 40000000 (-180000)]]
theorem across_fourth :
 valuation atValue=some 60000000 ∧ issued true (afterRaise 4)=some false ∧
 issued true (afterRaise 5)=some true ∧ issued false (afterRaise 5)=some false := by decide +kernel
end TaxLaw.StockExclusionLaw
