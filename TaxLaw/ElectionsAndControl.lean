import TaxLaw.DistributeManyAssets
namespace TaxLaw.PropertyPartnerLaw
open Lean
open California (Date)
structure Standing where
 firstCoveredTaxYear : Option Nat
 firstYearOfAuthorizedRevocation : Option Nat
 transactionYear : Nat
 deriving Repr,FromJson,ToJson

def authorized (q : Standing) :=
 q.firstCoveredTaxYear.any (· ≤ q.transactionYear) &&
 !q.firstYearOfAuthorizedRevocation.any (· ≤ q.transactionYear)

/-- One valid §754 election. Optional adjustments begin together for
    distributions and transfers; mandatory tests still run separately. -/
def election (q : Standing) :=
 if q.firstYearOfAuthorizedRevocation.any (fun r=> !(q.firstCoveredTaxYear.any (· ≤ r))) then none
 else some (authorized q,authorized q)

theorem per_year (q : Standing) (v : Bool × Bool) :
 election q=some v ↔
  (∀ r∈q.firstYearOfAuthorizedRevocation,∃ s∈q.firstCoveredTaxYear,s≤r) ∧
   v.1=v.2 ∧ (v.1=true ↔ (∃ s∈q.firstCoveredTaxYear,s≤q.transactionYear) ∧
        ∀ r∈q.firstYearOfAuthorizedRevocation,q.transactionYear<r) := by
 rcases v with ⟨a,b⟩; rcases q with ⟨x,y,z⟩
 cases x <;> cases y <;>simp [election,authorized] <;>grind

structure Choice where
 transfer : Date
 distribution : Date
 noncashForTransferredInterest : Bool
 no754AtTransfer : Bool
 adjustedWithoutChoice : Nat
 asIf743AtTransfer : Nat
 marketNoncashAtTransfer : Nat
 basisNoncashAtTransfer : Nat
 lossOfNondepreciableToDepreciable : Bool
 validChoice : Bool
 deriving Repr,FromJson,ToJson
def allowed (x : Choice) := x.transfer.valid && x.distribution.valid &&
    (ISO.afterMonths x.transfer 24).valid && x.distribution.stamp≥x.transfer.stamp
def overrideDue (x : Choice) :=
  10*x.marketNoncashAtTransfer>11*x.basisNoncashAtTransfer &&
    x.lossOfNondepreciableToDepreciable && x.adjustedWithoutChoice != x.asIf743AtTransfer
def choose (x : Choice) : Option (Bool × Bool × Nat) :=
 let p := x.noncashForTransferredInterest && x.no754AtTransfer
 let need := p && overrideDue x
 let may := p && !need && x.distribution.stamp≤(ISO.afterMonths x.transfer 24).stamp
 if allowed x then
    some (need,may,if need || (may && x.validChoice) then x.asIf743AtTransfer else x.adjustedWithoutChoice)
 else none
theorem beyond_two (x : Choice) (v : Bool × Bool × Nat) :
 choose x=some v ↔ allowed x ∧
  (v.1=true ↔ x.noncashForTransferredInterest ∧ x.no754AtTransfer ∧ overrideDue x) ∧
  (v.2.1=true ↔ x.noncashForTransferredInterest ∧ x.no754AtTransfer ∧ ¬v.1 ∧
        x.distribution.stamp≤(ISO.afterMonths x.transfer 24).stamp) ∧
  v.2.2 = (if v.1 || (v.2.1 && x.validChoice) then x.asIf743AtTransfer else x.adjustedWithoutChoice) := by
 rcases v with ⟨a,b,c⟩
 simp [choose];grind

def afterTwoYears (one : Nat) : Choice :=
 ⟨⟨2022,5,9⟩,⟨2025,5,10⟩,true,true,3500,4000,110000+one,100000,true,false⟩

/-- One control event. §1504(a)(2) and tracing including (f)(6)
    are resolved beforehand. For late control the cap uses basis then. -/
structure CorporateRecipient where
 directOrTracedDistribution : Bool
 immediateControl : Bool
 obtainsControlLater : Bool
 provedNoPlan : Bool
 firmStockBefore : Nat
 partnerStockAfter : Nat
 stockAtControl : Nat
 propertyAtControl : Nat
 moneyAtControl : Nat
 deriving Repr,FromJson,ToJson
def triggering (q : CorporateRecipient) :=
 q.directOrTracedDistribution && (q.immediateControl || (q.obtainsControlLater && !q.provedNoPlan))
def possibleReduction (q : CorporateRecipient) :=
 if triggering q then min (q.firmStockBefore-q.partnerStockAfter)
   (q.propertyAtControl+q.moneyAtControl-q.stockAtControl) else 0
def control (q : CorporateRecipient) :=
 let n := possibleReduction q
 let g := n-q.propertyAtControl
 (min n q.propertyAtControl,g,q.stockAtControl+g)

theorem cap_then_recognize (q : CorporateRecipient) (v : Nat × Nat × Nat) :
 some (control q)=some v ↔
   v.1≤q.propertyAtControl ∧ (v.1=q.propertyAtControl ∨ v.2.1=0) ∧
   v.1+v.2.1=possibleReduction q ∧ v.2.2=q.stockAtControl+v.2.1 := by
 rcases v with ⟨_,_,_⟩;simp [control];omega

def latePlan : CorporateRecipient := ⟨true,false,true,false,100,30,30,15,60⟩
end TaxLaw.PropertyPartnerLaw
