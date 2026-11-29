import TaxLaw.AccountMatchingOnReturns
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
inductive LossSide where
 | purchasedOrFullyTaxedExchange | optionToAcquire | contractToAcquire
 | shortSale | securitiesFuturesSell1234B | neither
 deriving DecidableEq,Repr,ToJson,FromJson
-- A sale of the security pairs with a purchase-side action; closing
-- a short or terminating a §1234B contract pairs with a sale,
-- another short, or another such contract. Cash settlement is neutral.
inductive Pairing where
 | long (event : LossSide)
 | shortOrFutures (substantiallyIdenticalSold : Bool) (event : LossSide)
 deriving Repr,ToJson,FromJson
def matchesSide : Pairing → Bool
 | .long v=>[.purchasedOrFullyTaxedExchange,.optionToAcquire,.contractToAcquire].contains v
 | .shortOrFutures sold k=>sold || k==.shortSale || k==.securitiesFuturesSell1234B
structure Match where
  lossDateUnderRules : Date
  otherAction : Date
  action : Pairing
  maySettleForCash : Bool
  lossStockSecuritiesOrPermittedContractAndSubstantialIdentity : Bool
  securitiesDealer : Bool
  lossInOrdinaryCourseOfDealerBusiness : Bool
  centsLostPerUnit : Nat
  uniformUnitsClosed : Nat
  unusedReplacementUnits : Nat
  taxableAcquisitionRuleAppliesNewCost : Option Nat
 deriving Repr,ToJson,FromJson
def washFacts (p : Match) : Assets.Wash :=
 let sign:=match p.action with
   | .long _=>.longLoss (matchesSide p.action)
   | .shortOrFutures ..=>.shortLoss (matchesSide p.action)
 ⟨p.lossDateUnderRules,p.otherAction,sign,p.lossStockSecuritiesOrPermittedContractAndSubstantialIdentity,
  p.securitiesDealer && p.lossInOrdinaryCourseOfDealerBusiness,p.centsLostPerUnit,p.uniformUnitsClosed,
  p.unusedReplacementUnits,p.taxableAcquisitionRuleAppliesNewCost.getD 0,p.taxableAcquisitionRuleAppliesNewCost.isSome⟩
abbrev ShareDenial := Nat × Nat × Option Nat × String
def limited (p : Match) : Option (Option ShareDenial) :=
 let w:=washFacts p
 if w.closed.valid && w.otherDate.valid then
   some (if Assets.washMatches w && !w.dealerOrdinary then some (Assets.washTerms w) else none)
 else none
def AvoidsDoubleLoss (p : Match) :=
 matchesSide p.action ∧ p.lossStockSecuritiesOrPermittedContractAndSubstantialIdentity ∧
  Trade.inWindow p.lossDateUnderRules p.otherAction ∧ 0<p.centsLostPerUnit ∧ 0<p.uniformUnitsClosed ∧
  0<p.unusedReplacementUnits ∧ ¬(p.securitiesDealer ∧ p.lossInOrdinaryCourseOfDealerBusiness)
theorem when_denied (p : Match) (v : Option ShareDenial) :
 limited p=some v ↔ p.lossDateUnderRules.valid ∧ p.otherAction.valid ∧
 (v.isSome ↔ AvoidsDoubleLoss p) ∧
 (∀ n d b f,v=some (n,d,b,f) → n=min p.uniformUnitsClosed p.unusedReplacementUnits ∧
    d=n*p.centsLostPerUnit ∧ b=p.taxableAcquisitionRuleAppliesNewCost.map (·+p.centsLostPerUnit) ∧
    f=if p.unusedReplacementUnits<p.uniformUnitsClosed then "match disposed units" else "match replacement units") := by
 have win:(Assets.washMatches (washFacts p) && !(washFacts p).dealerOrdinary)=true ↔ AvoidsDoubleLoss p:=by
   cases t:p.action <;>simp [AvoidsDoubleLoss,Assets.washMatches,washFacts,t] <;>grind
 let g:Bool:=Assets.washMatches (washFacts p) && !(washFacts p).dealerOrdinary
 change g=true ↔ _ at win
 rw [←win]
 change (if p.lossDateUnderRules.valid && p.otherAction.valid then
    some (if g then some (Assets.washTerms (washFacts p)) else none) else none)=some v ↔ _
 clear_value g
 cases v with
 | none=>simp;grind
 | some w=>rcases w with ⟨n,d,b,f⟩
           cases h:p.taxableAcquisitionRuleAppliesNewCost <;>
             simp [washFacts,Assets.washTerms,h] <;>grind
theorem settlement_does_not_bypass (p : Match) :
 limited p=limited {p with maySettleForCash:= !p.maySettleForCash} := rfl
def futures : Match :=
 ⟨⟨2025,12,9⟩,⟨2026,1,8⟩,.shortOrFutures false .securitiesFuturesSell1234B,true,true,true,false,1255,80,40,none⟩
end TaxLaw.ReplacementLaw
