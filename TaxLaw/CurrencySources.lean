import TaxLaw.AdjustedExpense
import TaxLaw.FunctionalCurrency
namespace TaxLaw.ReceiptsLaw
open Lean
open Overseas
-- Split mixed transactions at the allocable portion before testing
-- §988(e). Amounts are changes in exchange value, in cents.
structure ExchangeItem where
  individual : Bool
  nonfunctionalDisposition : Bool
  business162ExceptTravel : Bool
  production212ExceptTax : Bool
  is988 : Bool
  electiveContractCapitalAsset : Bool
  straddle1092cDisregard4 : Bool
  electedAndIdentifiedByCutoff : Bool
  regulationsForbid : Bool
  exchangeCents : Int
  deriving Repr,ToJson,FromJson
def personalItem (x : ExchangeItem) :=
   x.individual && !x.business162ExceptTravel && !x.production212ExceptTax
def measureFX (x : ExchangeItem) : FX :=
   let scope := if personalItem x then FXScope.individualPersonal x.nonfunctionalDisposition
     else FXScope.business x.is988 (x.electiveContractCapitalAsset &&
       x.electedAndIdentifiedByCutoff && !x.regulationsForbid) x.straddle1092cDisregard4
   convert ⟨scope,x.exchangeCents⟩
def Character988 (x : ExchangeItem) (v : FX) : Prop :=
   let personal := x.individual ∧ ¬x.business162ExceptTravel ∧ ¬x.production212ExceptTax
   let special := x.electiveContractCapitalAsset ∧ ¬x.regulationsForbid ∧
                  x.electedAndIdentifiedByCutoff ∧ ¬x.straddle1092cDisregard4
   (v.kind = .personalExclusion ↔ personal ∧ x.nonfunctionalDisposition ∧
       0 < x.exchangeCents ∧ x.exchangeCents ≤ 20000) ∧
   (v.kind = .ordinary ↔ ¬personal ∧ x.is988 ∧ ¬special) ∧
   (v.kind = .electedCapital ↔ ¬personal ∧ x.is988 ∧ special) ∧
   (if v.kind = .personalExclusion then v.otherCents = 0 else v.excludedCents = 0) ∧
   v.otherCents + v.excludedCents = x.exchangeCents
theorem every_cent (x : ExchangeItem) (v : FX) :
   some (measureFX x) = some v ↔ Character988 x v := by
   by_cases p : personalItem x <;>
    simp [measureFX, convert, p]
   all_goals
     simp only [personalItem, Bool.and_eq_true, Bool.not_eq_true'] at p
     rcases v with ⟨k,n,c⟩
     cases k <;> simp [Character988] <;> grind (splits := 18)
-- Apply (a)(3) without regard to (1)(B). Source outside this
-- paragraph, including California source, is a distinct inquiry.
inductive Residence where
  | person (usCitizenOrResidentAlien : Bool) (usTaxHome : Option Bool)
  | entityOrRegulatedPartner (usPerson : Bool)
  | booksUnit (usPrincipalPlace : Bool)
  deriving Repr,ToJson,FromJson
def here988 : Residence → Bool
  | .person us home => home.getD us
  | .entityOrRegulatedPartner us | .booksUnit us => us
structure WhereFX where
  item : ExchangeItem
  residence : Residence
  exceptionInRegulations : Bool
  deriving Repr,ToJson,FromJson
inductive Located where
  | outsideParagraph | us | foreign
  deriving Repr,DecidableEq,ToJson
def source988 (ca : Bool) (x : WhereFX) : Located :=
  if ca || x.exceptionInRegulations || personalItem x.item || !x.item.is988
  then .outsideParagraph else if here988 x.residence then .us else .foreign
theorem source_override (ca : Bool) (x : WhereFX) (v : Located) :
  some (source988 ca x) = some v ↔
   (v = .outsideParagraph ↔ ca ∨ x.exceptionInRegulations ∨ personalItem x.item ∨ ¬x.item.is988) ∧
   (v ≠ .outsideParagraph → (v = .us ↔ here988 x.residence)) := by
  cases v <;> simp [source988] <;> grind
structure HighRate where
  usOrRelated954AsModified : Bool
  nondollarForeignCorporateLoan : Bool
  votesOwnedDirectAndIndirectBp : Nat
  excessRateOverOriginalMidTermBp : Int
  regulationsExcepted : Bool
  markToMarketLoss : Nat
  interest : Nat
  deriving Repr,ToJson,FromJson
def mark904 (ca : Bool) (x : HighRate) : Bool × Nat :=
  if !ca && x.usOrRelated954AsModified && x.nondollarForeignCorporateLoan &&
    1000 ≤ x.votesOwnedDirectAndIndirectBp && 1000 ≤ x.excessRateOverOriginalMidTermBp &&
     !x.regulationsExcepted then (true,min x.interest x.markToMarketLoss) else (false,0)
theorem both_tens (ca : Bool) (x : HighRate) (v : Bool × Nat) :
  some (mark904 ca x) = some v ↔
   (v.1 = true ↔ ¬ca ∧ ¬x.regulationsExcepted ∧ x.usOrRelated954AsModified ∧
      x.nondollarForeignCorporateLoan ∧ x.votesOwnedDirectAndIndirectBp ≥ 1000 ∧
      x.excessRateOverOriginalMidTermBp ≥ 1000) ∧
   v.2 = (if v.1 then min x.interest x.markToMarketLoss else 0) := by
   cases v;simp [mark904];grind
def travel (c : Int) : ExchangeItem := ⟨true,true,false,false,true,false,false,false,false,c⟩
def abroad : WhereFX :=
  ⟨⟨true,false,false,true,true,true,false,true,false,650000⟩,.person true (some false),false⟩
def loan904 (bp : Nat) : HighRate := ⟨true,true,bp,1000,false,100,125⟩
end TaxLaw.ReceiptsLaw
