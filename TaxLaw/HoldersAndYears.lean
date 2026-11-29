import TaxLaw.DamageRules
namespace TaxLaw.DamageLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
def casualtyCodes : List Code := [.losses,.charge,.exceptCA,.wagerCA,.holder,.debentures,.subscribers,.banks,.charter,.financialCA,.priorLoans,.reserves,.committeesCA,.committees,.governorPI,.governorCo,.rebuild,.deferrals,.regular]
def Caps2025 (x : Wagers) :=
 Gives .losses (.applyGaming 2025) (.applyGaming .tcja) ∧
 Gives .beforeWagers (.gaming x) (.gaming (capGame .tcja x)) ∧
 Gives .wagerCA (.gaming x) (.gaming (capGame .pre2018 x)) ∧
 Gives .stateWagers (.gaming x) (.gaming (capGame .pre2018 x)) ∧
 Gives .losses (.applyGaming 2026) (.applyGaming .newRule) ∧
 Gives .losses (.gaming x) (.gaming (capGame .newRule x))
theorem differentYears (x : Wagers) : Caps2025 x := by
 unfold Caps2025
 repeat' first | apply And.intro | rw [entered];rfl
def TaxCharacter (x : OriginalLoss) (v : SplitLoss) (term : Bool) :=
 Gives .subscribers (.shares x) (.shares v) ∧ ShareTreatment x v ∧
 (line term v).net=-(lossOnLot x:Int) ∧
 (line term v).ordinary=-(v.tradeFor172:Int)
theorem full_stock_loss (x : OriginalLoss) (v : SplitLoss) (term : Bool) (h : assigned x=some v) :
 TaxCharacter x v term := by
 have t:=(trade_ceiling _ _).mp h
 have ⟨_,_,_,f,_,_,_,e,_⟩:=t
 refine ⟨(entered _ _ _).mpr (liftRule _ h),t,?_,rfl⟩
 cases term <;>simp [line,Markets.Entry.net,Markets.categorized] <;>omega
def stockDate (x : Subscriber) :=
 if x.actualSale.isSome then none else some (forSubscriber x).disposed
def StockClaims (x : Subscriber) (v : OwnerStock) :=
 MatchesStock x v ∧
 Gives .losses (.worthless (heldStock x)) (.worthless (stockDate x)) ∧
 RealLaw.Gives .holding (.duration (forSubscriber x)) (.duration v.longCapital) ∧
 RealLaw.Gives .personalCharacter (.duration (forSubscriber x)) (.duration v.longCapital) ∧
 TaxCharacter x.subscriberAllocation v.federal v.longCapital ∧
 TaxCharacter (forState x) v.state v.longCapital
theorem originalWhenHeld (x : Subscriber) (v : OwnerStock) (h : subscribe x=.ok v) : StockClaims x v:=by
 have a:=result_by_holder x v h
 have ⟨j,p,u,r,_⟩:=a
 have g:=loss_date x j
 have when:Disaster.deemedCapitalSale (heldStock x)=stockDate x:=by
    rcases g with g|g <;>simp [stockDate,g.1,g.2]
 exact ⟨a,(entered _ _ _).mpr (liftRule _ (congrArg some when)),
    (RealLaw.entered _ _ _).mpr (RealLaw.liftRule _ r),
    (RealLaw.entered _ _ _).mpr (RealLaw.liftRule _ r),
    full_stock_loss _ _ _ p,full_stock_loss _ _ _ u⟩
end TaxLaw.DamageLaw
