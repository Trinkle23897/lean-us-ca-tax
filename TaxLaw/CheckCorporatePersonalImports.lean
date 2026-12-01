import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.ApportionedUse

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- Only earlier transactions by the current individual enter the rolling
  30 calendar days. The distance is in calendar days, including same-day
  earlier items. It can include entries in December 2024. -/
structure ImportLot where
  fromRetailerInForeignCountry : Bool
  personallyHandCarriedFromThere : Bool
  sentOrShipped : Bool
  priceCents : Nat
  deriving Repr, ToJson, FromJson

def ImportLot.carried (p : ImportLot) :=
  !p.sentOrShipped && p.fromRetailerInForeignCountry && p.personallyHandCarriedFromThere

def ImportLot.Qualifies (p : ImportLot) :=
  p.fromRetailerInForeignCountry ∧ p.personallyHandCarriedFromThere ∧ ¬p.sentOrShipped
  deriving Decidable

theorem ImportLot.carried_only (p : ImportLot) : p.carried ↔ p.Qualifies := by
  simp [carried, Qualifies]
  grind

structure PersonalEntry where
  byIndividual : Bool
  earlierForSameTraveler : List (Nat × ImportLot)
  current : ImportLot
  deriving Repr, ToJson, FromJson

def recentLots (xs : List (Nat × ImportLot)) :=
  ((xs.filter (fun d => d.1 < 30 && d.2.carried)).map (fun d => d.2.priceCents)).sum

def withinWindow : List (Nat × ImportLot) → Nat
  | [] => 0
  | (days,p) :: rest => withinWindow rest + if p.Qualifies ∧ days ≤ 29 then p.priceCents else 0

theorem qualifying_window (xs : List (Nat × ImportLot)) : recentLots xs = withinWindow xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    rcases d with ⟨days,p⟩
    simp [recentLots,withinWindow,List.filter_cons,ImportLot.carried_only] at *
    grind

structure PersonalBase where
  exemptCents : Nat
  remainingCents : Nat
  deriving DecidableEq, Repr, ToJson

def importedAllowance (x : PersonalEntry) : PersonalBase :=
  let allowed := if x.byIndividual && x.current.carried then
    min (80000 - recentLots x.earlierForSameTraveler) x.current.priceCents else 0
  ⟨allowed, x.current.priceCents-allowed⟩

def EntryBase (x : PersonalEntry) (v : PersonalBase) :=
  let used := withinWindow x.earlierForSameTraveler
  v.exemptCents + v.remainingCents = x.current.priceCents ∧
   (((x.byIndividual ∧ x.current.Qualifies) ∧
     v.exemptCents + min 80000 used = min 80000 (used+x.current.priceCents)) ∨
    (¬(x.byIndividual ∧ x.current.Qualifies) ∧ v.exemptCents=0))

theorem first_eight_hundred (x : PersonalEntry) (v : PersonalBase) :
    some (importedAllowance x) = some v ↔ EntryBase x v := by
  cases v
  simp [EntryBase,importedAllowance,ImportLot.carried_only,qualifying_window]
  grind

def touristGoods (gap : Nat) : PersonalEntry :=
  ⟨true,[(gap,⟨true,true,false,70000⟩),(1,⟨true,false,true,20000⟩)],⟨true,true,false,80000⟩⟩
def foreignAllowance := established "境外购入" first_eight_hundred (touristGoods 29)

theorem window_renews :
    importedAllowance (touristGoods 29) = ⟨10000,70000⟩ ∧
    importedAllowance (touristGoods 30) = ⟨80000,0⟩ := by decide +kernel

def otherStateCredit := established "2025 年首次使用日、各笔缴税日和其中以早期租金计算的税额"
  GoodsLaw.payment_by_tax
  ⟨⟨2025,5,1⟩,⟨5600,1400,500,0⟩,[⟨⟨⟨2025,4,30⟩,false,true,7000⟩,1000⟩],true⟩
end TaxLaw.CheckCorporate
