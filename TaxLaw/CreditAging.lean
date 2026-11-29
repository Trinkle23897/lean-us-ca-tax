import TaxLaw.AccruedForeignTax
import TaxLaw.MinimumForeign
namespace TaxLaw.International
open Lean SourceReading Markets

-- §904(c). One category and tax system. "Old" is net after
-- redetermination/absorption, ordered 2015, ..., 2024.
inductive CreditCategory where
  | passive | general | branch | section951A | treaty | separateLumpSum | otherSeparate
  deriving DecidableEq, Repr, ToJson, FromJson
structure HistoryFTC where
  old : List Nat
  remainingCapacity2024 : Nat
  deriving Repr, ToJson, FromJson
def validFor (y : HistoryFTC) (type : CreditCategory) :=
  y.old.length == 10 &&
  (type != .section951A || (y.old.sum == 0 && y.remainingCapacity2024 == 0))
structure Capacity where
  category : CreditCategory
  otherwiseAvailableNow : Nat
  foreignNet : Int
  globalTaxable : Nat
  preCreditTax : Nat
  ledger : HistoryFTC
  deriving Repr, ToJson, FromJson
def limitation (q : Capacity) :=
  Foreign.basketCredit q.preCreditTax ⟨.general,q.preCreditTax,q.foreignNet,q.globalTaxable⟩
structure CreditYear where
  simpleLimit : Nat
  usedCurrent : Nat
  usedCarried : Nat
  carryBack : Nat
  expires : Nat
  oldestToLatestNext : List Nat
  deriving Repr, DecidableEq, ToJson
def agedFTC (x : Capacity) : CreditYear :=
  let cap := limitation x
  let v := min cap x.otherwiseAvailableNow
  let carry := x.otherwiseAvailableNow-v
  if x.category == .section951A then ⟨cap,v,0,0,carry,[]⟩ else
    let before := x.ledger
    let back := min before.remainingCapacity2024 carry
    let used := min before.old.sum (cap-v)
    let after := Alt.consume used before.old
    ⟨cap,v,used,back,after.headD 0,after.drop 1 ++ [carry-back]⟩
def ordinaryLimits : Article "US:904" :=
  ⟨direct (fun p => validFor p.ledger p.category) agedFTC⟩
theorem taxes_preserved (p : Capacity) (good : validFor p.ledger p.category) :
    let y := agedFTC p
    y.usedCurrent+y.usedCarried+y.expires+y.carryBack+y.oldestToLatestNext.sum =
      p.ledger.old.sum+p.otherwiseAvailableNow := by
  have splitOff (xs : List Nat) : xs.headD 0 + (xs.drop 1).sum = xs.sum := by cases xs <;> simp
  by_cases h : p.category = .section951A
  · simp [validFor,h] at good
    simp [agedFTC,h]; omega
  · let used := min p.ledger.old.sum (limitation p - min (limitation p) p.otherwiseAvailableNow)
    have e := splitOff (Alt.consume used p.ledger.old)
    simp only [Alt.total_left,used] at e
    simp only [agedFTC,beq_iff_eq,h,↓reduceIte,List.sum_append,List.sum_singleton]
    omega
theorem no_overuse (p : Capacity) :
    (agedFTC p).usedCarried+(agedFTC p).usedCurrent ≤ p.preCreditTax := by
  have h : limitation p ≤ p.preCreditTax := (Foreign.tax_and_source_caps p.preCreditTax _).1
  unfold agedFTC; dsimp; split <;> simp <;> omega

-- §906 denominator and capacity contain only effectively connected
-- items. Do not net this credit against §§871(a),881 or 884.
def nonresidentCredit : Article "US:906" :=
  ⟨direct (fun v : Bool × Capacity × Nat => v.1 && validFor v.2.1.ledger v.2.1.category)
      (fun (_,onlyECI,domesticSourceTaxSolelyByStatus) =>
        agedFTC {onlyECI with
          otherwiseAvailableNow := onlyECI.otherwiseAvailableNow-domesticSourceTaxSolelyByStatus})⟩
def oilCap (p : Capacity) (combinedOil : Nat) (company : Bool) :=
  if company then scaled combinedOil 21 100 else
    scaled combinedOil p.preCreditTax p.globalTaxable
def oilAndGas : Article "US:907" :=
  ⟨direct (fun p : Capacity × Nat × Bool => p.2.2 || p.1.globalTaxable != 0)
    (fun x => let q := min x.1.otherwiseAvailableNow (oilCap x.1 x.2.1 x.2.2)
      (q,x.1.otherwiseAvailableNow-q))⟩
end TaxLaw.International
