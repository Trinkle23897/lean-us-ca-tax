import TaxLaw.CouponProofs
import TaxLaw.BillAndNoteMaturity

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def separatedInvestment (q : Coupon.Case) : Option Coupon.Assigned :=
  match Coupon.determine q with | .split a => some a | _ => none

def strippedCouponRows (q : Coupon.Case) : TradeRows :=
  let result := Coupon.determine q
  let (day,disposed) := match q with
    | .lotValues p s => (p.date,s)
    | .period n .. => (n.bought,none)
    | _ => (Coupon.pub.bought,none)
  let (n,taxFree) := match q with
    | .period note exempt .. => (note,exempt)
    | _ => (Coupon.pub,false)
  let how := disposed.getD ⟨false,0,0,0,0,0,0⟩
  let packet := separatedInvestment q
  let p := packet.getD ⟨0,0,1,[]⟩
  let period := match result with | .period .. => true | _ => false
  let special := period && taxFree
  let sale := packet.isSome && disposed.isSome
  let soldExempt := sale && how.taxExempt1275a3
  let lot := Coupon.divide n taxFree
  let tuple := match result with
    | .definition stripped fresh => (stripped,fresh)
    | _ => (period || packet.isSome,period || (packet.isSome && !sale))
  let method := match result with | .ruling e => e | _ => Coupon.Extension.outside
  let dollars := fun b (amount : Nat) => ratioIf b amount 100
  let retained := p.allocations.filter (!·.lot.disposed)
  let allocations := p.allocations.map (fun line => ratioIf packet.isSome line.basisNum (p.denominator*100))
  let owned := match result with
    | .period _ _ w => [dollars true w.allocation.exemptCents,dollars true w.allocation.taxableCents,
                         dollars true w.closingBasis]
    | _ => []
  [[dateIf (period || packet.isSome) day,checkIf (result == .review) "Reconcile values or yield periods"] ++ owned,
   [dollars period n.dueCents] ++ retained.map (fun p => dollars true p.lot.payoff),
   [dollars period n.purchasedCents] ++ allocations,
   [dollars packet.isSome p.denominator],
   [dateIf sale day],[dollars sale p.income],
   [dollars (sale && !soldExempt) (Coupon.couponIncome how)],
   [dollars sale (Coupon.discountIncome how)],[dollars sale (Coupon.increase how)],
   [dollars sale p.adjustedBasis] ++ allocations,
   [dateIf sale day,countIf sale retained.length] ++ retained.map
     (fun l => ratioIf sale (l.oidNum.getD 0) (100*p.denominator)),
   [traceIf sale "Successor with derived basis continues the deemed purchase"],
   [traceIf (special || soldExempt) "Exempt underlying obligation"],
   [dollars special (Coupon.total n)],[dollars special lot.exemptOID],
   [dollars special lot.taxableOID,dollars special lot.otherDiscount],
   [traceIf soldExempt "Exclude prior interest from stripping income"],
   [dollars soldExempt (Coupon.increase how)],[dollars soldExempt (Coupon.unpaid how)],
   [dollars soldExempt (Coupon.discountIncome how)],
   [dollars special lot.exemptOID],[dollars special n.dueCents],
   [dollars special (Coupon.hypothetical n),ratioIf special (Coupon.rate n) n.periodRateDenominator],
   [ratioIf special n.couponRate n.periodRateDenominator],
   [ratioIf special n.purchaseRate n.periodRateDenominator],
   [ratioIf (special && n.originalYieldElected.isSome) (Coupon.selectedOriginal n) n.periodRateDenominator],
   [traceIf tuple.1 "Separated interest and principal"],[traceIf tuple.1 "Evidence of indebtedness"],
   [traceIf tuple.1 "Coupon separated before interest payable"],
   [traceIf (tuple.1 && (!period || n.kind == .coupon)) "Detached coupon"],
   [dollars period n.dueCents],[traceIf tuple.1 "Interest right includes nonpaper rights"],
   [traceIf tuple.2 "Purchase with independent basis"],
   [traceIf (method == .referTo1286or305e) "Apply authorized look-through to debt or preferred stock"],
   [traceIf (method == .requireRegulatedIncome) "Prescribed income timing",
    traceIf (method == .useMarketDiscount) "Mortgage market-discount alternative",
    checkIf (method == .reviewExercise) "Verify actual exercise of delegated authority"]]

theorem stripper_income_and_retained_basis :
    (separatedInvestment (Coupon.pieces true)).map (fun v => (v.income,v.adjustedBasis)) =
      some (51,3231) ∧
    (separatedInvestment (Coupon.pieces false)).map (fun v => (v.income,v.adjustedBasis)) =
      some (176,3276) := by decide +kernel

inductive SeparatedInterest where
  | separateCoupon (facts : Coupon.Case)
  deriving Repr, ToJson, FromJson

def stripPurchasesPlan : SeparatedInterest → Plan TradeEffect
  | .separateCoupon x => ⟨"US:1286",strippedCouponRows x⟩

abbrev stripPurchasesRule := readPlan stripPurchasesPlan
theorem stripPurchases_cases (k : String) (x : SeparatedInterest) (v : Judgments TradeEffect) :
    resolve (stripPurchasesRule k) x = some v ↔ permits (stripPurchasesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
