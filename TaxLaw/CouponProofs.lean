import TaxLaw.CouponCode
namespace TaxLaw.Coupon
open Lean
open California (Date)

-- IRS Publication 1212 (2025), Example 10. All amounts in cents.
def pub : Note :=
  ⟨.principal,⟨2025,1,1⟩,⟨2027,1,1⟩,4,6,7921,10000,6,5,none,100,false,true⟩

def published (q : Note := pub) : Case := .period q true q.bought (day q 1)

set_option maxRecDepth 10000 in
theorem example10 :
    determine (published pub) =
      .period ⟨2025,1,1⟩ ⟨1773,306,0,some 8227⟩ ⟨⟨2025,1,1⟩,⟨2025,7,1⟩,⟨411,64,0⟩,7921,8396⟩ :=
  by decide +kernel

-- At one full year, the $100 note's threshold is exactly 25 cents.
def penny (disc : Nat) : Case :=
  .period {pub with kind := .coupon, periods := 1, monthsPerPeriod := 12,
                    due := ⟨2026,1,1⟩,purchasedCents := 10000-disc,
                    periodRateDenominator := 10000-disc,
                    purchaseRate := disc, couponRate := 10}
     true ⟨2025,1,1⟩ ⟨2026,1,1⟩

def pieces (us : Bool) : Case :=
  let ps := [Lot.mk 1 .principal 3000 2500 false,
             Lot.mk 2 .coupon 1000 500 true,
             Lot.mk 3 .coupon 1200 600 false]
  let pos : Position := ⟨⟨2025,3,1⟩,3100,ps,true⟩
  .lotValues pos (some ⟨us,200,75,160,80,95,44⟩)

def plain (r : Interpretation) (stripped : Bool) : StateQuestion :=
  ⟨.subdivision .california,stripped,true,true,false,if stripped then 0 else 10000,
      r,if stripped then some pub else none⟩

def investor (ca : Bool) (r : Interpretation) : Investor :=
  let q := {pub with dueCents := 100000000}
  let issuer : Issuer := .subdivision (if ca then .california else .otherState)
  let source := {Alt.airport 2024 ca with
      uses := Alt.selectExample false, purpose := .unqualified, interest := 0, strips := true}
  ⟨{q with purchasedCents := present q 6},issuer,source,r,!ca,true,120000⟩

theorem issuer_screen :
    (answer (plain .formerTextConfirmed false)).plainExemptCents = some 10000 ∧
    (answer (plain .currentNumberConfirmed true)).splitDiscount = none ∧
    (answer (plain .unresolved true)).splitDiscount = none ∧
    (answer (plain .formerTextConfirmed true)).splitDiscount = some ⟨1773,306,0,some 8227⟩ :=
  by decide +kernel
end TaxLaw.Coupon
