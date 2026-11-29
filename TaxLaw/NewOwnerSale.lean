import TaxLaw.RealizedHomeValue
import TaxLaw.Households
namespace TaxLaw.RealLaw
open Lean
open California (Date)
-- Public experiment. Single resident without other items. One entire home,
-- held as the new owner's main home from receipt until sale during 2025.
-- No losses, §121 exceptions, disqualifying periods, §2032, §1014(f)
-- conflicts, selling expenses, depreciation or basis differences.
structure Passage where
  lot : Wealth.Parcel
  sold : Date
  proceeds : Nat
  donorStart? : Option Date
  wages : Nat
  ordinarySingle35SameYearHomeSaleVerified : Bool
  deriving Repr,ToJson,FromJson
def duration (x : Passage) : DurationTest :=
  ⟨x.lot.title.date,x.sold,deathForm x.lot,x.donorStart?⟩
def compatible (t : Realty.Transfer) (sale : Date) :=
  t.claim.all fun c =>
    c.endOfOccupancyOrThirdPartyTransfer == some sale &&
    match c.premises with | .home _ d _ => d == t.date | _ => false
def unitSold (x : Passage) :=
  let t := x.lot.title
  x.ordinarySingle35SameYearHomeSaleVerified && compatible t x.sold &&
    t.date.valid2025 && x.sold.valid2025 && t.date.stamp < x.sold.stamp &&
    Realty.presumptive t && (deathForm x.lot != x.donorStart?.isSome)
def saleValue (x : Passage) (b : Wealth.Basis) : SellerValue := ⟨x.proceeds,b.gain,b.loss⟩
def newSale (x : Passage) (b : Wealth.Basis) : Sale :=
  let start := x.lot.title.date
  let lived := min 11 (x.sold.month - start.month - (if x.sold.day < start.day then 1 else 0))
  let cost : Home.Basis := ⟨b.gain,0⟩
  ⟨.single,⟨x.sold,start,false,false,false,lived,⟨lived,lived,false,0,24,0,.none⟩,
    none,none,⟨Home.ordinal x.sold-Home.ordinal start,0,0,0,0⟩,x.proceeds,0,cost,cost⟩⟩
def earned (amount : Nat) : Counts := ⟨amount,0,0,0,0,amount⟩
theorem two_years_still_required (x : Passage) (b : Wealth.Basis) (ca : Bool) :
    counts (Home.compute (newSale x b).residence ca) = earned (x.proceeds-b.gain) := by
  have h (n : Nat) : ¬24 ≤ min 11 n := by omega
  have e (n : Nat) : (n/2)/n = 0 := by
    cases n with
    | zero => decide
    | succ n => apply Nat.div_eq_of_lt; omega
  simp [counts,Home.compute,Home.allocated,Home.nonqualified,Home.limit,Home.full,Home.disallow,
    Home.survivor,Home.numerator,Home.requiredMonths,Home.residence,newSale,earned,h,e]
def afterSale (x : Passage) (amount : Nat) (long : Bool) : Personal.Input :=
  let h := {California.Examples.worker with
    wages := x.wages
    shortTermGains := if long then 0 else amount
    longTermGains := if long then amount else 0}
  {base := {California.Examples.owner with household:=h}}
structure Taxes where
  us : Int
  ca : Int
  total : Int
  deriving Repr,ToJson,DecidableEq
def incomeTaxes (y : Personal.Output) : Taxes := ⟨y.federal.line.netTax,y.california.netTax,y.netTax⟩
theorem income_balance (x : Personal.Input) (v : Personal.Output) (ok : Personal.calculate x = .ok v) :
    (incomeTaxes v).total = (incomeTaxes v).us + (incomeTaxes v).ca := by
  obtain ⟨p,_,rfl⟩ := Personal.selected_return _ _ ok
  exact Personal.net_balance x p
structure Sold where
  assessmentAtReceipt : AtEvent
  incomeTaxBasis : Wealth.Basis
  recognizedGain : Nat
  longTerm : Bool
  taxes : Taxes
  deriving Repr,ToJson,DecidableEq
def collectOnSale (x : Passage) (r : Wealth.BasisComparison) (long : Bool) : Except String Sold := do
  let b := r.incomeTax
  if !(b.loss ≤ b.gain && b.gain ≤ x.proceeds) then
    throw "Use the separate dual-basis/loss path for sales below gain basis."
  let s := newSale x b
  Home.validate s.residence s.filing
  let gain := x.proceeds-b.gain
  let y ← Personal.calculate (afterSale x gain long)
  return ⟨snapshot r.propertyRoll,b,gain,long,incomeTaxes y⟩
def passAndSell (x : Passage) : Except String Sold := do
  if !unitSold x then
    throw "Verify same owner, continuous principal-home use through sale, no tacking of residence, no reduced exclusion, and no other income or deductions."
  let some long := moreThanYear (duration x) | throw "Review dates and donor holding period."
  collectOnSale x (← Wealth.parcel x.lot) long
theorem passage_trace (x : Passage) (v : Sold) (h : passAndSell x = .ok v) :
    unitSold x ∧ ∃ r long, Wealth.parcel x.lot = .ok r ∧ moreThanYear (duration x) = some long ∧
    collectOnSale x r long = .ok v := by
  unfold passAndSell at h
  by_cases g : unitSold x
  · cases l : moreThanYear (duration x) with
    | none => simp [g,l,throw,throwThe] at h
    | some b =>
      cases a : Wealth.parcel x.lot <;> simp [g,l,a,Bind.bind,Except.bind] at h
      exact ⟨g,_,_,rfl,rfl,h⟩
  · simp [g,Bind.bind,Except.bind,throw,throwThe] at h
end TaxLaw.RealLaw
