import TaxLaw.CheckFederalWashes

namespace TaxLaw.IndependentWash

open StatutoryCheck CheckFederalWashEvents CheckFederalWashes ReviewFederal

/-- Treat each eligible purchase as an interval in one pool. Its overlap
    with the first `sold` units is the change in the clipped prefix. -/
def byPrefix (s : Sale) (sold previous : Nat) : List Replacement → Assignment
  | [] => ⟨sold-previous, [], []⟩
  | r::rs =>
    let next := previous + (if triggers s r then r.availableUnits else 0)
    let n := min sold next - min sold previous
    let rest := byPrefix s sold next rs
    let entries := if n == 0 then rest.placements else
      ⟨r.id,n,n*loss s,newBasis s r,r.holder == .taxpayerIRA⟩ :: rest.placements
    ⟨rest.unmatchedUnits,entries,{r with availableUnits := r.availableUnits-n}::rest.inventory⟩

theorem across_accounts (s : Sale) (sold prior : Nat) (purchases : List Replacement) :
    assign s (sold-prior) purchases = byPrefix s sold prior purchases := by
  induction purchases generalizing prior with
  | nil => rfl
  | cons r rs ih =>
    let next := prior + (if triggers s r then r.availableUnits else 0)
    have taken : min sold next - min sold prior = consumed s (sold-prior) r := by
      simp only [next, consumed]
      split <;> omega
    have remaining : sold-prior-consumed s (sold-prior) r = sold-next := by
      rw [← taken]
      simp only [next]
      split <;> omega
    simp only [next] at taken remaining
    simp only [assign, byPrefix, taken, remaining, ih]
    by_cases hz : consumed s (sold-prior) r = 0 <;> simp [hz]

def byAccountOrder (t : Transactions) : Ledger :=
  let sales := mergeByKey (fun s => (referenceDate s).stamp) (mergeByKey (priority t.sales) t.sales)
  let buys := mergeByKey (fun r => r.date.stamp) t.replacements
  finish (fun s n => byPrefix s n 0) sales buys

theorem annual_matches (t : Transactions) : compute t = byAccountOrder t := by
  have eq : assign = (fun s n => byPrefix s n 0) := by
    funext s n rs
    exact across_accounts s n 0 rs
  simp only [compute, byAccountOrder, sorted_by_key_eq, eq]

def predict : Facts → Outcome Result
  | .annual t => if usable t then .ordinary (.matches t.monetaryUnitsPerCent (byAccountOrder t))
      else .needs verify
  | .earlierDisallowance b v c =>
    if b > v then .special (.carryBasisCents (b+c-v)) else .needs verify

theorem all_facts (x : Facts) : wash.run x = predict x := by
  change run x = predict x
  cases x with
  | annual t => simp only [run, predict, annual_matches]
  | earlierDisallowance b v c =>
    by_cases h : b > v <;> simp [run, predict, h] <;> omega

private def reports (s : Sale) (rs : List Replacement) : Option (List LossReport) :=
  match run (.annual ⟨[s],rs,1⟩) with
  | .ordinary (.matches _ book) => some book.sales
  | _ => none

theorem retirement_and_overflow :
    let s := {older with adjustedBasisPerUnit := 5000, proceedsPerUnit := 4000, units := 100}
    let a := {buy with date := ⟨2025,12,20⟩, availableUnits := 50, costOfAcquiredPropertyPerUnit := some 5500}
    let b := {buy with id := 41, availableUnits := 25, costOfAcquiredPropertyPerUnit := some 4500}
    let first : Placement := ⟨40,50,50000,some 6500,false⟩
    reports s [b,a] = some [⟨70,[first,⟨41,25,25000,some 5500,false⟩],25000⟩] ∧
    reports s [{b with holder := .taxpayerIRA},a] =
      some [⟨70,[first,⟨41,25,25000,none,true⟩],25000⟩] ∧
    reports s [{b with date := ⟨2026,1,12⟩},a] = some [⟨70,[first],50000⟩] := by decide +kernel

theorem short_against_owned_shares :
    let short := fun (delivered : Bool) =>
      {older with acquired := ⟨2025,6,4⟩, closed := ⟨2025,11,19⟩,
                  side := .shortOrFuturesToSell ⟨2025,10,15⟩ true delivered,
                  adjustedBasisPerUnit := 1000, proceedsPerUnit := 750, units := 100}
    let replacement := {buy with date := ⟨2025,10,16⟩, availableUnits := 100,
                                 costOfAcquiredPropertyPerUnit := some 750}
    reports (short true) [replacement] = some [⟨70,[⟨40,100,25000,some 1000,false⟩],0⟩] ∧
    reports (short false) [replacement] = some [⟨70,[],25000⟩] ∧
    reports (short false) [{replacement with date := ⟨2025,11,20⟩, action := .openShort}] =
      some [⟨70,[⟨40,100,25000,none,false⟩],0⟩] := by decide +kernel

theorem trader_and_dealer :
    let s := {older with adjustedBasisPerUnit := 1000, proceedsPerUnit := 600, units := 100}
    let r := {buy with availableUnits := 100, costOfAcquiredPropertyPerUnit := some 600}
    reports s [r] = some [⟨70,[⟨40,100,40000,some 1000,false⟩],0⟩] ∧
    reports {s with dealer := true} [r] = some [⟨70,[],40000⟩] ∧
    reports s [{r with holder := .taxpayerIRA}] = some [⟨70,[⟨40,100,40000,none,true⟩],0⟩] := by decide +kernel

end TaxLaw.IndependentWash
