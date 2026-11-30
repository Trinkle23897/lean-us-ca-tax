import TaxLaw.CompanyBusinessTests
import TaxLaw.SharingAndExpiry

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open ConstructionLaw (TaxKind UseOfTax CommonProject EntityRoom Remaining includedTax
  orderFrom2025 underFloor sharedCosts independentlyLimited retainedAuthority permittedNonref)

structure TaxAndTurns where
  year : Nat
  charge : TaxKind
  purpose : UseOfTax
  chargeDollars : Nat
  atCredit : Conform.Capacity2025
  sharing : CommonProject
  entity : EntityRoom
  entityCreditsUsedBefore : Nat
  finalCredit : Remaining
  deriving Repr, FromJson, ToJson

def entityAdjustedRoom (x : TaxAndTurns) : Conform.Capacity2025 :=
  let p := x.atCredit
  match independentlyLimited x.entity with
  | none => p
  | some (n,_) =>
    let left := min (n-x.entityCreditsUsedBefore) (p.remainingDisregardedCap.getD p.claimed)
    {p with remainingDisregardedCap := some left}

def allowableTurn (x : TaxAndTurns) : Option Nat :=
  let p := entityAdjustedRoom x
  if x.year != 2025 || !permittedNonref p then none else some (Conform.usable true p)

def franchiseOrderRows (x : TaxAndTurns) : List Finding :=
  let kind := includedTax (x.charge,x.purpose)
  let charge (k : TaxKind) := amountIf (x.charge == k && kind == some true) x.chargeDollars
  let p := x.atCredit
  let c := p.credit
  let below := underFloor (x.year,c)
  let rank := orderFrom2025 (x.year,c)
  let u := allowableTurn x
  let nth (n : Nat) := countIf (rank == some n) n
  let specific (s : String) (former : Bool) :=
    let a := { c with separateBelowAuthority := false }
    instructionIf (s == c.code && former == c.formerCredit && underFloor (x.year,a))
      s!"Section {s} may reduce tax below the tentative minimum."
  let share := sharedCosts x.sharing
  let fraction := share.getD (0,0)
  let e := independentlyLimited x.entity
  let keep := retainedAuthority x.finalCredit
  let lastPeriod :=
    match x.finalCredit with
    | .passThrough _ f l t _ w => (f && l && t,w)
    | _ => (false,false)
  [ amountIf (includedTax (x.charge,.other) == some true) x.chargeDollars ++
      reviewIf kind.isNone "Check other authority for this charge and use.",
    charge .ch2, charge .ch3, charge .unrelated23731, charge .s23802,
    amountIf (kind == some false) 0,
    instructionIf (kind == some true && x.purpose != .other)
      "Tax includes the additional charges for this administrative purpose.",
    charge .lp17935 ++ charge .llc17941 ++ charge .llp17948,
    charge .amtCh2_5, charge .builtIn23809, charge .passive23811,
    countIf rank.isSome (rank.getD 0) ++ optionalAmount u,
    nth 1, nth 2, nth 3, nth 4, nth 5, nth 6, nth 7,
    instructionIf true "Apply both statutory floors with the specific permissions below.",
    amountIf (!below && permittedNonref p) p.tmtHeadroom,
    specific "23601" true, specific "23601.4" true, specific "23601.5" true,
    specific "23609" false, specific "23609.5" true, specific "23610.5" false,
    specific "23612" true, specific "23612.2" false, specific "23612.6" true,
    specific "23622" true, specific "23622.7" false, specific "23623" true,
    specific "23623.5" true, specific "23625" true, specific "23633" false,
    specific "23634" false, specific "23649" true, specific "23685" false,
    specific "23689" false, specific "23695" false, specific "23686" false,
    specific "23687" false, specific "23636" false, specific "23698" false,
    specific "23698.1" false, specific "23036.5" false, specific "23640" false,
    amountIf (p.franchiseFloor > 0) (p.availableTax - p.franchiseFloor),
    amountIf (u.isSome && c.carry) (p.claimed-u.getD 0),
    instructionIf (keep == some .underLastProvisions) "Carry the remainder under the final operative edition.",
    shareIf share.isSome fraction.1 fraction.2,
    instructionIf (keep == some .computeAtSCorpLimitBoth)
      "Compute at the S corporation and apply expense and credit limits to each shareholder as well.",
    instructionIf e.isSome "Test all current and carryforward credits of the disregarded entity together.",
    optionalAmount (e.map Prod.fst),
    optionalAmount (e.map Prod.snd),
    instructionIf (keep == some .firstTaxableYearOnly) "Claim in the first qualifying owner period.",
    instructionIf lastPeriod.1 "Fiscal-year partnership or S corporation earned credit in last operative year.",
    instructionIf lastPeriod.2 "Sunset satisfies the enactment-time condition.",
    instructionIf (x.year ≥ 2020) "Use the Ch. 56 effective dates for credit order and film authority.",
    countIf (x.year ≥ 2025) 2025,
    countIf (x.year ≥ 2020 && c.code == "23698") 2020,
    countIf (x.year ≥ 2025 && c.code == "23698.1") 2025 ]

def creditOrderTrial (research : Bool) : TaxAndTurns :=
  let c : Conform.Credit := ⟨if research then "23609" else "23623",false,false,true,false⟩
  ⟨2025,.ch2,.other,5000,⟨c,10000,5000,100,800,none⟩,
    ⟨false,20000,[4,4],1⟩,⟨10500,5500,2500,true,true⟩,500,.nonoperative false false⟩

theorem minimum_binds_after_entity_room :
    allowableTurn (creditOrderTrial true) = some 2500 ∧
    allowableTurn (creditOrderTrial false) = some 100 ∧
    allowableTurn {creditOrderTrial true with entityCreditsUsedBefore := 3000} = some 0 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
