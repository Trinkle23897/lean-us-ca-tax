import TaxLaw.ResidenceDeductions
import TaxLaw.DomesticDecedent
import TaxLaw.StateBequests
import TaxLaw.DividedGift

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

/-- Post-2026 input is the nonnegative *increase* using the §1(f)(3)
2025 base, before rounding. The factor and law for that year need review. -/
def transferBase (year : Nat) (adjustment : Option (Nat × Nat)) : Option Nat :=
  if year < 2025 then none
  else if year = 2025 then some Wealth.exclusion
  else if year = 2026 then some 15000000
  else adjustment.bind fun (n,d) =>
    if d = 0 then none else some (15000000 + 10000*((3000*n+d)/(2*d)))

theorem exclusion_years :
    transferBase 2025 none = some 13990000 ∧ transferBase 2026 none = some 15000000 ∧
    transferBase 2027 none = none ∧ transferBase 2027 (some (1,3000)) = some 15010000 ∧
    transferBase 2027 (some (1,3001)) = some 15000000 := by decide +kernel
theorem increased_credit (n : Nat) :
    Wealth.tentativeCents (15000000+n) = Wealth.maxCredit n + 40400000 := by
  rw [Wealth.applicable_credit, Wealth.top_rate _ (by omega)]
  omega

inductive FinalGift where
  | openValue | adequatelyReported | uncontestedSecretary | courtOrSettlement | unresolved
  deriving DecidableEq, Repr, ToJson, FromJson
inductive Sides2001 where | neither | donorRetainedAndSplit | spouseDonor2035AndSplit
  deriving DecidableEq, Repr, ToJson, FromJson
/-- One transfer or §2701(d) adjustment. Rerating and attribution
are computed on the complete gift return, including prior credits. -/
structure PastGift where
  year : Nat
  adjustment2701 : Bool
  assessedPeriodClosed : Bool
  determination : FinalGift
  taxableAtThatValue : Nat
  inThisGrossEstate : Bool
  split : Sides2001
  payableReratedCents : Nat
  spouseTaxAttributedCents : Nat
  deriving Repr, ToJson, FromJson
def giftEstablished (g : PastGift) :=
  (g.determination != .unresolved && (!g.assessedPeriodClosed || g.determination != .openValue)) &&
  (g.split != .donorRetainedAndSplit || g.inThisGrossEstate) &&
  (g.split != .spouseDonor2035AndSplit || g.spouseTaxAttributedCents ≤ g.payableReratedCents) &&
  (g.split != .neither || g.spouseTaxAttributedCents == 0)
def addBackGift (g : PastGift) :=
  if g.year < 1977 || g.inThisGrossEstate || g.split == .spouseDonor2035AndSplit
  then 0 else g.taxableAtThatValue
def paidForGift (g : PastGift) :=
  if g.year < 1977 then 0 else match g.split with
  | .neither => g.payableReratedCents
  | .donorRetainedAndSplit => g.payableReratedCents+g.spouseTaxAttributedCents
  | .spouseDonor2035AndSplit => g.payableReratedCents-g.spouseTaxAttributedCents

theorem never_twice_in_gross (g : PastGift) (h : g.inThisGrossEstate) :
    addBackGift g = 0 := by simp [addBackGift,h]

structure TransferBase where
  death : Date
  citizenOrDomiciled : Bool
  completeHistoryRatesAndValuationsConfirmed : Bool
  grossAtDeath : Nat
  grossForTax : Nat
  allowableDeductions : List Nat
  gifts : List PastGift
  indexedIncrease : Option (Nat × Nat)
  spouseCreditEligibleAndElected : Bool
  dsue : Nat
  reinstatedExclusion : Nat
  specificExemption : Nat
  giftValueWithTaxPaid : Nat
  service : Succession.Service
  optedOut : Bool
  returnForPortability : Succession.Portability
  deriving Repr, ToJson, FromJson

def history2001 (x : TransferBase) : Succession.Unified :=
  ⟨if x.spouseCreditEligibleAndElected then x.dsue else 0,x.reinstatedExclusion,x.specificExemption,
   (x.gifts.map addBackGift).sum,(x.gifts.map paidForGift).sum,x.giftValueWithTaxPaid⟩

def currentNetEstate (x : TransferBase) := Succession.taxableValue x.grossForTax x.allowableDeductions
def exclusionFor (b : Nat) (u : Succession.Unified) :=
  b+u.lastSpouseDSUEAndEarlierUsed+u.reinstatedExclusion
def estateCap (b : Nat) (u : Succession.Unified) :=
  Wealth.tentativeCents (exclusionFor b u)-20*u.specificExemptionAfterSeptember8
def electedUnused (b : Nat) (u : Succession.Unified) (net : Nat) :=
  min b (exclusionFor b u+u.giftValueTaxPaidOrPayable-
    DRD.ratio 1 2 u.specificExemptionAfterSeptember8-(net+u.post1976TaxableNotInEstate))

theorem transfer_matches_2025 (u : Succession.Unified) (net : Nat) :
    estateCap Wealth.exclusion u = Succession.ordinaryCap u ∧
    electedUnused Wealth.exclusion u net = Succession.toSpouse u net := ⟨rfl,rfl⟩

structure UnifiedBill where
  mustFile : Bool
  basic : Nat
  applicable : Nat
  taxable : Nat
  adjustedGifts : Nat
  taxBeforeCreditCents : Nat
  unifiedUsedCents : Nat
  afterUnifiedCents : Nat
  electedDSUE : Option Nat
  caDeathCents : Nat
  deriving Repr, DecidableEq, ToJson

def transferBill (x : TransferBase) : Option UnifiedBill := do
  let b ← transferBase x.death.year x.indexedIncrease
  let u := history2001 x
  let e := x.returnForPortability
  guard (x.death.valid && x.citizenOrDomiciled && x.completeHistoryRatesAndValuationsConfirmed &&
    x.gifts.all (fun g => g.year ≤ x.death.year && giftEstablished g) &&
    x.giftValueWithTaxPaid ≤ u.post1976TaxableNotInEstate &&
    e.actualEstateDue.valid && (Succession.dueEstate x.death).stamp ≤ e.actualEstateDue.stamp &&
    e.completeFiled.all (fun a => a.valid && x.death.stamp ≤ a.stamp))
  let net := currentNetEstate x
  let must := x.grossAtDeath > b-u.post1976TaxableNotInEstate-x.specificExemption
  let tax := Succession.imposes u (Succession.eligibleDeath true x.optedOut x.service) net
  let credit := min tax (estateCap b u)
  let unused := if Succession.transferCredit x.death must e then some (electedUnused b u net) else none
  let ca := Legacy.legacyCents ⟨x.death,x.grossForTax,x.grossForTax,0,tax-credit,tax-credit⟩
  return ⟨must,b,exclusionFor b u,net,u.post1976TaxableNotInEstate,tax,credit,tax-credit,unused,ca⟩

def domesticTransfer (year gross : Nat) : TransferBase :=
  ⟨⟨year,2,5⟩,true,true,gross,gross,[],[],none,false,0,0,0,0,.ordinary,false,
   ⟨true,some ⟨year,10,3⟩,⟨year,11,5⟩,false,false⟩⟩

def splitIncluded : TransferBase :=
  { domesticTransfer 2025 15000000 with
    gifts := [⟨2023,false,true,.adequatelyReported,140000,true,.donorRetainedAndSplit,10000,30000⟩,
              ⟨2024,false,false,.openValue,900000,false,.spouseDonor2035AndSplit,60000,20000⟩,
              ⟨2019,false,true,.courtOrSettlement,190000,false,.neither,0,0⟩] }
theorem spouse_gift_reallocation :
    (history2001 splitIncluded).post1976TaxableNotInEstate = 190000 ∧
    (history2001 splitIncluded).payableAfter1976ReratedCents = 80000 := by decide +kernel

/-- A two-death model. The executor's election on the first return is
the sole source of DSUE on the survivor's return. -/
structure DeathPair where
  first : TransferBase
  survivor : TransferBase
  lastSpouseAndOtherCreditsResolved : Bool
  deriving Repr, ToJson, FromJson
structure DeathTaxPair where
  prior : UnifiedBill
  last : UnifiedBill
  netBeforeOtherCreditsCents : Nat
  deriving DecidableEq, Repr, ToJson
def atBothDeaths (p : DeathPair) : Option DeathTaxPair := do
  guard (p.lastSpouseAndOtherCreditsResolved && p.first.death.stamp < p.survivor.death.stamp &&
    p.survivor.dsue == 0 && !p.survivor.spouseCreditEligibleAndElected)
  let first ← transferBill p.first
  let next ← transferBill {p.survivor with
    spouseCreditEligibleAndElected := first.electedDSUE.isSome
    dsue := first.electedDSUE.getD 0 }
  return ⟨first,next,first.afterUnifiedCents+next.afterUnifiedCents+first.caDeathCents+next.caDeathCents⟩

def survivorCase (elected : Bool) : DeathPair :=
  let z := domesticTransfer 2025 13990000
  let a := { z with
    allowableDeductions := [5000000]
    returnForPortability := {z.returnForPortability with waived := !elected} }
  let b := domesticTransfer 2026 21000000
  ⟨a,{b with returnForPortability := {b.returnForPortability with spouseEligible := false}},true⟩
theorem using_election_next_year :
    (atBothDeaths (survivorCase true)).map DeathTaxPair.netBeforeOtherCreditsCents = some 40000000 ∧
    (atBothDeaths (survivorCase false)).map DeathTaxPair.netBeforeOtherCreditsCents = some 240000000 := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
