import TaxLaw.CumulativeTransfers

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def estateRateRows (x : TransferBase) : List EstimateLine :=
  let a := history2001 x
  let b := transferBill x
  let ok := b.isSome
  let net := currentNetEstate x
  let basis := net+a.post1976TaxableNotInEstate
  let special := Succession.eligibleDeath true x.optedOut x.service
  let shared := x.gifts.filter (fun g => g.year ≥ 1977 && g.split == .donorRetainedAndSplit)
  let reversed := x.gifts.filter (fun g => g.year ≥ 1977 && g.split == .spouseDonor2035AndSplit)
  let closed := x.gifts.filter (·.assessedPeriodClosed)
  let locked := ok && !closed.isEmpty
  let revalue := ok && !x.gifts.isEmpty
  [taxLine x.citizenOrDomiciled "Chapter 11 applies to the citizen or resident decedent." ++
     missingEstimate (x.citizenOrDomiciled && !ok) "Resolve gift values, post-1976 tax payable and the year of death.",
   installmentLine ok (Succession.imposes a special net),
   installmentLine ok (Succession.taxAt special basis),
   baseLine ok net,baseLine ok a.post1976TaxableNotInEstate,
   installmentLine ok a.payableAfter1976ReratedCents,
   baseLine ok a.post1976TaxableNotInEstate ++ taxLine ok "Remove gifts included at death.",
   installmentLine (ok && !special) (Wealth.tentativeCents basis),
   numbers ok shared.length,
   taxLine (!shared.isEmpty) "Decedent made a split gift.",
   taxLine (!shared.isEmpty) "Entire split gift included at death.",
   installmentLine (ok && !shared.isEmpty) (shared.map PastGift.spouseTaxAttributedCents).sum,
   numbers ok reversed.length,
   taxLine (!reversed.isEmpty) "Other spouse made a split gift.",
   taxLine (!reversed.isEmpty) "Included by §2035 at the other spouse's death.",
   installmentLine (ok && !reversed.isEmpty) (reversed.map PastGift.spouseTaxAttributedCents).sum ++
     taxLine (ok && !reversed.isEmpty) "Remove this transferred tax and gift.",
   numbers locked closed.length,
   numbers locked (closed.filter (fun g => !g.adjustment2701)).length,
   numbers locked (closed.filter PastGift.adjustment2701).length,
   taxLine locked "Use the finally determined gift tax value.",
   taxLine locked "Identify the source of that determination.",
   taxLine (locked && closed.any (fun z => z.determination == .adequatelyReported)) "Uncontested return.",
   taxLine (locked && closed.any (fun z => z.determination == .uncontestedSecretary)) "Uncontested Secretary's value.",
   taxLine (locked && closed.any (fun z => z.determination == .courtOrSettlement)) "Court or settlement.",
   taxLine (locked && closed.any (fun z => z.determination == .adequatelyReported)) "Adequately disclosed in return or attachment.",
   taxLine revalue "Recompute prior amounts at the rates in effect at death.",
   installmentLine revalue a.payableAfter1976ReratedCents,
   taxLine revalue "Recompute §2505 credits.",
   taxLine revalue "Use the applicable credit for the gift period.",
   taxLine revalue "Rerate credit consumed in earlier periods.",
   taxLine revalue "Apply regulations for a change in the basic exclusion.",
   taxLine revalue "Determine exclusion for each gift year.",
   baseLine ok ((b.map UnifiedBill.basic).getD 0)]

def deathCreditRows (x : TransferBase) : List EstimateLine :=
  let a := history2001 x
  let y := transferBill x
  let ok := y.isSome
  let b := (y.map UnifiedBill.basic).getD 0
  let adjusted := ok && x.death.year > 2026
  let factor := x.indexedIncrease.getD (0,0)
  let used := (y.map UnifiedBill.unifiedUsedCents).getD 0
  let port := y.bind UnifiedBill.electedDSUE
  let p := port.isSome
  [installmentLine ok used ++
     missingEstimate (!ok) "Verify the value, exclusion, assessment periods and credit history.",
   installmentLine ok (20*x.specificExemption),
   installmentLine ok (Wealth.tentativeCents (exclusionFor b a)),
   baseLine ok (exclusionFor b a),baseLine ok b,
   baseLine (ok && x.spouseCreditEligibleAndElected) x.dsue,
   baseLine (ok && x.death.year ≥ 2026) 15000000 ++
     taxLine (ok && x.death.year == 2025) "Use the $13,990,000 indexed amount before the 2026 amendment.",
   shareLine adjusted (15000000*factor.1) factor.2,
   baseLine adjusted 15000000,
   taxLine adjusted "Use the §1(f)(3) increase from the 2025 base.",
   baseLine adjusted b,
   baseLine p (port.getD 0),baseLine p b,
   baseLine p (exclusionFor b a+a.giftValueTaxPaidOrPayable-
     DRD.ratio 1 2 a.specificExemptionAfterSeptember8-(currentNetEstate x+a.post1976TaxableNotInEstate)),
   baseLine p (exclusionFor b a),
   baseLine p (currentNetEstate x+a.post1976TaxableNotInEstate),
   taxUnless (ok && x.returnForPortability.spouseEligible) (!p) "Effective irrevocable portability election.",
   taxLine p "Secretary may reexamine DSUE after the limitation period.",
   taxLine p "Use regulatory DSUE adjustments and any verified late-election relief.",
   installmentLine ok used]

def taxableEstateRow (x : TransferBase) : List EstimateLine :=
  [baseLine (x.citizenOrDomiciled && x.completeHistoryRatesAndValuationsConfirmed) (currentNetEstate x)]

structure EstateFiling where
  filing : Succession.Filing
  death : Date
  incomplete : Bool
  holderNotified : Bool
  donorYear : Nat
  extendedEstate : Option Date
  extendedIncomeOrGiftCalendarYear : Option Date
  indexedIncrease : Option (Nat × Nat)
  deriving Repr, ToJson, FromJson

def required706 (x : EstateFiling) : Option (Nat × Bool) := do
  guard x.death.valid
  let q := x.filing
  let limit ← if q.citizenOrDomiciled then transferBase x.death.year x.indexedIncrease else some 60000
  let floor := limit-q.adjustedTaxableGifts-q.specificExemption
  return (floor,q.coveredGrossAtDeath > floor)

def estateFilingRows (x : EstateFiling) : List EstimateLine :=
  let y := required706 x
  let needed := y.any Prod.snd
  let domestic := x.filing.citizenOrDomiciled
  let absent := needed && x.incomplete
  [taxLine (domestic && needed) "File on the worldwide estate." ++
     missingEstimate y.isNone "Determine the threshold in effect at death.",
   taxLine (!domestic && needed) "File on the U.S.-situs portion.",
   baseLine y.isSome ((y.map Prod.fst).getD 0),
   baseLine y.isSome x.filing.adjustedTaxableGifts,
   baseLine y.isSome x.filing.specificExemption,
   taxLine absent "Describe missing property and name every legal and beneficial holder." ++
   taxLine (absent && x.holderNotified) "Holder must return that part after notice."]

def estateDueRows (x : EstateFiling) : List EstimateLine :=
  let normal := Succession.dueEstate x.death
  let estate := x.extendedEstate.getD normal
  let april : Date := ⟨x.donorYear+1,4,15⟩
  let gift := x.extendedIncomeOrGiftCalendarYear.getD april
  let ok := x.death.valid && estate.valid && gift.valid &&
    normal.stamp ≤ estate.stamp && april.stamp ≤ gift.stamp && x.donorYear ≤ x.death.year
  let last := x.donorYear == x.death.year
  [quarterDate ok normal ++ quarterDate (ok && x.extendedEstate.isSome) estate ++
     missingEstimate (!ok) "Check unadjusted civil dates and granted extensions.",
   quarterDate ok april,
   quarterDate (ok && x.extendedIncomeOrGiftCalendarYear.isSome) gift,
   quarterDate (ok && last) (Succession.dueGift gift (some estate))]
def filingAtDeath : EstateFiling :=
  ⟨⟨true,15000000,1,0⟩,⟨2026,1,31⟩,true,true,2026,none,some ⟨2027,10,15⟩,none⟩
theorem filing_looks_at_gross :
    required706 filingAtDeath = some (14999999,true) ∧
    required706 {filingAtDeath with filing := ⟨true,15000000,0,0⟩} = some (15000000,false) ∧
    required706 {filingAtDeath with filing := ⟨false,60000,1,0⟩} = some (59999,true) := by
  decide +kernel

def prohibitsTransferTax (x : Legacy.CreditComparison) : List EstimateLine :=
  [taxUnless (Legacy.legacyGrossValid x) (Legacy.legacyCents x > 0)
     "State and subdivisions may not tax the gift, estate or transfer by death." ++
   installmentLine (Legacy.legacyGrossValid x) (Legacy.legacyCents x)]
def pickupRows (x : Legacy.CreditComparison) : List EstimateLine :=
  [installmentLine (Legacy.legacyGrossValid x) (Legacy.legacyCents x) ++
   missingEstimate (!Legacy.legacyGrossValid x) "Establish the applicable period and both federal computations."]
def administerStateEstate (related13302 : Bool) : List EstimateLine :=
  [taxLine related13302 "Legislature provides administration and collection for §13302."]
def allocatedHere (x : Legacy.CreditComparison) : List EstimateLine :=
  let active := Legacy.legacyGrossValid x && Legacy.regime x.date == .estateCredit &&
    x.finalFederalGrossHere > 0 && x.finalFederalGrossHere < x.wholeFederalGross
  [taxLine active "Apply the credit allocation for property in this and another state.",
   baseLine active x.finalFederalGrossHere ++ baseLine active x.wholeFederalGross,
   shareLine active (x.allowableBeforeAllocationCents*x.finalFederalGrossHere) (100*x.wholeFederalGross),
   installmentLine active (Legacy.creditHere x.finalFederalGrossHere x.wholeFederalGross x.allowableBeforeAllocationCents)]
def stateEstateExample (year : Nat) : Legacy.CreditComparison :=
  ⟨⟨year,7,1⟩,2100000,3500000,8000000,40000000,36500000⟩

def successiveRule (k : String) (p : DeathPair) : Option (Resolution DeathTaxPair) := do
  guard (["US:2001","US:2010","US:2051","13301","13302"].contains k)
  let r ← atBothDeaths p
  return .onlyWhen true r r

theorem successive_cases (k : String) (p : DeathPair) (v : DeathTaxPair) :
    resolve (successiveRule k) p = some v ↔ permits (successiveRule k) p v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
