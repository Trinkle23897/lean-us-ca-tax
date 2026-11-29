import TaxLaw.Assessment
import California.Fiduciary

namespace TaxLaw.Wealth
open California Lean
/-! U.S. citizen/domiciliary in 2025, no treaty, GST, gift splitting,
    pre-1977 exemption, special valuation, mixed DSUE histories or §2035
    gross-ups. All monetary inputs are dollars except explicit Cents. -/

/-- IRC §2001(c). Each marginal increase in percentage points is applied
    to dollars above its breakpoint. The output is exact to the cent. -/
def tentativeCents (x : Nat) :=
  18*x + 2*(x-10000) + 2*(x-20000) + 2*(x-40000) + 2*(x-60000) + 2*(x-80000) +
    2*(x-100000) + 2*(x-150000) + 2*(x-250000) + 3*(x-500000) + 2*(x-750000) + (x-1000000)

theorem top_rate (x : Nat) (h : 1000000 ≤ x) :
    tentativeCents x = 34580000 + 40*(x-1000000) := by unfold tentativeCents; omega

theorem marginal_nondecreasing (x y : Nat) (h : x ≤ y) :
    tentativeCents x ≤ tentativeCents y := by
  have step (n : Nat) : x-n ≤ y-n := Nat.sub_le_sub_right h n
  unfold tentativeCents
  grind

def exclusion := 13990000
def maxCredit (dsue : Nat) := tentativeCents (exclusion+dsue)

theorem applicable_credit (dsue : Nat) : maxCredit dsue = 554180000 + 40*dsue := by
  unfold maxCredit exclusion; rw [top_rate _ (by omega)]; omega

inductive Kind where
  | present | future
  | minor (age : Nat) (bothPropertyAndIncomeExpendable passesAt21 estateOrGeneralPower : Bool)
  | tuitionDirect (qualifyingOrganization : Bool)
  | medicalDirect (unreimbursedQualifyingCare : Bool)
  deriving Repr, ToJson, FromJson

def direct : Kind → Bool
  | .tuitionDirect q | .medicalDirect q => q
  | _ => false

def future : Kind → Bool
  | .future => true
  | .minor age spend passes death => !(age < 21 && spend && passes && death)
  | _ => false

theorem minor_exception (age : Nat) (spend passes death : Bool) :
    future (.minor age spend passes death) = false ↔
      age < 21 ∧ spend = true ∧ passes = true ∧ death = true := by
  simp [future, and_assoc]

inductive Donee where | nonSpouse | citizenSpouse | noncitizenSpouse
  deriving DecidableEq, Repr, ToJson, FromJson
structure Group where
  /-- A distinct local integer for each donee, never a tax identifier.
      Spousal gifts other than direct payments are outright. -/
  key : Nat
  donee : Donee
  gifts : List (Kind × Nat)
  deriving Repr, ToJson, FromJson

def total (q : Group) (later : Bool) :=
  ((q.gifts.filter (fun (k,_) => !direct k && future k == later)).map Prod.snd).sum

def taxable (receiver : Donee) (present delayed : Nat) :=
  match receiver with
  | .citizenSpouse => 0
  | .noncitizenSpouse => present - 190000
  | .nonSpouse => (present-19000) + delayed

def net (q : Group) := taxable q.donee (total q false) (total q true)

theorem future_not_excluded (immediate n : Nat) :
    taxable .nonSpouse immediate n ≥ n ∧
    (taxable .nonSpouse immediate n = 0 ↔ immediate ≤ 19000 ∧ n = 0) := by
  change immediate - 19000 + n ≥ n ∧ (immediate - 19000 + n = 0 ↔ immediate ≤ 19000 ∧ n = 0)
  omega

theorem directly_paid (q : Group) (k : Kind) (n : Nat) (ok : direct k = true) :
    net {q with gifts := (k,n)::q.gifts} = net q := by simp [net, total,ok]

structure Donor where
  groups : List Group
  priorTaxable : Nat
  priorCreditAtCurrentRatesCents : Nat
  availableDSUE : Nat
  deriving Repr, ToJson, FromJson

structure GiftTax where
  taxableGifts : Nat
  needs709 : Bool
  increaseCents : Nat
  creditUsedCents : Nat
  federalDueCents : Nat
  californiaGiftTaxCents : Nat
  deriving Repr, ToJson

def giftTax (current prior dsue used : Nat) : GiftTax :=
  let diff := tentativeCents (prior+current) - tentativeCents prior
  let credit := min diff (maxCredit dsue-used)
  ⟨current,current > 0,diff,credit,diff-credit,0⟩

theorem first_year (current : Nat) (n : current ≤ exclusion) (pos : 0 < current) :
    (giftTax current 0 0 0).needs709 = true ∧
      (giftTax current 0 0 0).federalDueCents = 0 := by
  have cap := marginal_nondecreasing current exclusion n
  simp only [giftTax, maxCredit, Nat.add_zero, Nat.zero_add, Nat.sub_zero, decide_eq_true_eq]
  omega

def gifts (d : Donor) : Except String GiftTax := do
  if (d.groups.map Group.key).eraseDups.length != d.groups.length ||
      d.groups.any (fun g => g.donee != .nonSpouse && total g true > 0) ||
      (d.groups.filter (fun g => g.donee != .nonSpouse)).length > 1 ||
      d.priorCreditAtCurrentRatesCents > min (tentativeCents d.priorTaxable) (maxCredit d.availableDSUE) then
    throw "Aggregate each donee once, check marital deduction, prior credits and permitted DSUE"
  return giftTax (d.groups.map net).sum d.priorTaxable d.availableDSUE d.priorCreditAtCurrentRatesCents

structure Estate where
  death : Date
  grossIncludingAdjustments : Nat
  qualifyingDeductions : Nat
  adjustedTaxableGifts : Nat
  giftTaxPayableAtDeathRatesCents : Nat
  availableDSUE : Nat
  electPortability : Bool
  deriving Repr, ToJson, FromJson

structure EstateTax where
  thresholdExceeded : Bool
  file706ForTaxOrElection : Bool
  taxableEstate : Nat
  federalDueCents : Nat
  californiaPickupCents : Nat
  deriving Repr, ToJson

def estateTax (e : Estate) : EstateTax :=
  let file := decide (exclusion < e.grossIncludingAdjustments + e.adjustedTaxableGifts)
  let taxable := e.grossIncludingAdjustments - e.qualifyingDeductions
  let due := tentativeCents (taxable + e.adjustedTaxableGifts) -
    e.giftTaxPayableAtDeathRatesCents - maxCredit e.availableDSUE
  ⟨file, file || e.electPortability, taxable, due, Fiduciary.estatePickup due due 0⟩

theorem required_return (e : Estate) :
    (estateTax e).file706ForTaxOrElection = true ↔
    e.grossIncludingAdjustments + e.adjustedTaxableGifts > 13990000 ∨ e.electPortability = true := by
  simp only [estateTax, Bool.or_eq_true, decide_eq_true_eq]; rfl

theorem deduction_not_filing (e : Estate) (n : Nat) :
    (estateTax {e with qualifyingDeductions := n}).thresholdExceeded =
      (estateTax e).thresholdExceeded ∧ (estateTax e).californiaPickupCents = 0 := by
  simp [estateTax,Fiduciary.estatePickup]

def estate (e : Estate) : Except String EstateTax := do
  if !e.death.valid2025 || e.giftTaxPayableAtDeathRatesCents > tentativeCents e.adjustedTaxableGifts then
    throw "Review valuation date, prior taxable gifts and tax payable"
  return estateTax e

structure Basis where
  gain : Nat
  loss : Nat
  deriving Repr, DecidableEq, ToJson

/-- §1015(a),(d), positive taxable amount after exclusions/deductions.
    Do not round the appreciation fraction until the last step. -/
def gifted (old market taxableAmount giftTaxPaid : Nat) : Basis :=
  let increase := if taxableAmount = 0 then 0 else
    min (market-old) (min giftTaxPaid ((giftTaxPaid*(market-old)+taxableAmount/2)/taxableAmount))
  ⟨old+increase,min old market+increase⟩

def gainOrLoss (b : Basis) (proceeds : Nat) : Int :=
  (↑(proceeds - b.gain) : Int) - (b.loss - proceeds : Nat)

theorem no_gain_or_loss (value basis proceeds taxes amount : Nat) (a : value ≤ proceeds)
    (b : proceeds ≤ basis) :
    gainOrLoss (gifted basis value amount taxes) proceeds = 0 := by
  have dep : value - basis = 0 := by omega
  have lost : min basis value = value := by omega
  simp [gainOrLoss,gifted, dep,lost, Nat.sub_eq_zero_of_le a, Nat.sub_eq_zero_of_le b]

theorem separate_bases (old market amount tax : Nat) :
    let b := gifted old market amount tax
    b.gain - b.loss = old - market ∧
      b.gain ≤ max old market ∧ b.gain - old ≤ tax := by
  simp only [gifted]; split <;> omega

/-- Direct §1014(a)(1) inheritance, excluding income in respect of a
    decedent. No alternative valuation or special use. For §1014(e),
    appreciated means appreciated ON the day of the gift. -/
structure DonatedBack where
  donated : Date
  valueOnGift : Nat
  basisOnGift : Nat
  toDonorOrDonorSpouse : Bool
  deriving ToJson, FromJson, Repr

def exception1014 (death : Date) (b : DonatedBack) :=
  b.toDonorOrDonorSpouse && b.valueOnGift > b.basisOnGift &&
    b.donated.stamp ≤ death.stamp && death.stamp < (ISO.afterMonths b.donated 12).stamp

def inherited (old market : Nat) (exceptionApplies : Bool) : Basis :=
  let k := if exceptionApplies then old else market
  ⟨k,k⟩

inductive Conveyance where
  | gift (taxableAmount attributedGiftTaxPaid : Nat)
  | inherit (back : Option DonatedBack)
  deriving Repr, FromJson, ToJson

structure Parcel where
  title : Realty.Transfer
  oldIncomeBasis : Nat
  /-- Appraised market value for income tax may differ from full cash
      value determined for the assessor. No CA income basis difference. -/
  marketForIncomeTax : Nat
  transfer : Conveyance
  deriving Repr, FromJson, ToJson

structure BasisComparison where
  propertyRoll : Realty.Valuation
  incomeTax : Basis
  deriving Repr, ToJson

def parcel (r : Parcel) : Except String BasisComparison := do
  if r.title.exception != .none then throw "Separate interspousal or nonrecognition rules"
  let roll ← Realty.transferValue r.title
  let b ← match r.transfer with
    | .gift taxableDollars tax => do
      if taxableDollars > r.marketForIncomeTax || tax > taxableDollars then
        throw "Check taxable gift after exclusions and §1015(d) allocated tax"
      pure (gifted r.oldIncomeBasis r.marketForIncomeTax taxableDollars tax)
    | .inherit source => do
      if let some g := source then
        let endDate := ISO.afterMonths g.donated 12
        if !g.donated.valid || !endDate.valid || g.donated.stamp > r.title.date.stamp ||
            endDate.stamp == r.title.date.stamp then
          throw "Resolve one-year death exception or date ambiguity"
      pure (inherited r.oldIncomeBasis r.marketForIncomeTax (source.any (exception1014 r.title.date)))
  return ⟨roll,b⟩
end TaxLaw.Wealth
