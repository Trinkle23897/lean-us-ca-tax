import TaxLaw.CheckCorporateFilmCarryDates
import TaxLaw.FoodBankMonth

namespace TaxLaw.CheckCorporate.ProduceDates
open Lean StatutoryCheck StateCreditLaw
open Incentives (Food Wholesale grant)
open California (Date)

/-- One product, grade, quantity unit and donation month. Own sales cover
the entire like-grade market history of the donor in this calendar month. -/
structure Batch where
  donationDate : Date
  item : Food
  chapter5Donation : Bool
  bankInCalifornia : Bool
  plantedManagedAndHarvested : Bool
  grewRaisedHarvestedPackedOrProcessed : Bool
  primarilyRetailToPublic : Bool
  quantity : Nat
  likeGradeWholesale : List Wholesale
  otherGradeWholesaleSameMonth : Bool
  nearestSameGradeUSDACentsPerUnit : Option Nat
  receipt : StateCreditLaw.Receipt
  deriving Repr, ToJson, FromJson

def qualifies (b : Batch) :=
  b.chapter5Donation && b.bankInCalifornia && b.item != .other &&
  (b.plantedManagedAndHarvested || (b.grewRaisedHarvestedPackedOrProcessed && !b.primarilyRetailToPublic))

def ProducerGift (b : Batch) :=
  b.bankInCalifornia ∧ b.chapter5Donation ∧ b.item ≠ .other ∧
    (b.plantedManagedAndHarvested ∨ (¬b.primarilyRetailToPublic ∧ b.grewRaisedHarvestedPackedOrProcessed))

theorem producer (b : Batch) : qualifies b ↔ ProducerGift b := by
  simp [qualifies,ProducerGift]
  grind

def duties (b : Batch) := requireReceipt false (qualifies b) b.receipt
def Duties (b : Batch) (d : RequiredReceipt) :=
  (d.donorProvidesOriginAndValue ↔ ProducerGift b) ∧
  (d.doneeMustIssue ↔ ProducerGift b ∧ b.receipt.delivered) ∧
  (d.taxpayerMustCopy ↔ d.doneeMustIssue ∧ b.receipt.boardRequested) ∧
  d.missing = (if d.doneeMustIssue then (certificateItems false).filter
    (fun f => !b.receipt.recorded.contains f) else [])

theorem records (b : Batch) (d : RequiredReceipt) : duties b = d ↔ Duties b d := by
  cases d
  simp [duties,Duties,requireReceipt,←producer]
  grind

def asMonth (b : Batch) : FoodMonth :=
  let g : Incentives.Gift := ⟨b.item,b.bankInCalifornia,b.chapter5Donation,
    b.plantedManagedAndHarvested,b.grewRaisedHarvestedPackedOrProcessed,b.primarilyRetailToPublic,
    false,false,b.likeGradeWholesale,b.nearestSameGradeUSDACentsPerUnit,b.quantity,false,0,false⟩
  ⟨2025,g,b.otherGradeWholesaleSameMonth,false,0,b.receipt⟩

def worth (b : Batch) : Option Rat :=
  if !qualifies b || !b.receipt.delivered then some 0
  else if b.quantity == 0 || !(duties b).missing.isEmpty then none
  else (sameMonth (asMonth b)).map (fun (n,d) => (n : Rat)/d)

def Value (b : Batch) (x : Rat) :=
  ((¬ProducerGift b ∨ ¬b.receipt.delivered) ∧ x = 0) ∨
  (ProducerGift b ∧ b.receipt.delivered ∧ b.quantity > 0 ∧ (duties b).missing = [] ∧
    ∃ p, WeightedPrice (asMonth b) p ∧ x = (p.1 : Rat)/p.2)

theorem monthly (b : Batch) (x : Rat) : worth b = some x ↔ Value b x := by
  cases h : sameMonth (asMonth b) <;> simp [worth,Value,←producer,←signed_month_price,h] <;> grind

def aggregate : List Batch → Option Rat
  | [] => some 0
  | b::bs => do
    let x ← worth b
    let rest ← aggregate bs
    return x + rest

def Prices : List Batch → Rat → Prop
  | [],x => x = 0
  | b::bs,x => ∃ n r, Value b n ∧ Prices bs r ∧ x = n+r

theorem total_price (bs : List Batch) (x : Rat) : aggregate bs = some x ↔ Prices bs x := by
  induction bs generalizing x with
  | nil => simp [aggregate,Prices,eq_comm]
  | cons b bs ih =>
    simp only [aggregate,Prices,←monthly,←ih]
    cases worth b <;> cases aggregate bs <;> simp [eq_comm]

structure Return where
  yearStart : Date
  lastDay : Date
  originalReturn : Bool
  submitted : Date
  extendedDeadline : Date
  batchesClaimed : List Batch
  remainingCapacityDollars : Nat
  deriving Repr, ToJson, FromJson

def yearOK (q : Return) :=
  salesYear q.yearStart && q.lastDay.valid && q.yearStart.stamp ≤ q.lastDay.stamp &&
  q.submitted.valid && q.extendedDeadline.valid && q.lastDay.stamp ≤ q.submitted.stamp &&
  q.lastDay.stamp ≤ q.extendedDeadline.stamp &&
  q.batchesClaimed.all (fun b => b.donationDate.valid &&
    q.yearStart.stamp ≤ b.donationDate.stamp && b.donationDate.stamp ≤ q.lastDay.stamp)

structure Claim where
  valueInCentsNumerator : Nat
  valueDenominator : Nat
  creditAndDeductibleCostReductionDollars : Nat
  posting : Posting
  deriving Repr, ToJson, DecidableEq

def claimed (q : Return) (v : Rat) :=
  let earned := DRD.ratio 15 (10000*v.den) v.num.toNat
  Claim.mk v.num.toNat v.den earned (post (grant earned (some 7)) q.remainingCapacityDollars 0)

def Allowance (q : Return) (v : Rat) (x : Claim) :=
  x.valueInCentsNumerator = v.num.toNat ∧ x.valueDenominator = v.den ∧
  x.creditAndDeductibleCostReductionDollars = (15*v.num.toNat + 5000*v.den)/(10000*v.den) ∧
  FilmDates.Posts x.creditAndDeductibleCostReductionDollars q.remainingCapacityDollars 7 0 x.posting

theorem earned_fifteen (q : Return) (v : Rat) (x : Claim) :
    claimed q v = x ↔ Allowance q v x := by
  have h : 10000 * v.den / 2 = 5000 * v.den := by omega
  cases x
  simp [claimed,Allowance,←FilmDates.post_balance,DRD.ratio,h]
  grind

structure Carry where
  firstYearBegan : Date
  periodsSinceCredit : Nat
  statutoryExtensionPeriods : Nat
  unconvertedUnusedDollars : Nat
  availableTaxDollars : Nat
  deriving Repr, ToJson, FromJson

def outstanding (e : Carry) :=
  e.firstYearBegan.valid && 20170101 ≤ e.firstYearBegan.stamp && e.firstYearBegan.year ≤ 2025 &&
  e.periodsSinceCredit > 0 && e.statutoryExtensionPeriods ≤ e.periodsSinceCredit + 1

inductive Question where
  | certificate (b : Batch)
  | claim (q : Return)
  | balance (e : Carry)
  | boardReport
  deriving Repr, ToJson, FromJson

inductive Result where
  | certificate (duties : RequiredReceipt)
  | allowed (q : Claim)
  | balance (p : Posting)
  | utilizationOfBothCreditsValueCountyMonthToLegislatureGov9795 (deadline : Date)
  deriving Repr, ToJson, DecidableEq

def pricing := "核实数量、证明字段和捐赠月同级批发价格。同品当月仅售其他等级时须核适用价格"
def dates := "核实 2025 税期和每项捐赠日期，或原获准年度、已用期数和法定顺延"
def timely (q : Return) := q.originalReturn && q.submitted.stamp ≤ q.extendedDeadline.stamp

def calculate : Question → Outcome Result
  | .certificate b => requireFacts (salesYear b.donationDate) dates (.ordinary (.certificate (duties b)))
  | .claim q => requireFacts (yearOK q) dates <|
      if timely q then finding pricing ((aggregate q.batchesClaimed).map (fun v => .allowed (claimed q v)))
      else .outside
  | .balance e => requireFacts (outstanding e) dates
      (.ordinary (.balance (post (grant e.unconvertedUnusedDollars (some (7+e.statutoryExtensionPeriods)))
        e.availableTaxDollars e.periodsSinceCredit)))
  | .boardReport => .ordinary (.utilizationOfBothCreditsValueCountyMonthToLegislatureGov9795 ⟨2025,12,1⟩)

def Terms (q : Question) (y : Outcome Result) :=
  match q with
  | .certificate b => Supported (salesYear b.donationDate) dates
      (∃ d, Duties b d ∧ y = Outcome.ordinary (Result.certificate d)) y
  | .claim x => Supported (yearOK x) dates
      (if x.originalReturn ∧ x.submitted.stamp ≤ x.extendedDeadline.stamp then
        Finding pricing (fun a => ∃ v z, Prices x.batchesClaimed v ∧ Allowance x v z ∧ a = Result.allowed z) y
       else y = Outcome.outside) y
  | .balance e => Supported (outstanding e) dates
      (∃ p, FilmDates.Posts e.unconvertedUnusedDollars e.availableTaxDollars
        (7+e.statutoryExtensionPeriods) e.periodsSinceCredit p ∧ y = Outcome.ordinary (Result.balance p)) y
  | .boardReport => y = Outcome.ordinary
      (Result.utilizationOfBothCreditsValueCountyMonthToLegislatureGov9795 ⟨2025,12,1⟩)

theorem donor_in_2025 (x : Question) (y : Outcome Result) : calculate x = y ↔ Terms x y := by
  cases x with
  | boardReport => simp [calculate,Terms,eq_comm]
  | certificate b =>
    apply supported Iff.rfl
    simp [←records,eq_comm]
  | balance e =>
    apply supported Iff.rfl
    simp [←FilmDates.post_balance,eq_comm]
  | claim q =>
    apply supported Iff.rfl
    have ht : timely q ↔ q.originalReturn ∧ q.submitted.stamp ≤ q.extendedDeadline.stamp := by simp [timely]
    by_cases h : timely q
    · simp only [←ht,h,↓reduceIte]
      apply found
      intro a
      rw [Option.map_eq_some_iff]
      simp [←total_price,←earned_fifteen,eq_comm]
    · simp only [←ht,h]
      exact eq_comm

def apples : Batch := ⟨⟨2025,5,9⟩,.produce,true,true,true,false,true,3000,
  [⟨100,10000⟩,⟨50,8000⟩],true,some 300,⟨true,certificateItems false,false⟩⟩
def return2025 : Return :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,true,⟨2026,4,5⟩,⟨2026,4,15⟩,[apples],100⟩
def donation := rule Terms calculate donor_in_2025 (.claim return2025)

theorem records_and_price :
    qualifies apples ∧
    ¬qualifies {apples with plantedManagedAndHarvested := false, grewRaisedHarvestedPackedOrProcessed := true} ∧
    worth {apples with likeGradeWholesale := []} = none ∧
    calculate (.claim return2025) = .ordinary (.allowed ⟨360000,1,540,⟨100,440,0⟩⟩) ∧
    calculate (.balance ⟨⟨2018,1,1⟩,7,0,150,120⟩) = .ordinary (.balance ⟨120,0,30⟩) := by
  decide +kernel
end TaxLaw.CheckCorporate.ProduceDates
