import TaxCode.Individual.Household

/-! FTB 2025 Form 540 line 31. Inputs and final outputs are whole dollars.
    The published base is in cents and the marginal rate in thousandths. -/
namespace California
open TaxCode.Individual (Filing)

/-- Nonnegative part; losses remain signed up to the line requiring this floor. -/
def pos (x : Int) := max 0 x

/-- Nearest whole unit, for nonnegative numerators and positive denominators. -/
def nearest (n d : Int) := (n + d / 2) / d

def percent (x pct : Int) := nearest (x * pct) 100
def portion (x per10000 : Int) := nearest (x * per10000) 10000
def share (part whole : Int) :=
  if whole ≤ 0 then 0 else min 10000 (nearest (pos part * 10000) whole)

structure Band where
  lower : Int
  base : Int
  rate : Int
  deriving DecidableEq, Repr

-- RTC 17041
def bands : Filing → List Band
  | .single | .mfs =>
    [⟨742953,7221984,123⟩, ⟨445771,3863827,113⟩, ⟨371479,3098619,103⟩,
     ⟨72724,320197,93⟩, ⟨57542,198741,80⟩, ⟨41452,102201,60⟩,
     ⟨26264,41449,40⟩, ⟨11079,11079,20⟩, ⟨0,0,10⟩]
  | .mfj | .qss =>
    [⟨1485906,14443965,123⟩, ⟨891542,7727652,113⟩, ⟨742958,6197237,103⟩,
     ⟨145448,640394,93⟩, ⟨115084,397482,80⟩, ⟨82904,204402,60⟩,
     ⟨52528,82898,40⟩, ⟨22158,22158,20⟩, ⟨0,0,10⟩]
  | .hoh =>
    [⟨1010417,9747291,123⟩, ⟨606251,5180215,113⟩, ⟨505208,4139472,103⟩,
     ⟨98990,361645,93⟩, ⟨83805,240165,80⟩, ⟨67716,143631,60⟩,
     ⟨52530,82887,40⟩, ⟨22173,22173,20⟩, ⟨0,0,10⟩]

def Band.tax (b : Band) (x : Int) :=
  (b.base + ((x - b.lower) * b.rate + 5) / 10 + 50) / 100

def schedule (rows : List Band) (x : Int) : Int :=
  match rows with
  | [] => 0
  | b :: rest => if x > b.lower then b.tax x else schedule rest x

/-- Equivalent representatives for all 1,001 inclusive FTB tax-table intervals.
    The last interval, 99,951–100,000, has only 50 entries. -/
def taxInput (x : Int) :=
  if x ≤ 100000 then max 0 (min 99975 (((x + 49) / 100) * 100)) else x

-- RTC 17041 17045 17048
def regularTax (f : Filing) (taxable : Int) := schedule (bands f) (taxInput taxable)

theorem above_table (f : Filing) (x : Int) (h : 100000 < x) :
    regularTax f x = schedule (bands f) x := by
  simp [regularTax, taxInput, show ¬ x ≤ 100000 by omega]

-- RTC 17043
def behavioralHealth (taxable : Int) := (pos (taxable - 1000000) + 50) / 100

theorem health_zero (t : Int) (h : t ≤ 1000000) : behavioralHealth t = 0 := by
  unfold behavioralHealth pos; omega

theorem health_step (t : Int) (h : 1000000 ≤ t) :
    behavioralHealth (t+100) = behavioralHealth t + 1 := by
  unfold behavioralHealth pos; omega

theorem input_monotone {x y : Int} (h : x ≤ y) : taxInput x ≤ taxInput y := by
  unfold taxInput; split <;> split <;> omega

theorem band_monotone (b : Band) (hr : 0 ≤ b.rate) {x y : Int} (h : x ≤ y) :
    b.tax x ≤ b.tax y := by
  have hm := Int.mul_le_mul_of_nonneg_right (show x-b.lower ≤ y-b.lower by omega) hr
  unfold Band.tax; omega

def continuousSteps : List Band → Bool
  | [] => true
  | b :: rest => decide (0 ≤ b.rate ∧ schedule rest b.lower ≤ b.tax (b.lower+1))
      && continuousSteps rest

theorem schedule_monotone (rs : List Band) (ok : continuousSteps rs = true) :
    ∀ {x y : Int}, x ≤ y → schedule rs x ≤ schedule rs y := by
  induction rs with
  | nil => intro x y _; simp [schedule]
  | cons b bs ih =>
    simp only [continuousSteps, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro x y h
    simp only [schedule]
    by_cases hx : x > b.lower
    · have hy : y > b.lower := by omega
      simpa [hx, hy] using band_monotone b ok.1.1 h
    by_cases hy : y > b.lower
    · have h1 := ih ok.2 (show x ≤ b.lower by omega)
      have h2 := band_monotone b ok.1.1 (show b.lower+1 ≤ y by omega)
      simp only [ite_eq_right hx, ite_eq_left hy]
      omega
    · simpa [hx, hy] using ih ok.2 h

theorem regular_monotone (f : Filing) {x y : Int} (h : x ≤ y) :
    regularTax f x ≤ regularTax f y := by
  have ok : continuousSteps (bands f) = true := by cases f <;> decide +kernel
  exact schedule_monotone _ ok (input_monotone h)

theorem ftb_joint_example : regularTax .mfj 125000 = 4768 := by decide +kernel

/-- The fields on the right come from the published table, independent of bands. -/
structure TaxRow where
  low : Int
  high : Int
  x : Int
  y : Int
  z : Int

def TaxRow.amount (r : TaxRow) : Filing → Int
  | .single | .mfs => r.x
  | .mfj | .qss => r.y
  | .hoh => r.z

def TaxRow.correct (r : TaxRow) : Bool :=
  decide (taxInput r.low = taxInput r.high ∧
    regularTax .single r.low = r.x ∧ regularTax .mfj r.low = r.y ∧
    regularTax .hoh r.low = r.z)

theorem row_correct (r : TaxRow) (h : r.correct = true) (f : Filing) (x : Int)
    (lo : r.low ≤ x) (hi : x ≤ r.high) : regularTax f x = r.amount f := by
  simp only [TaxRow.correct, decide_eq_true_eq] at h
  have a := input_monotone lo
  have b := input_monotone hi
  have eq : taxInput x = taxInput r.low := by omega
  unfold regularTax
  rw [eq]
  cases f with
  | single | mfs => exact h.2.1
  | mfj | qss => exact h.2.2.1
  | hoh => exact h.2.2.2

def checkRows (first past : Int) : List TaxRow → Bool
  | [] => first == past
  | r :: tail => decide (r.low = first ∧ r.low ≤ r.high ∧ r.correct = true)
      && checkRows (r.high+1) past tail

def listedTax (f : Filing) (x : Int) : List TaxRow → Option Int
  | [] => none
  | r :: tail => if r.low ≤ x ∧ x ≤ r.high then some (r.amount f) else listedTax f x tail

theorem listedTax_eq (rows : List TaxRow) (first past : Int)
    (ok : checkRows first past rows = true) (f : Filing) (x : Int)
    (lo : first ≤ x) (hi : x < past) : listedTax f x rows = some (regularTax f x) := by
  induction rows generalizing first with
  | nil => simp [checkRows] at ok; omega
  | cons r rs ih =>
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at ok
    have low : r.low ≤ x := by omega
    by_cases high : x ≤ r.high
    · rw [row_correct r ok.1.2.2 f x low high]
      simp [listedTax, low, high]
    · simpa [listedTax, high] using ih (r.high+1) ok.2 (by omega)

structure Segment (first past : Int) where
  rows : List TaxRow
  valid : checkRows first past rows = true

theorem rows_join (xs ys : List TaxRow) (a b c : Int)
    (h : checkRows a b xs = true) (k : checkRows b c ys = true) :
    checkRows a c (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil => simp [checkRows] at h; simpa [h]
  | cons r rs ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    simp only [List.cons_append, checkRows, Bool.and_eq_true]
    exact ⟨h.1, ih _ h.2⟩

def Segment.join {a b c} (s : Segment a b) (t : Segment b c) : Segment a c :=
  ⟨s.rows ++ t.rows, rows_join _ _ _ _ _ s.valid t.valid⟩

end California
