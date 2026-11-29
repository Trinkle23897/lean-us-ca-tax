import TaxLaw.SmallTender
namespace TaxLaw.Preparers
open SourceReading Procedure Merchants Lean
inductive Window where
  | noneNeeded | days30 | byAugust | laterOrUncorrected
  deriving Repr,DecidableEq,ToJson,FromJson
inductive AmountBasis where
  | other | percentage5 | floorOnly | cashReturn6050I | contractValue
  deriving Repr,DecidableEq,ToJson,FromJson
structure Fault where
  count : Nat
  intentionalDisregard : Bool
  basis : AmountBasis
  affectedDollarsPerEntry : Nat
  reasonableCauseNotWillful : Bool
  timelyAllButAmountErrors : Bool
  maximumSingleErrorCents : Nat
  maximumSingleWithholdingErrorCents : Nat
  electedCorrectionOrException : Bool
  correction : Window
  numberIndependentlyAllocated6721c1Or6722c1 : Nat
  deriving Repr,ToJson,FromJson
def harmless (x : Fault) :=
  x.timelyAllButAmountErrors && x.maximumSingleErrorCents ≤ 10000 &&
    x.maximumSingleWithholdingErrorCents ≤ 2500 && !x.electedCorrectionOrException
def chargeable (x : Fault) :=
  if x.reasonableCauseNotWillful || x.correction == .noneNeeded then 0
  else if x.intentionalDisregard then x.count
  else if harmless x then 0 else x.count - x.numberIndependentlyAllocated6721c1Or6722c1
theorem election_matters (x : Fault) (h : x.electedCorrectionOrException) :
    harmless x = false := by simp [harmless,h]
def deliberate (statement : Bool) (f : Fault) :=
  let n := f.affectedDollarsPerEntry
  let floor := 68000
  match f.basis with
  | .other | .contractValue => max floor (10*n)
  | .percentage5 => max floor (5*n)
  | .floorOnly => floor
  | .cashReturn6050I => if statement then max floor (10*n)
      else max 3415000 (100*min n 136500)
def category (period : Window) (xs : List Fault) :=
  ((xs.filter (fun t => t.correction == period && !t.intentionalDisregard)).map chargeable).sum
structure Annual where
  smallReceiptsRule : Bool
  countAllRequired : Nat
  failures : List Fault
  filingDue2026AllocationsAndAllCategoriesEstablished : Bool
  deriving Repr,ToJson,FromJson
def normalLimit (small : Bool) := if small then 1366000 else 4098500
def totalNormal (x : Annual) :=
  let small := x.smallReceiptsRule
  let q := x.failures
  min (normalLimit small)
   (min (if small then 239000 else 683000) (60*category .days30 q)
    +min (if small then 683000 else 2049000) (130*category .byAugust q)
    +340*category .laterOrUncorrected q)
def totalDisregard (statement : Bool) (x : Annual) :=
  ((x.failures.filter (·.intentionalDisregard)).map (fun f => chargeable f * deliberate statement f)).sum
def amountCents (statement : Bool) (x : Annual) := 100*totalNormal x+totalDisregard statement x
theorem extra_not_capped (b : Bool) (x : Annual) :
    totalDisregard b x ≤ amountCents b x ∧
    amountCents b x - totalDisregard b x ≤ 100*normalLimit x.smallReceiptsRule := by
  have h : totalNormal x ≤ normalLimit x.smallReceiptsRule := by apply Nat.min_le_left
  unfold amountCents; omega
def countExempt (required : Nat) := max 10 (required / 200)
def consistent (x : Annual) :=
  x.filingDue2026AllocationsAndAllCategoriesEstablished &&
    (x.failures.map Fault.count).sum ≤ x.countAllRequired &&
    (x.failures.map Fault.numberIndependentlyAllocated6721c1Or6722c1).sum ≤ countExempt x.countAllRequired &&
    x.failures.all (fun f =>
      let h := f.numberIndependentlyAllocated6721c1Or6722c1
      !(f.reasonableCauseNotWillful && f.intentionalDisregard) && h ≤ f.count &&
        (h == 0 || (!f.intentionalDisregard && !f.reasonableCauseNotWillful &&
        !harmless f && (f.correction == .days30 || f.correction == .byAugust))))
def toIRS : Article "US:6721" := ⟨direct consistent (amountCents false)⟩
def toPayee : Article "US:6722" := ⟨direct consistent (amountCents true)⟩
end TaxLaw.Preparers
