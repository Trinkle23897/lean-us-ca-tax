import TaxLaw.AbroadPartner
namespace TaxLaw.Withheld
open SourceReading Lean

-- Annual totals already aggregate common-control employers. The
-- optional flat method below $1m requires regular wage withholding
-- in this or the previous calendar year and separate identification.
structure ExtraPay where
  earlierSupplemental : Nat
  now : Nat
  regularWithholdingCurrentOrPrior : Bool
  eligibleFlatSeparateAndChosenBoth : Bool
  stockOptionOrBonus : Bool
  deriving Repr, ToJson, FromJson
def lowBand (v : ExtraPay) := min v.now (1000000-v.earlierSupplemental)
def flat (v : ExtraPay) := v.eligibleFlatSeparateAndChosenBoth &&
  (lowBand v == 0 || v.regularWithholdingCurrentOrPrior)
def extraUS (v : ExtraPay) :=
  22*lowBand v+37*(v.now-lowBand v)
def extraCA (v : ExtraPay) := cents v.now (if v.stockOptionOrBonus then 1023 else 660)
def payroll : Article "US:3402" := ⟨direct flat extraUS⟩
def extraPay : Article "CA:18663" :=
  ⟨direct ExtraPay.eligibleFlatSeparateAndChosenBoth extraCA⟩
def employerDue : Article "US:3403" :=
  ⟨direct (fun a : Agent => a.required > 0) (fun a => (a.required,min a.required a.properlyRemitted))⟩
theorem marginal_excess (v : ExtraPay) (previous : v.earlierSupplemental ≥ 1000000) :
    extraUS v = 37*v.now := by simp [extraUS,lowBand,Nat.sub_eq_zero_of_le previous]

structure Backup where
  amount : Nat
  reportableUS : Bool
  reportableHere : Bool
  interestOrDividend : Bool
  ordinaryInstitutionLoanRelease : Bool
  idMissingOrIncorrectNotice : Bool
  underreportNoticeOrCertificationFailure : Bool
  withinRequiredPeriodNotExcepted : Bool
  alsoHereRequiredCents : Nat
  deriving Repr, ToJson, FromJson
def mustBackup (q : Backup) :=
  q.withinRequiredPeriodNotExcepted && (q.idMissingOrIncorrectNotice ||
    (q.interestOrDividend && q.underreportNoticeOrCertificationFailure))
def mustBackupCA (q : Backup) :=
  mustBackup q && q.reportableHere && !q.interestOrDividend && !q.ordinaryInstitutionLoanRelease
def localBackup (q : Backup) :=
  if mustBackupCA q then 7*q.amount else q.alsoHereRequiredCents
def federalBackup : Article "US:3406" :=
  ⟨direct (fun q => q.reportableUS && mustBackup q) (fun q => 24*q.amount)⟩
def caBackup : Article "CA:18664" :=
  ⟨direct mustBackupCA (fun q => (localBackup q,true))⟩
def requestIdentification : Article "CA:18661" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2) (fun _ => ["name","address","TIN"])⟩
def changes : Article "CA:18665" :=
  ⟨direct (fun _ : Nat × Nat × Option Nat => true)
    (fun (chaptered,effective,specific) => specific.getD (max (chaptered+1) effective))⟩
def withholdingCertificate : Article "CA:18667" :=
  ⟨direct (fun _ : Bool × Bool × Bool => true) (fun (invalid,disagrees,reviewDone) =>
      (true,invalid,invalid && disagrees,reviewDone))⟩
theorem substitutes (q : Backup) (h : mustBackupCA q) :
    localBackup q = 7*q.amount := by simp [localBackup,h]

structure Financed where
  nonemployerPaysDirect : Bool
  fundsSpecificallyWithNotice : Bool
  funds : Nat
  requiredWithInterestCents : Nat
  unpaidWithInterestCents : Nat
  paidByThirdPartyCents : Nat
def supplier (q : Financed) :=
  if q.nonemployerPaysDirect then q.requiredWithInterestCents
  else if q.fundsSpecificallyWithNotice then min q.unpaidWithInterestCents (25*q.funds) else 0
def supplierRule := direct (fun z : Financed => z.nonemployerPaysDirect || z.fundsSpecificallyWithNotice)
   (fun z => (supplier z,min (supplier z) z.paidByThirdPartyCents))
def federalSupplier : Article "US:3505" := ⟨supplierRule⟩
def localSupplier : Article "CA:18677" := ⟨supplierRule⟩
theorem funds_cap (x : Financed) (p : x.nonemployerPaysDirect = false) :
    supplier x ≤ 25*x.funds := by simp only [supplier,p,Bool.false_eq_true,↓reduceIte]; split <;> omega
end TaxLaw.Withheld
