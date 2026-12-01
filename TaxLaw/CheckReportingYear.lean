import TaxLaw.StatutoryCheck
import TaxLaw.PreparerDuties
import TaxLaw.AttachedAssets
import California.Nominal

namespace TaxLaw.CheckReportingYear
open Lean StatutoryCheck
open California (Date)

structure Medium where
  evaluated : Date
  federalDuty6011e : Bool
  oldDutyIgnoringLastSentence6011e2 : Bool
  incomeTaxReturnOfEstateOrTrust : Bool
  reasonableCostConsidered : Bool
  wouldCompelAdditionalInformation : Bool
  deriving Repr, ToJson, FromJson

structure Authority where
  mayRequireOnTheseTerms : Bool
  copyOfSimilarFederalFilingSuffices : Bool
  deriving Repr, ToJson, DecidableEq

def permitted (q : Medium) :=
  (if q.evaluated.stamp < 20251001 then q.oldDutyIgnoringLastSentence6011e2 else q.federalDuty6011e) &&
    !q.incomeTaxReturnOfEstateOrTrust && q.reasonableCostConsidered && !q.wouldCompelAdditionalInformation

def machine (q : Medium) : Outcome Authority :=
  if !q.evaluated.valid then .needs "Check the procedural date."
  else if q.evaluated.year < 2025 then .outside else .ordinary ⟨permitted q,true⟩

def Permitted (q : Medium) :=
  q.reasonableCostConsidered ∧ ¬q.wouldCompelAdditionalInformation ∧ ¬q.incomeTaxReturnOfEstateOrTrust ∧
   (if q.evaluated.stamp ≥ 20251001 then q.federalDuty6011e else q.oldDutyIgnoringLastSentence6011e2)

def Regulation (q : Medium) (v : Outcome Authority) :=
  (¬q.evaluated.valid ∧ v = .needs "Check the procedural date.") ∨ (q.evaluated.valid ∧
    ((q.evaluated.year < 2025 ∧ v = .outside) ∨ (2025 ≤ q.evaluated.year ∧
      ∃ must, (must = true ↔ Permitted q) ∧ v = .ordinary ⟨must,true⟩)))

theorem protection (q : Medium) (v : Outcome Authority) : machine q = v ↔ Regulation q v := by
  have p : permitted q ↔ Permitted q := by
    simp [permitted,Permitted]
    grind
  simp only [Regulation,← p,machine]
  cases permitted q <;> simp <;> grind

def medium := rule Regulation machine protection ⟨⟨2025,10,1⟩,true,false,true,true,false⟩

structure Instrument where
  commercialPaperCents : Nat
  issuedByGovernmentAndTreatedForFees : Bool
  wagesWithheldAndTreatedForFees : Bool
  presentedByMakerOnMakersAccount : Bool
  deriving Repr, ToJson, FromJson

def reportable (e : Instrument) :=
  !(e.presentedByMakerOnMakersAccount || e.issuedByGovernmentAndTreatedForFees || e.wagesWithheldAndTreatedForFees)

structure Cashing where
  civil178931CheckCashingBusiness : Bool
  samePersonIn2025 : List Instrument
  deriving Repr, ToJson, FromJson

structure Filing where
  eligibleCents : Nat
  identificationAmountAndDatesToFTB : Bool
  nominal : Date
  holidayAdjusted : Date
  deriving Repr, ToJson, DecidableEq

def total (q : Cashing) := ((q.samePersonIn2025.filter reportable).map Instrument.commercialPaperCents).sum

def file (q : Cashing) : Outcome Filing :=
  let n := total q
  if q.civil178931CheckCashingBusiness && n > 1000000 then
    .ordinary ⟨n,true,⟨2026,3,31⟩,⟨2026,4,1⟩⟩ else .outside

def included : List Instrument → Nat
  | [] => 0
  | k :: ks =>
    let n := if k.issuedByGovernmentAndTreatedForFees || k.wagesWithheldAndTreatedForFees ||
      k.presentedByMakerOnMakersAccount then 0 else k.commercialPaperCents
    n + included ks

theorem total_for_year (xs : List Instrument) :
    ((xs.filter reportable).map Instrument.commercialPaperCents).sum = included xs := by
  induction xs with
  | nil => rfl
  | cons h rest ih =>
    rw [included]
    by_cases exempt : reportable h <;> simp [exempt,ih]
    all_goals simp [reportable] at exempt; grind

def Required (q : Cashing) (y : Outcome Filing) :=
  let n := included q.samePersonIn2025
  let due := California.Statute.plusDays 90 ⟨2025,12,31⟩
  (q.civil178931CheckCashingBusiness ∧ n > 10000 * 100 ∧
    y = .ordinary ⟨n,true,due,California.Statute.plusDays 1 due⟩) ∨
  ((¬q.civil178931CheckCashingBusiness ∨ n ≤ 10000 * 100) ∧ y = .outside)

set_option maxRecDepth 8000 in
theorem calendar_year (q : Cashing) (y : Outcome Filing) : file q = y ↔ Required q y := by
  have endDate : California.Statute.plusDays 90 ⟨2025,12,31⟩ = ⟨2026,3,31⟩ := by decide +kernel
  have moved : California.Statute.plusDays 1 ⟨2026,3,31⟩ = ⟨2026,4,1⟩ := by decide +kernel
  simp [file,total,total_for_year,Required,endDate,moved]
  grind

def cashier := rule Required file calendar_year
  ⟨true,[⟨700000,false,false,false⟩,⟨300001,false,false,false⟩,⟨952201,true,false,false⟩]⟩

structure Installment where
  bankArticleThree : Bool
  liabilityOnFiledReturn : Option Nat
  liabilityIfNoReturn : Nat
  applicableInstallmentPercent : Nat
  paidByDeadline : Nat
  deriving Repr, ToJson, FromJson

private def review : Outcome Nat := .needs "Verify the old bank cross-reference and the installment percentage."

def underpaid (q : Installment) : Outcome Nat :=
  if q.bankArticleThree || q.applicableInstallmentPercent > 100 then review
  else
    let tax := q.liabilityOnFiledReturn.getD q.liabilityIfNoReturn
    .ordinary ((tax*q.applicableInstallmentPercent+50)/100 - q.paidByDeadline)

def Shortfall (q : Installment) (y : Outcome Nat) :=
  let simple := ¬q.bankArticleThree ∧ q.applicableInstallmentPercent ≤ 100
  let liability := match q.liabilityOnFiledReturn with
    | some n => n
    | none => q.liabilityIfNoReturn
  let due := (liability*q.applicableInstallmentPercent+50)/100
  (¬simple ∧ y = review) ∨ (simple ∧ ∃ n, n+q.paidByDeadline = max q.paidByDeadline due ∧ y = .ordinary n)

theorem prior_wording (q : Installment) (y : Outcome Nat) :
    underpaid q = y ↔ Shortfall q y := by
  have positive (n due : Nat) : n+q.paidByDeadline = max q.paidByDeadline due ↔ n = due - q.paidByDeadline := by omega
  simp only [Shortfall,positive]
  cases h : q.liabilityOnFiledReturn <;> simp [underpaid,h] <;> grind

def payment : Installment := ⟨false,some 100000,111000,30,26000⟩
def company := rule Shortfall underpaid prior_wording payment
theorem old_bank_exception :
    underpaid payment = .ordinary 4000 ∧
    underpaid {payment with bankArticleThree := true} = review := by decide +kernel

structure Foreign where
  domesticReportingCorporation : Bool
  foreignHolderVoteBP : Nat
  foreignHolderValueBP : Nat
  relevantRelatedTransactionOrRecordDuty : Bool
  failureAfterCause : Bool
  daysContinuingAfterFTBNotice : Option Nat
  deriving Repr, ToJson, FromJson

def recognized (p : Foreign) :=
  p.domesticReportingCorporation && (p.foreignHolderVoteBP ≥ 2500 || p.foreignHolderValueBP ≥ 2500) &&
    p.relevantRelatedTransactionOrRecordDuty

def charge (p : Foreign) : Outcome Nat :=
  if !recognized p then .outside else .ordinary (Preparers.computed 10000 none
     ⟨true,true,p.failureAfterCause,p.daysContinuingAfterFTBNotice⟩)

def Records (p : Foreign) (v : Outcome Nat) :=
  let required := p.domesticReportingCorporation ∧ p.relevantRelatedTransactionOrRecordDuty ∧
    2500 ≤ max p.foreignHolderVoteBP p.foreignHolderValueBP
  let days := p.daysContinuingAfterFTBNotice.getD 0
  let add := if days ≤ 90 then 0 else 1 + (days-91)/30
  (¬required ∧ v = .outside) ∨ (required ∧ v = .ordinary (if p.failureAfterCause then 10000*(1+add) else 0))

set_option maxRecDepth 6000 in
theorem continuing (p : Foreign) (v : Outcome Nat) : charge p = v ↔ Records p v := by
  have required : recognized p ↔ (p.domesticReportingCorporation ∧ p.relevantRelatedTransactionOrRecordDuty ∧
      2500 ≤ max p.foreignHolderVoteBP p.foreignHolderValueBP) := by
    simp [recognized]
    grind
  have amount (d : Nat) : 10000 + ((d-90+29)/30)*10000 =
      10000*(1+if d ≤ 90 then 0 else 1+(d-91)/30) := by split <;> omega
  simp only [Records,←required,charge]
  cases recognized p <;> cases p.failureAfterCause <;>
    simp [Preparers.computed,Preparers.active,Preparers.periods,amount] <;> exact eq_comm

def owner : Foreign := ⟨true,2400,2500,true,true,some 91⟩
def ownership := rule Records charge continuing owner

theorem day_ninety :
    charge {owner with daysContinuingAfterFTBNotice := some 90} = .ordinary 10000 ∧
    charge owner = .ordinary 20000 := by decide +kernel
end TaxLaw.CheckReportingYear
