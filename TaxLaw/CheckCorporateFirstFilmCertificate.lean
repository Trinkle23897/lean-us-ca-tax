import TaxLaw.CheckCorporateFilmCarryDates
import TaxLaw.FilmCredit

namespace TaxLaw.CheckCorporate.FourthFilm
open Lean StatutoryCheck Incentives
open California (Date)

inductive Right where
  | direct | assigned | passThrough | purchased
  deriving Repr, DecidableEq, ToJson, FromJson

structure Election where
  originalReturn : Bool
  prescribedForm3541PartIV : Bool
  filed : Date
  dueWithExtensions : Date
  deriving Repr, ToJson, FromJson

structure Statement where
  taxYearStart : Date
  taxYearStopExclusive : Date
  certificateDate : Option Date
  certificateDollars : Nat
  taxpayerGrossCreditDollars : Nat
  transferredOnLines10And12bDollars : Nat
  source : Right
  election : Option Election
  taxFor3541Line21Dollars : Nat
  regularIncomeCapacityDollars : Nat
  previousGroupCreditsDollars : Nat
  otherAmountsDueCents : Nat
  deriving Repr, ToJson, FromJson

def records (q : Statement) :=
  salesYear q.taxYearStart && q.taxYearStopExclusive.valid && q.taxYearStart.stamp < q.taxYearStopExclusive.stamp &&
  q.certificateDate.all (fun d => d.valid && 20250701 ≤ d.stamp) &&
  q.election.all (fun e => e.filed.valid && e.dueWithExtensions.valid &&
    q.taxYearStopExclusive.stamp ≤ e.filed.stamp &&
    q.certificateDate.all (fun d => d.stamp ≤ e.filed.stamp)) &&
  q.transferredOnLines10And12bDollars ≤ q.taxpayerGrossCreditDollars &&
  (q.election.isNone || q.transferredOnLines10And12bDollars ≤ q.taxFor3541Line21Dollars) &&
  q.taxpayerGrossCreditDollars ≤ q.certificateDollars && q.previousGroupCreditsDollars ≤ 5000000

def originalYear (q : Statement) :=
  q.certificateDate.any fun d => q.taxYearStart.stamp ≤ d.stamp && d.stamp < q.taxYearStopExclusive.stamp

def Issued (q : Statement) :=
  ∃ d, q.certificateDate = some d ∧ d.stamp < q.taxYearStopExclusive.stamp ∧ q.taxYearStart.stamp ≤ d.stamp

def refundable (q : Statement) :=
  q.taxpayerGrossCreditDollars > q.taxFor3541Line21Dollars && q.source != .purchased && q.election.any fun e =>
    e.originalReturn && e.prescribedForm3541PartIV && e.filed.stamp ≤ e.dueWithExtensions.stamp

def Elects (q : Statement) :=
  (∃ e, q.election = some e ∧ e.filed.stamp ≤ e.dueWithExtensions.stamp ∧
    e.originalReturn ∧ e.prescribedForm3541PartIV) ∧ q.source ≠ .purchased ∧
  q.taxFor3541Line21Dollars < q.taxpayerGrossCreditDollars

theorem year_and_election (q : Statement) :
    (originalYear q ↔ Issued q) ∧ (refundable q ↔ Elects q) := by
  constructor
  · cases h : q.certificateDate <;> simp [originalYear,Issued,h,and_comm]
  · cases h : q.election <;> simp [refundable,Elects,h] <;> grind

structure FirstPayment where
  planAsOf2025Election : Stream
  offsetOtherLiabilityCents : Nat
  cashRefundCents : Nat
  capDeferredTo2027Cents : Nat
  futureScheduledCents : Nat
  deriving Repr, ToJson, DecidableEq

def payment (excessDollars roomCents otherDue : Nat) :=
  let plan := payments .form2025 excessDollars
  let payable := min roomCents plan.annualCents
  let applied := min otherDue payable
  FirstPayment.mk plan applied (payable-applied) (plan.annualCents-payable)
    (plan.aggregateCents-plan.annualCents)

def Paid (excessDollars roomCents otherDue : Nat) (v : FirstPayment) :=
  let t := v.planAsOf2025Election
  let due := v.cashRefundCents + v.offsetOtherLiabilityCents
  t.years = 5 ∧ t.aggregateCents = 90*excessDollars ∧
  t.aggregateCents + t.forfeitedCents = 100*excessDollars ∧ 5*t.annualCents = t.aggregateCents ∧
  v.futureScheduledCents + t.annualCents = t.aggregateCents ∧
  due ≤ roomCents ∧ due + v.capDeferredTo2027Cents = t.annualCents ∧
  (0 < v.capDeferredTo2027Cents → due = roomCents) ∧
  v.offsetOtherLiabilityCents ≤ otherDue ∧ (0 < v.cashRefundCents → v.offsetOtherLiabilityCents = otherDue)

theorem refund_fractions (x r o : Nat) (v : FirstPayment) :
    payment x r o = v ↔ Paid x r o v := by
  rcases v with ⟨⟨t,s,a,f⟩,b,c,d,n⟩
  simp only [payment,Paid,FirstPayment.mk.injEq,Stream.mk.injEq,payments]
  omega

structure CertificateUse where
  incomeTaxOffsetDollars : Nat
  amountStoppedOnlyByCapDollars : Nat
  ordinaryCarryDollars : Nat
  carryPeriods : Nat
  irrevocablePlan : Option FirstPayment
  deriving Repr, ToJson, DecidableEq

/-- Line 21 already contains the amounts on lines 10 and 12b. They
reduce the year's gross credit but do not offset the holder's own income tax. -/
def retained (q : Statement) := q.taxpayerGrossCreditDollars-q.transferredOnLines10And12bDollars
def direct (q : Statement) := q.taxFor3541Line21Dollars-q.transferredOnLines10And12bDollars

theorem line_twenty_two (q : Statement)
    (h : q.transferredOnLines10And12bDollars ≤ q.taxFor3541Line21Dollars) :
    retained q - min (retained q) (direct q) = q.taxpayerGrossCreditDollars-q.taxFor3541Line21Dollars := by
  unfold retained direct
  omega

def account (q : Statement) :=
  let tax := if refundable q then direct q else q.regularIncomeCapacityDollars
  let spend := min (retained q) tax
  let excess := retained q - spend
  let room := 5000000-q.previousGroupCreditsDollars
  let used := min spend room
  let stop := spend-used
  if refundable q then
    CertificateUse.mk used stop 0 0 (some (payment excess ((room-used)*100) q.otherAmountsDueCents))
  else
    CertificateUse.mk used stop (retained q - used) (if stop > 0 then 10 else 9) none

def FirstUse (q : Statement) (v : CertificateUse) :=
  let tax := if refundable q then direct q else q.regularIncomeCapacityDollars
  let spend := min (retained q) tax
  let room := 5000000-q.previousGroupCreditsDollars
  v.incomeTaxOffsetDollars = min spend room ∧
    v.incomeTaxOffsetDollars + v.amountStoppedOnlyByCapDollars = spend ∧
    match v.irrevocablePlan with
    | none => ¬Elects q ∧ v.ordinaryCarryDollars + v.incomeTaxOffsetDollars = retained q ∧
        v.carryPeriods = (if spend > room then 10 else 9)
    | some a => Elects q ∧ v.ordinaryCarryDollars = 0 ∧ v.carryPeriods = 0 ∧
        Paid (retained q - spend) ((room-v.incomeTaxOffsetDollars)*100) q.otherAmountsDueCents a

theorem certificate_use (q : Statement) (v : CertificateUse) : account q = v ↔ FirstUse q v := by
  have r := (year_and_election q).2
  rcases v with ⟨a,b,c,d,p⟩
  cases p <;> by_cases el : refundable q <;>
    simp [account,FirstUse,←r,el,←refund_fractions] <;> grind

def needed := "提供 2025 税期、CFC 证书及所属份额、及时原报表和其他抵免次序"
def otherLimit := "核 4.0 退税选择中直接抵税部分超限时其他限制、表 3870 及共同上限的处理"
def separate (q : Statement) :=
  let offset := min (retained q) (direct q)
  !originalYear q || !refundable q ||
    (offset ≤ q.regularIncomeCapacityDollars && offset + q.previousGroupCreditsDollars ≤ 5000000)

def firstYear (q : Statement) :=
  requireFacts (records q) needed <| requireFacts (separate q) otherLimit <|
    assess (originalYear q) (refundable q) (account q)

def Terms (q : Statement) (y : Outcome CertificateUse) :=
  Supported (records q) needed
    (Supported (Issued q → Elects q →
      min (retained q) (direct q) ≤ q.regularIncomeCapacityDollars ∧
      min (retained q) (direct q) + q.previousGroupCreditsDollars ≤ 5000000)
      otherLimit (Determination (Issued q) (Elects q) (FirstUse q) y) y) y

theorem effective_year_refund (q : Statement) (y : Outcome CertificateUse) :
    firstYear q = y ↔ Terms q y := by
  obtain ⟨a,b⟩ := year_and_election q
  apply supported Iff.rfl
  apply supported
  · simp [separate,←a,←b]
    grind
  exact determines a b (certificate_use q) y

def debut : Statement :=
  ⟨⟨2025,1,1⟩,⟨2026,1,1⟩,some ⟨2025,12,12⟩,420000,420000,0,.direct,
   some ⟨true,true,⟨2026,4,12⟩,⟨2026,4,15⟩⟩,100000,100000,4850000,300000⟩
def program4 := rule Terms firstYear effective_year_refund debut

theorem preliminary_reservation_and_buyer :
    firstYear {debut with certificateDate := none} = .outside ∧
    firstYear {debut with certificateDate := some ⟨2026,1,1⟩} = .outside ∧
    refundable {debut with taxFor3541Line21Dollars := 420000} = false ∧
    (account {debut with transferredOnLines10And12bDollars := 25000}).incomeTaxOffsetDollars = 75000 ∧
    (account {debut with source := .purchased}).ordinaryCarryDollars = 320000 ∧
    (account debut).irrevocablePlan.map (·.cashRefundCents) = some 4700000 ∧
    (account debut).irrevocablePlan.map (·.capDeferredTo2027Cents) = some 760000 := by
  decide +kernel
end TaxLaw.CheckCorporate.FourthFilm
