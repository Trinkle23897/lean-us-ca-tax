import TaxLaw.SourceReading
import TaxLaw.BusinessDays

namespace TaxLaw.Patron
open SourceReading California Lean

structure Entity where
  farm521 : Bool
  cooperativeCorporation : Bool
  otherExempt : Bool
  mutualSavingsOrInsurance : Bool
  ruralElectricOrTelephone : Bool

def federal (e : Entity) :=
  e.farm521 || (e.cooperativeCorporation && !e.otherExempt &&
    !e.mutualSavingsOrInsurance && !e.ruralElectricOrTelephone)
def organized : Article "US:1381" := ⟨direct federal (fun e => (e.farm521,"subjectTo11"))⟩

structure Payment where
  volumeOrValue : Bool
  legalPreexistingObligation : Bool
  earningsFromPatronsWithRatableTreatment : Bool
  /-- Cash or already qualified, timely cashed check. -/
  cash : Nat
  otherPropertyAtFairValue : Nat
  writtenNoticeFace : Nat
  validConsent : Bool
  redeemableAtFaceAndWrittenRightGiven : Bool
  redeemableThroughDayAfterPayment : Nat
  payment : Date
  deriving Repr, ToJson, FromJson

def patronage (p : Payment) := p.volumeOrValue && p.legalPreexistingObligation &&
  p.earningsFromPatronsWithRatableTreatment

def total (p : Payment) := p.cash+p.otherPropertyAtFairValue+p.writtenNoticeFace
def qualified (p : Payment) := p.cash*5 ≥ total p &&
  (p.validConsent || (p.redeemableAtFaceAndWrittenRightGiven && p.redeemableThroughDayAfterPayment ≥ 90))

def allocatable (p : Payment) :=
  if qualified p then total p else p.cash+p.otherPropertyAtFairValue
def timely (p : Payment) := p.payment.valid && p.payment.stamp ≥ 20250101 && p.payment.stamp ≤ 20260915
def coopDeduct (p : Payment) := if patronage p && timely p then allocatable p else 0

theorem threshold (p : Payment) (below : p.cash*5 < total p) :
    allocatable p + p.writtenNoticeFace = total p := by
  have h : ¬p.cash*5 ≥ total p := by omega
  simp only [allocatable,qualified,h]; simp [total]

def qualifiedNotice : Article "US:1388" := ⟨direct patronage qualified⟩
def deduct : Article "US:1382" := ⟨direct patronage coopDeduct⟩

structure Alternative where
  nonqualifiedRedemptionDeductible : Bool
  taxWithCurrentDeduction : Nat
  taxWithout : Nat
  computedDecreasesInPriorTax : Nat

def settle (t : Alternative) :=
  let alternate : Int := t.taxWithout-(t.computedDecreasesInPriorTax:Int)
  let smaller := min (t.taxWithCurrentDeduction:Int) alternate
  (smaller.toNat,(-smaller).toNat,decide (alternate < t.taxWithCurrentDeduction))

theorem overpayment (t : Alternative) (more : t.computedDecreasesInPriorTax > t.taxWithout) :
    (settle t).1 = 0 ∧ (settle t).2.1 = t.computedDecreasesInPriorTax - t.taxWithout := by
  simp only [settle]; omega

def oldCertificates : Article "US:1383" := ⟨direct Alternative.nonqualifiedRedemptionDeductible settle⟩

inductive Treatment where
  | expense | personal | reduceBasis (basis : Nat)
  deriving Repr, ToJson, FromJson

/-- Allocate an otherwise includible patronage dividend, allowing
    no more basis adjustment than the remaining cost. -/
def patron (t : Treatment) (v : Nat) : Nat × Nat := match t with
  | .expense => (v,0) | .personal => (0,0) | .reduceBasis b => (v-b,min v b)

inductive Receipt where
  | patronage (p : Payment) (t : Treatment)
  | nonqualifiedCertificateIssued
  | certificateFromEstate (basis : Nat)
  | businessDisposition (basis face amount : Nat)

inductive RecipientEffect where
  | reportedAndReducesBasis (ordinaryAndBasisReduction : Nat × Nat)
  | certificateBasis (value : Nat)
  | ordinaryAndReviewExcess (ordinary : Nat) (other : Int)

def treat : Receipt → RecipientEffect
  | .patronage x t => .reportedAndReducesBasis (patron t (allocatable x))
  | .nonqualifiedCertificateIssued => .certificateBasis 0
  | .certificateFromEstate b => .certificateBasis b
  | .businessDisposition basis face amt =>
    let v := min (amt-basis) (face-basis)
    .ordinaryAndReviewExcess v ((amt:Int)-basis-v)

def customer : Article "US:1385" := ⟨direct (fun x : Receipt => match x with
  | .patronage p _ => patronage p | _ => true) treat⟩

structure Member where
  operatingCooperativelyOrMutually : Bool
  agriculturalPurposeOf24404 : Bool
  incomePrincipallyFromOtherTangibleSales : Bool
  memberIncludingAllocated : Nat
  nonMemberNonprofit : Nat

def pooled (c : Member) := c.memberIncludingAllocated+c.nonMemberNonprofit
def farmer : Article "CA:24404" :=
  ⟨direct (fun e => e.operatingCooperativelyOrMutually && e.agriculturalPurposeOf24404) pooled⟩
def otherMember : Article "CA:24405" :=
  ⟨direct (fun e => e.operatingCooperativelyOrMutually && !e.agriculturalPurposeOf24404 &&
    !e.incomePrincipallyFromOtherTangibleSales) pooled⟩

structure Notice where
  organizedAsSpecifiedCoop : Bool
  principalSalesNotWaterFarmGoodsOrWholesaleFood : Bool
  obligationWrittenInAdvance : Bool
  ratableFromPatronBusiness : Bool
  allocatedAndNotifiedOn : Date
  extendedDue : Date
  gasProducerFTBCertification : Bool
  paidOrAccrued : Nat
  deriving Repr, FromJson, ToJson

def localReturn (gas : Bool) (v : Notice) :=
  if v.organizedAsSpecifiedCoop && v.principalSalesNotWaterFarmGoodsOrWholesaleFood &&
      v.obligationWrittenInAdvance && v.ratableFromPatronBusiness &&
      v.allocatedAndNotifiedOn.stamp ≤ v.extendedDue.stamp &&
      (!gas || v.gasProducerFTBCertification)
  then v.paidOrAccrued else 0

def fits (v : Notice) := v.allocatedAndNotifiedOn.valid && v.extendedDue.valid
def retail : Article "CA:24406" := ⟨direct fits (localReturn false)⟩
def gasSale : Article "CA:24406.5" := ⟨direct fits (localReturn true)⟩

theorem late (gas : Bool) (v : Notice) (l : v.allocatedAndNotifiedOn.stamp > v.extendedDue.stamp) :
    localReturn gas v = 0 := by simp [localReturn,Nat.not_le.mpr l]

def additional : Article "CA:24401" :=
  ⟨direct (fun _ : Nat × Nat => true) (fun p => p.1+p.2)⟩
def withdrawable : Article "CA:24403" := ⟨direct (fun p : Bool × Nat => p.1)
  (fun p => p.2)⟩ -- mutual building-loan or federal S&L, paid, credited or apportioned
def surplus : Article "CA:24406.6" :=
  ⟨direct (fun _ : Int × Nat × Nat => true)
    (fun (before,capitalDividend,bylawsAdditional) => before-(capitalDividend-bylawsAdditional:Nat))⟩

structure Paired where
  ordinaryCoopRetailAndCashNoticeOnlyConfirmed : Bool
  paid : Payment
  state : Notice
  recipient : Treatment
  deriving Repr, ToJson, FromJson

structure Effect where
  qualifiedNotice : Bool
  federalDeductions : Nat
  stateDeductions : Nat
  yearPatronReceived : Nat
  patronReportsFederal : Nat
  patronReducesBasis : Nat
  nonqualifiedFace : Nat
  deriving DecidableEq, Repr, ToJson

def compare (x : Paired) : Except String Effect := do
  let v := x.paid
  if !x.ordinaryCoopRetailAndCashNoticeOnlyConfirmed || !patronage v || !fits x.state ||
      !timely v || total v != x.state.paidOrAccrued || v.otherPropertyAtFairValue != 0 then
    throw "Review covered organizations, total, payment period, notice, consent and taxation of patron"
  let (t,b) := patron x.recipient (allocatable v)
  return ⟨qualified v,coopDeduct v,localReturn false x.state,v.payment.year,t,b,total v-allocatable v⟩

def store (cash : Nat) : Paired :=
  ⟨true,⟨true,true,true,cash,0,10000-cash,true,false,0,⟨2026,4,15⟩⟩,
   ⟨true,true,true,true,⟨2026,4,15⟩,⟨2026,11,16⟩,false,10000⟩,.expense⟩

end TaxLaw.Patron
