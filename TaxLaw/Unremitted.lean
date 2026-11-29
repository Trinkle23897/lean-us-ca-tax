import TaxLaw.ContinuousOrder
namespace TaxLaw.Withheld
open SourceReading Lean California

inductive EarningsStage where
  | beforeAssessment
  | assessed (on : Date) (amount : Nat) (finalDuePayable : Bool)
  | revisedOrWithdrawn (noticeToTaxpayer : Bool)
  deriving Repr, ToJson, FromJson

structure EarningsCase where
  taxOrderUnder19251 : Bool
  article5or5p5or6or10878 : Bool
  firstUnremitted : Date
  determinationOnTaxpayerEvidence : Date
  amountDetermined : Nat
  employerLastAddressNotice : Date
  stage : EarningsStage
  today : Date
  deriving Repr, ToJson, FromJson

def beforeLimit (v : EarningsCase) := ISO.afterMonths v.firstUnremitted 84
def timelyAssessment (v : EarningsCase) (d : Date) :=
  civilDay v.employerLastAddressNotice+15 < civilDay d && d.stamp < (beforeLimit v).stamp
structure Remedy where
  remitBy : Date
  assessBefore : Date
  mayAssessNow : Bool
  stayedAmount : Nat
  assessedAgainstEmployer : Nat
  interestFrom : Option Date
  immediateCredit : Nat
  deemedPaid : Option Date
  exclusiveForAmountCredited : Bool
  deriving Repr, ToJson, DecidableEq
def relief (v : EarningsCase) : Remedy :=
  let r : Remedy := ⟨Statute.plusDays 15 v.employerLastAddressNotice,beforeLimit v,false,
                    v.amountDetermined,0,none,0,none,false⟩
  match v.stage with
  | .beforeAssessment => {r with mayAssessNow := timelyAssessment v v.today}
  | .assessed _ x final =>
    let a := {r with assessedAgainstEmployer := x,interestFrom := some v.firstUnremitted}
    if final then {a with stayedAmount := 0, immediateCredit := x,
                          deemedPaid := some v.firstUnremitted, exclusiveForAmountCredited := true}
    else a
  | .revisedOrWithdrawn notified => if notified then {r with stayedAmount := 0} else r

def employerWithheld : Article "CA:18673" :=
  ⟨direct (fun v => v.taxOrderUnder19251 && !v.article5or5p5or6or10878) relief⟩
theorem retrospective (v : EarningsCase) (d : Date) (n : Nat)
    (f : v.stage = .assessed d n true) :
    (relief v).immediateCredit = n ∧ (relief v).stayedAmount = 0 ∧
    (relief v).deemedPaid = some v.firstUnremitted ∧
    (relief v).exclusiveForAmountCredited = true := by simp [relief,f]

def missingRemittance (v : EarningsCase) : Except String Remedy := do
  let dates := [v.firstUnremitted, v.determinationOnTaxpayerEvidence,v.employerLastAddressNotice,v.today]
  if !v.taxOrderUnder19251 || v.article5or5p5or6or10878 || !dates.all Date.valid ||
     !(beforeLimit v).valid || v.firstUnremitted.stamp > v.determinationOnTaxpayerEvidence.stamp ||
     v.determinationOnTaxpayerEvidence.stamp > v.employerLastAddressNotice.stamp ||
     v.employerLastAddressNotice.stamp > v.today.stamp || v.amountDetermined == 0 then
    throw "One fixed amount still unremitted, taxpayer evidence accepted by FTB, valid mailed notice and dates, no other earnings order or deadline extensions."
  if let .assessed d a _ := v.stage then
    if !d.valid || d.stamp > v.today.stamp || !timelyAssessment v d || a != v.amountDetermined then
      throw "Requires timely assessment of this unremitted amount. Revised or partial amounts require review."
  return relief v
def deficient (finalized : Bool) : EarningsCase :=
  ⟨true,false,⟨2019,3,6⟩,⟨2025,1,6⟩,6500,⟨2025,1,7⟩,
    .assessed ⟨2025,1,23⟩ 6500 finalized,⟨2025,12,31⟩⟩

structure Custody where
  requiredByThisArticle : Bool
  paidToFtb : Nat
  refundedToAgent : Nat
  federalLienPriorityBonaFideDispute : Bool
  coveredDeposit : Bool
  namedWithCurrentAddresses : Nat
  reasonableFeeEachCents : Nat
structure Duty where
  comply : Bool
  mayInterplead : Bool
  protectedPayment : Nat
  firstClassNoticesWithHoldReasonAmountDate : Nat
  perRecipientMaximumCents : Nat
def accountDuty (v : Custody) : Duty :=
  let notices := if v.coveredDeposit then v.namedWithCurrentAddresses else 0
  ⟨true,v.federalLienPriorityBonaFideDispute,v.paidToFtb-v.refundedToAgent,notices,
   if notices > 0 then min 300 v.reasonableFeeEachCents else 0⟩
def immunity : Article "CA:18674" := ⟨direct Custody.requiredByThisArticle accountDuty⟩
theorem notice_charge (x : Custody) : (accountDuty x).perRecipientMaximumCents ≤ 300 := by
  dsimp [accountDuty]; grind

structure Refunded where
  thisArticleOrUic13020 : Bool
  requiredChapterSixRefund : Nat
  agentRequestedInWritingWhenTransmitted : Bool
def collectionRemedies : Article "CA:18675" :=
  ⟨direct Refunded.thisArticleOrUic13020 (fun x => ([19301,19381],x.requiredChapterSixRefund,
           x.agentRequestedInWritingWhenTransmitted))⟩
-- Use instants for "prior to", even when they fall on the same day.
def uponState : Article "CA:18676" :=
  ⟨direct (fun x : Bool × Bool × Nat × Nat => x.1)
     (fun (_,exempt,servedOnObligor,presentedToController) =>
       exempt || servedOnObligor < presentedToController)⟩
end TaxLaw.Withheld
