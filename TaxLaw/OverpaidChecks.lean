import TaxLaw.FiscalStamps
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
structure ErrorRefund where
  dollars : Nat
  received : Date
  demand : Date
  payerOrRelativeCaused : Bool
  inducedByFraudOrMaterialMisrepresentation : Bool
  repaid : Date
  deriving Repr,ToJson,FromJson
def relief (us : Bool) (x : ErrorRefund) :=
  !x.payerOrRelativeCaused && (!us || x.dollars≤50000)
def accrues (us : Bool) (x : ErrorRefund) :=
  if relief us x then if us then x.demand else days 30 x.demand else x.received
def completeError (x : ErrorRefund) : Remedy.WrongRefund :=
  ⟨true,false,false,false,false,false,true,x.inducedByFraudOrMaterialMisrepresentation,x.received⟩
def bothEnds (q : ErrorRefund) (caOrdinaryEnd : Date) :=
  (Remedy.suitBy (completeError q),Remedy.laterDate (months q.received 24) caOrdinaryEnd)
def recovery : Article "CA:19411" :=
  ⟨onFacts (fun q : ErrorRefund × Date => (bothEnds q.1 q.2).2)⟩
def venue : Article "CA:19412" :=
  ⟨onFacts (fun q : Bool × Bool => if q.1 && q.2 then "As ordered with prosecutor consent" else "Sacramento County")⟩
def prosecute : Article "CA:19413" :=
  ⟨direct (fun refundAction : Bool => refundAction)
    (fun _ => "Attorney General or FTB counsel. Specified Code of Civil Procedure provisions apply.")⟩
def mistaken : Article "CA:19120" := ⟨onFacts (accrues false)⟩
def correctDelay : Article "CA:19104" := ⟨onFacts (relief false)⟩
theorem not_shared_cap (r : ErrorRefund) (government : !r.payerOrRelativeCaused) (large : r.dollars>50000) :
    relief false r = true ∧ relief true r = false := by
  simp at government; simp [relief,government,Nat.not_le.mpr large]
structure RefundPair where
  us : ErrorRefund
  ftb : ErrorRefund
  caLastNoticeDay : Date
  recoverableBySuitNoSpecialReliefSuspensionsRatesOrEarlierCredits : Bool
  deriving Repr,ToJson,FromJson
structure DebtEffect where
  mandatoryErrorAbatement : Bool
  nominalRecoverySuitEnd : Date
  accruedFrom : Date
  daysCharged : Nat
  interestCents : Nat
  deriving Repr,DecidableEq,ToJson
def debtEffect (q : ErrorRefund) (last : Date) (us : Bool) : Except String DebtEffect := do
  if ![q.received,q.demand,q.repaid].all (fun t => t.valid && t.year==2026) ||
      q.received.stamp>q.demand.stamp || q.demand.stamp>q.repaid.stamp || q.dollars==0 then
    throw "Supply actual 2026 receipt, demand and full repayment dates."
  let fromDate := accrues us q
  let duration := civilDay q.repaid - civilDay fromDate
  let fee := if duration==0 then 0 else if us then Remedy.accrued false q.dollars ⟨fromDate,q.repaid⟩
    else Reciprocal.chargeOnReversal q.dollars fromDate q.repaid
  return ⟨relief us q,last,fromDate,duration,fee⟩
structure RefundCorrection where
  us : DebtEffect
  ca : DebtEffect
  deriving Repr,DecidableEq,ToJson
def correction (q : RefundPair) : Except String RefundCorrection := do
  if !q.recoverableBySuitNoSpecialReliefSuspensionsRatesOrEarlierCredits || !q.caLastNoticeDay.valid then
    throw "Verify erroneous refunds, no further interest relief, nominal ordinary periods."
  let u := Remedy.suitBy (completeError q.us)
  let c := (bothEnds q.ftb q.caLastNoticeDay).2
  return ⟨← debtEffect q.us u true,← debtEffect q.ftb c false⟩
def issued (n : Nat) (caused : Bool) : RefundPair :=
  let r : ErrorRefund := ⟨n,⟨2026,7,23⟩,⟨2026,8,12⟩,caused,false,⟨2026,9,22⟩⟩
  ⟨r,r,⟨2030,4,15⟩,true⟩
end TaxLaw.Disputes
