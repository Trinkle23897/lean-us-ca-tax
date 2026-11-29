import TaxLaw.LodgingTax
namespace TaxLaw.Levy
open SourceReading Procedure Merchants Lean
inductive Response where
  | noRequest | authorityMissedDeadline
  | directIssue (daysFromRequest taxDueCents : Nat)
  | audited (daysToRequestRecords daysAfterAvailable daysFromCompletionToIssue taxDueCents : Nat)
  | insufficient (daysToRequestRecords daysAfterAvailable daysFromFindingToNotice : Nat)
  deriving Repr, FromJson, ToJson
def certificate : Response → Option Nat
  | .directIssue _ t | .audited _ _ _ t => some t
  | _ => none
def noncompliance : Response → Bool
  | .noRequest => false
  | .authorityMissedDeadline => true
  | .directIssue n _ => n > 90
  | .audited r n m _ | .insufficient r n m => r > 90 || n > 90 || m > 30
structure HotelSale where
  completedTransferPreSalePeriodRequestAndValidAsOfResolved : Bool
  file : Response
  escrowWithheldForGovernmentCents : Nat
  owedByPriorOwnerCents : Nat
  deriving ToJson, Repr, FromJson
structure Exposure where
  sellerContinuesOwingCents : Nat
  missedDeadlineProtectsBuyer : Bool
  purchaserLiabilityUnderSubdEHereCents : Nat
  deriving Repr, ToJson, DecidableEq
def afterSale (x : HotelSale) : Exposure :=
  let liable := match certificate x.file with
    | some tax => if x.escrowWithheldForGovernmentCents < tax then tax else 0
    | none => x.owedByPriorOwnerCents
  ⟨x.owedByPriorOwnerCents,noncompliance x.file,if noncompliance x.file then 0 else liable⟩
def underAudit : Article "CA:7283.5" :=
  ⟨direct HotelSale.completedTransferPreSalePeriodRequestAndValidAsOfResolved afterSale⟩
def nominalSuit : Article "CA:7283.51" :=
  ⟨asRule ⟨(fun _ : Date × Bool × Bool => true),fun a => a.2.1 || !a.2.2,
     fun dueFraudFiled => some (months dueFraudFiled.1 48),fun _ => none⟩⟩
theorem owner_still_owes (x : HotelSale) :
    (afterSale x).sellerContinuesOwingCents = x.owedByPriorOwnerCents ∧
    (noncompliance x.file → (afterSale x).purchaserLiabilityUnderSubdEHereCents = 0) := by
  refine ⟨rfl,fun h => ?_⟩
  simp [afterSale,h]
def transferHotel (x : HotelSale) : Except String Exposure := do
  if !x.completedTransferPreSalePeriodRequestAndValidAsOfResolved then
    throw "Resolve collection duty, dates, pre-transfer accrued liability, escrows, proper certificate scope or insufficient records, and final procedural status."
  return afterSale x
def hotelAudit (days withheld : Nat) : HotelSale :=
  ⟨true,.audited 85 days 30 560000,withheld,560000⟩
def hotelRefusal : HotelSale := {hotelAudit 90 0 with file := .insufficient 85 90 30}
end TaxLaw.Levy
