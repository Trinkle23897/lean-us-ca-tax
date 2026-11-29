import TaxLaw.ExportAssets
namespace TaxLaw.Overseas
open Lean SourceReading Markets

structure DiscElection where
  firstYearShareholdersConsent : Bool
  daysBeforeEffective : Nat
  consentOtherTime : Bool
  consecutiveFailedYearsBeforeThis : Nat
  terminatedEarlier : Bool
  firstYear : Bool
  properRevocationDay : Option Nat
  deriving Repr, ToJson, FromJson
def continues (d : DiscElection) :=
  d.firstYearShareholdersConsent &&
  ((0 < d.daysBeforeEffective && d.daysBeforeEffective ≤ 90) || d.consentOtherTime) &&
    !d.terminatedEarlier && d.consecutiveFailedYearsBeforeThis < 5 &&
    (d.firstYear || !d.properRevocationDay.any (· ≤ 90))
structure Cure where
  proRataDesignatedAfterEnd : Bool
  paid : Nat
  bySeptember15 : Bool
  eachMonthEndAssets70 : Bool
  bothFailuresReasonable : Bool
  taxYearsOpenedBeforeCure : Nat
  interestPaidWithin30DayPeriodCents : Nat
  deriving Repr, ToJson, FromJson
structure IC where
  stateCorporation : Bool
  exemptPHCBankInsuranceRICorS : Bool
  oneClass : Bool
  minimumPar : Nat
  election : DiscElection
  receipts : Fraction
  assetsEnd : Fraction
  profitOnDisqualifiedReceipts : Nat
  nonExportAssetFMV : Nat
  payment : Cure
  requiredRegulatoryTreatmentDespiteFailure : Bool
  priorWithUndistributed : Bool
  deriving Repr, ToJson, FromJson
def passes95 (v : Fraction) := decide (20*v.owned ≥ 19*v.total)
def requiredCash (x : IC) :=
  (if passes95 x.receipts then 0 else x.profitOnDisqualifiedReceipts) +
  (if passes95 x.assetsEnd then 0 else x.nonExportAssetFMV)
def cureInterestCents (c : Cure) :=
  if c.bySeptember15 then 0 else DRD.ratio 9 2 (c.taxYearsOpenedBeforeCure*c.paid)
def qualifiesAfterCure (x : IC) :=
  let c := x.payment
  c.proRataDesignatedAfterEnd && c.paid == requiredCash x &&
    ((c.bySeptember15 && c.eachMonthEndAssets70 && x.receipts.owned*10 ≥ x.receipts.total*7)
       || c.bothFailuresReasonable) &&
    c.interestPaidWithin30DayPeriodCents ≥ cureInterestCents c
def icStatus (x : IC) :=
  x.requiredRegulatoryTreatmentDespiteFailure ||
    (x.stateCorporation && !x.exemptPHCBankInsuranceRICorS && x.oneClass && x.minimumPar ≥ 2500 &&
     continues x.election && ((passes95 x.receipts && passes95 x.assetsEnd) || qualifiesAfterCure x))
def icValid (x : IC) := x.receipts.valid && x.assetsEnd.valid &&
   (x.payment.bySeptember15 || x.payment.taxYearsOpenedBeforeCure > 0) &&
   !x.election.properRevocationDay.any (fun d => d == 0 || d > 366)
def qualification : Article "US:992" :=
  ⟨direct icValid (fun x => (icStatus x,!icStatus x && x.priorWithUndistributed))⟩
def exemptCompany : Article "US:991" :=
  ⟨direct (fun v => icValid v && icStatus v) (fun _ => 0)⟩

structure Findings where
  current : Bool
  former : Bool
  requiredDistribution : Nat
  requiredInterestCents : Nat
  entityExemptSubtitleA : Bool
  deriving DecidableEq, Repr, ToJson
def exportClass (q : IC) : Except String Findings := do
  if !icValid q then throw "Use a 2025 calendar company, positive receipts and assets, valid dates."
  let yes := icStatus q
  return ⟨yes,!yes && q.priorWithUndistributed,requiredCash q,cureInterestCents q.payment,yes⟩
def exportRepair (day15 : Bool) (paid := 0) (assets := 94) : IC :=
  ⟨true,false,true,2500,⟨true,89,false,0,false,false,none⟩,⟨94,100⟩,⟨assets,100⟩,
     2000,5000,⟨true,if assets < 95 then 7000 else 2000,day15,true,!day15,1,paid⟩,false,true⟩
theorem cannot_repair_par (q : IC)
    (par : q.minimumPar < 2500) (g : q.requiredRegulatoryTreatmentDespiteFailure = false) :
    icStatus q = false := by simp [icStatus,g,show ¬q.minimumPar ≥ 2500 by omega]
theorem separate_shortfalls :
    requiredCash (exportRepair true) = 7000 ∧ requiredCash (exportRepair true 0 95) = 2000 ∧
    icStatus (exportRepair true) ∧ !icStatus (exportRepair false 31499) ∧
    icStatus (exportRepair false 31500) := by decide +kernel
end TaxLaw.Overseas
