import TaxLaw.MaritalInterests
namespace TaxLaw.Succession
open Lean SourceReading

inductive QEvent where
  | incomeToSpouse | principal | hardship | reimbursementIncomeTax | spouseDeath | failsTrustTerms
  deriving DecidableEq, Repr, ToJson, FromJson
structure QTax where
  qualifiedBeforeEvent : DomesticTrust
  multipleWithNoQualifiedDesignatedFiler : Bool
  naturalizedBeforeEvent : Bool
  alwaysResident : Bool
  noPriorTaxedDistribution : Bool
  chosenCarryToSpouseGiftAndCredit : Bool
  event : QEvent
  amountIncludingAnyTrustPaidTax : Nat
  finalEstateTax : Bool
  taxIncludingEventCents : Nat
  taxOnlyPriorEventsCents : Nat
  deriving Repr, ToJson, FromJson
def releasedSpouse (v : QTax) :=
  v.naturalizedBeforeEvent && (v.alwaysResident || v.noPriorTaxedDistribution || v.chosenCarryToSpouseGiftAndCredit)
def taxableQ (q : QTax) :=
  secured q.qualifiedBeforeEvent && !releasedSpouse q &&
   match q.event with
   | .spouseDeath | .failsTrustTerms | .principal => true
   | .hardship => q.multipleWithNoQualifiedDesignatedFiler
   | _ => false
def highest (q : QTax) :=
  !q.finalEstateTax || q.multipleWithNoQualifiedDesignatedFiler
def trustTaxCents (q : QTax) :=
  if !taxableQ q then 0 else
  if highest q then 40*q.amountIncludingAnyTrustPaidTax
  else q.taxIncludingEventCents-q.taxOnlyPriorEventsCents
def qdot : Article "US:2056A" :=
  ⟨direct (fun q : QTax => secured q.qualifiedBeforeEvent)
    (fun q => (taxableQ q,trustTaxCents q))⟩

structure TrusteeBill where
  stillCovered : Bool
  returnForEvent : Bool
  deemedEnd : Bool
  maximumRate : Bool
  trusteeTaxCents : Nat
  finalAdjustmentPossible : Bool
  deriving Repr, ToJson, DecidableEq
def payTrustee (v : QTax) : Except String TrusteeBill := do
  if !secured v.qualifiedBeforeEvent || v.taxIncludingEventCents < v.taxOnlyPriorEventsCents then
    throw "Confirm established QDOT of a 2025 decedent, tax recomputed including all prior events, available credits and any gross-up for trust-paid tax. Any required citizenship filings are separate."
  let charge := taxableQ v
  return ⟨!releasedSpouse v,charge || (v.event == .hardship && !releasedSpouse v),
       charge && (v.event == .spouseDeath || v.event == .failsTrustTerms),charge && highest v,
       trustTaxCents v,charge && !v.finalEstateTax && !v.multipleWithNoQualifiedDesignatedFiler⟩
def usTrust : DomesticTrust := ⟨true,true,true,true,true⟩
def trustExample (e : QEvent) (many := false) : QTax :=
  ⟨usTrust,many,false,true,true,false,e,200000,true,5000000,0⟩
theorem several_trusts (x : QTax) (s : secured x.qualifiedBeforeEvent)
     (a : releasedSpouse x = false) (e : x.event = .hardship) :
    trustTaxCents x = if x.multipleWithNoQualifiedDesignatedFiler then 40*x.amountIncludingAnyTrustPaidTax else 0 := by
  cases h : x.multipleWithNoQualifiedDesignatedFiler <;> simp [trustTaxCents,taxableQ,highest,h,s,a,e]
end TaxLaw.Succession
