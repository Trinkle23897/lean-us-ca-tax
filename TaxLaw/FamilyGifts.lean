import TaxLaw.BorderBequests
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

-- Group together all gifts for one recipient in the year.
-- Direct tuition and medical payments, minor trusts and future
-- interests share the existing §2503 classification.
def annualNetCents (now laterGifts : Nat) := (now-1900000)+laterGifts
def annualAmount : Article "US:2503" :=
  ⟨direct (fun g : Wealth.Group => g.donee == .nonSpouse)
      (fun g => annualNetCents (100*Wealth.total g false) (100*Wealth.total g true))⟩

structure Earlier where
  transfer : Date
  giftThenOrAdjustment2701d : Bool
  amountBeforePeriodReductions : Nat
  assessmentClosed : Bool
  valueFinallySettled : Option Nat
  periodAnnualExclusions : Nat
  deductionsOfPeriod : Nat
  availableSpecificExemptionThen : Nat
def earlierBase (p : Earlier) : Option Nat := do
  if !p.giftThenOrAdjustment2701d then return 0
  let a ← if p.assessmentClosed then p.valueFinallySettled else some p.amountBeforePeriodReductions
  return a-p.periodAnnualExclusions-p.deductionsOfPeriod -
     (if p.transfer.year < 1977 then p.availableSpecificExemptionThen else 0)
def giftHistory : Article "US:2504" :=
  ⟨direct (fun h => h.transfer.valid && (GST.period h.transfer).isSome) earlierBase⟩
structure CreditGift where
  citizenOrDomiciled : Bool
  dsueAndOtherPermittedAdditions : Nat
  usedReratedCents : Nat
  specificDollarsAfterSeptember8 : Nat
  taxableInPriorPeriods : Nat
  deriving Repr, ToJson, FromJson
def giftCredit (s : CreditGift) (tax : Nat) :=
  if s.citizenOrDomiciled then
     min tax (Wealth.maxCredit s.dsueAndOtherPermittedAdditions-s.usedReratedCents-20*s.specificDollarsAfterSeptember8)
  else 0
def unifiedGift : Article "US:2505" :=
  ⟨direct (fun a : CreditGift × Nat => a.1.citizenOrDomiciled) (fun (p,n) => giftCredit p n)⟩
theorem no_fresh_value (p : Earlier) (g : p.giftThenOrAdjustment2701d)
    (h : p.assessmentClosed) (w : p.valueFinallySettled = none) :
    earlierBase p = none := by simp [earlierBase,g,h,w]

structure Signatures where
  marriedBothDomesticEachGiftNoRemarriage : Bool
  bothConsentAllApplicableGifts : Bool
  afterYearBeforeEitherDeficiencyNotice : Bool
  signedByApril15OrRuleForDeceased : Bool
  firstReturnNoEarlierFiled : Bool
  promptlyRevokedByApril15 : Bool
  deriving Repr, ToJson, FromJson
def splitConsent (v : Signatures) :=
  v.marriedBothDomesticEachGiftNoRemarriage && v.bothConsentAllApplicableGifts &&
    v.afterYearBeforeEitherDeficiencyNotice &&
      (if v.signedByApril15OrRuleForDeceased then !v.promptlyRevokedByApril15 else v.firstReturnNoEarlierFiled)
def maySplit (v : Signatures) (toOtherSpouse givesOtherGeneralPower : Bool) :=
  splitConsent v && !toOtherSpouse && !givesOtherGeneralPower
def onBoth : Article "US:2513" :=
  ⟨direct (fun _ : Signatures × Bool × Bool × Nat => true)
   (fun (p,s,g,a) =>
       if maySplit p s g then (a*50,a*50,true) else (a*100,0,splitConsent p))⟩
theorem no_spouse_split (p : Signatures) :
    maySplit p true false = false ∧ maySplit p false true = false := by simp [maySplit]
end TaxLaw.Succession
