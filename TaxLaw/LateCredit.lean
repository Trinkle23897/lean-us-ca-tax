import TaxLaw.RefundResidual
namespace TaxLaw.ReleaseRefund
open SourceReading Procedure Merchants Lean
structure Consent where
  extensionOfCAAgreedWritingWithinOrdinaryOrFederal : Bool
  executed : Date
  reliefSoughtOrAllowed : Date
  ordinary : Date
  lastCAAssessmentNoticeOnFacts : Date
def consentControls (x : Consent) :=
  x.extensionOfCAAgreedWritingWithinOrdinaryOrFederal && x.executed.stamp ≤ x.reliefSoughtOrAllowed.stamp
def underConsent : Article "CA:19308" := ⟨direct consentControls Consent.lastCAAssessmentNoticeOnFacts⟩
def beforeConsent : Article "CA:19309" := ⟨direct (fun x => !consentControls x) Consent.ordinary⟩
def paidElsewhere : Article "CA:19311.5" :=
  ⟨direct (fun x : Date × Date × Bool => x.1.year≥2009 && x.2.2)
     (fun (paidOtherState,ordinary,_attributable18001To6) => Remedy.laterDate ordinary (months paidOtherState 12))⟩
def badSecurity : Article "CA:19312" :=
  ⟨direct (fun x : Date × Bool => x.2)
    (fun (prescribedDue,_qualifyingDebtLossOrRecoveryPortion) => months prescribedDue 84)⟩
def registeredFirm : Article "CA:19313" :=
  ⟨onFacts (fun x : Date × Date × Option (Date × Date) =>
    let (ordinary,partnershipExtendedDue,consent6501) := x
    let fifth := months partnershipExtendedDue 60
    let later := consent6501.filter (fun c : Date × Date => c.1.stamp < fifth.stamp)
    Remedy.withConsent (Remedy.laterDate ordinary fifth) (later.map (fun c : Date × Date => months c.2 6)))⟩
inductive Move where
  | samePersonDifferentYear | relatedSameYear | twoAffiliatesChapter17 | other
  deriving DecidableEq
def shift : Article "CA:19314" :=
  ⟨direct (fun x : Move × Nat × Nat × Date × Date × Bool =>
    x.1 != .other && x.2.2.2.2.1.stamp ≤ (months x.2.2.2.1 84).stamp)
    (fun (_category,excess,shortfall,_due,_creditDate,ordinaryTimelyClaimOrAllowance) =>
       (min excess shortfall,if ordinaryTimelyClaimOrAllowance then excess-shortfall else 0))⟩
def retroactive : Article "CA:19325" :=
  ⟨direct (fun attributableToFederalRetroactiveReduction : Bool => attributableToFederalRetroactiveReduction)
      (fun _ => "No interest.")⟩
def refundInterestBase : Article "CA:19349" :=
  ⟨onFacts (fun bonaFideOrderlyPaymentOnActualOrReasonablyAssumedLiability : Bool =>
     !bonaFideOrderlyPaymentOnActualOrReasonablyAssumedLiability)⟩
def interestGap (ordinaryEnd : Date) (x : Sum Date Date) :=
  (days 1 ordinaryEnd,match x with | .inl claim => months claim 6 | .inr boardAppeal => boardAppeal)
def interim : Article "CA:19350" :=
  ⟨direct (fun x : Bool × Date × Sum Date Date => x.1)
     (fun (_barredButFor19312,ordinaryEnd,claimOrAppeal) => interestGap ordinaryEnd claimOrAppeal)⟩
def dating : Article "CA:19351" := ⟨Remedy.references ["19066 to 19340, 19341, 19363, 19391"]⟩
structure Worthless where
  returnDueAndPaymentBoth : Date
  claim : Date
  lossEligibleUS : Bool
  lossEligibleCA : Bool
  attributableOverpaymentUS : Nat
  attributableOverpaymentCA : Nat
  returnsAndFullPaymentAtUnextendedDueNoOtherAdjustmentsOrExtensions : Bool
  deriving Repr,ToJson,FromJson
structure Allowed where
  nominalEndUS : Date
  nominalEndCA : Date
  usCap : Nat
  caCap : Nat
  caNoInterest : Option (Date × Date)
  deriving Repr,DecidableEq,ToJson
def extraYears (x : Worthless) : Allowed :=
  let us := months x.returnDueAndPaymentBoth (if x.lossEligibleUS then 84 else 36)
  let ca := months x.returnDueAndPaymentBoth (if x.lossEligibleCA then 84 else 48)
  let ordinary := months x.returnDueAndPaymentBoth 48
  let allowed := x.claim.stamp≤ca.stamp
  let special := x.lossEligibleCA && allowed && x.claim.stamp>ordinary.stamp
  ⟨us,ca,if x.claim.stamp≤us.stamp then x.attributableOverpaymentUS else 0,
    if allowed then x.attributableOverpaymentCA else 0,
    if special then some (interestGap ordinary (.inl x.claim)) else none⟩
theorem interest_needs_exception (x : Worthless) (h : x.lossEligibleCA=false) :
   (extraYears x).caNoInterest = none := by simp [extraYears,h]
def lostPosition (x : Worthless) : Except String Allowed :=
  if !x.returnsAndFullPaymentAtUnextendedDueNoOtherAdjustmentsOrExtensions ||
     x.returnDueAndPaymentBoth != Remedy.date25 || !x.claim.valid || x.claim.stamp<x.returnDueAndPaymentBoth.stamp then
    .error "No carrybacks, adjustments, later payments, extensions or other overpayments in this comparison."
  else .ok (extraYears x)
def security (eligible : Bool) (year : Nat) : Worthless :=
  ⟨Remedy.date25,⟨year,3,4⟩,eligible,eligible,3000,1200,true⟩
end TaxLaw.ReleaseRefund
