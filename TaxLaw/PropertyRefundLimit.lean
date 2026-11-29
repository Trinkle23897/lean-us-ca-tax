import TaxLaw.TaxCertificates
import TaxLaw.TaxDeduction
import TaxLaw.AnnualHomeTax
namespace TaxLaw.ParcelRefund
open SourceReading Procedure Merchants Lean
inductive Basis where
 | duplicate | collection | unlawfulLevy | clericalRatioOrIncorrectFacts
 | noImprovement | appeal1614 | value469 | otherAuthorized | noneEstablished
 deriving DecidableEq, Repr,ToJson,FromJson
def statutoryGround (b : Basis) := b != .noneEstablished && b != .otherAuthorized
inductive Period where
 | ordinary (notice2635 agreement5321 notice4836 : Option Date)
 | veteran2055 (notice4836 : Option Date)
 | unadvisedAppeal (earlierOfMailedDeterminationOr1604Failure : Date)
 | advisedAppeal (finalDetermination : Date)
 | expresslyClaimed1603
 deriving Repr,ToJson,FromJson
def extendDay (a : Date) (b : Option Date) :=
 OwnerRedemption.laterDate a (b.getD a)
def notice60 (d : Option Date) := d.map (California.Statute.plusDays 60)
def byDate (paid : Date) : Period → Option Date
 | .ordinary mailed agreed corrected =>
   let m := extendDay (months paid 48) (mailed.map (months · 12))
   some (extendDay (extendDay m agreed) (notice60 corrected))
 | .veteran2055 notice => some (extendDay (months paid 96) (notice60 notice))
 | .unadvisedAppeal d => some (months d 12)
 | .advisedAppeal d => some (months d 6)
 | .expresslyClaimed1603 => none
def dates : Period → List Date
 | .ordinary t u v => t.toList++u.toList++v.toList
 | .veteran2055 n => n.toList
 | .advisedAppeal d | .unadvisedAppeal d => [d]
 | _ => []
def freshOwner (noTransfer : Bool) (amount : Nat) :=
 noTransfer && amount<1000000
theorem ten_thousand_excluded (unchanged : Bool) (n : Nat) (h : n≥1000000) :
 freshOwner unchanged n=false := by simp [freshOwner,show ¬ n<1000000 by omega]
def otherExempt (arisesOnlyFrom201to242Except2055 : Bool) (amount : Nat) :=
 arisesOnlyFrom201to242Except2055 && amount<1000000
def simplified (duplicate correctionOrHearing rollExceeded perjury : Bool) (cents : Nat) :=
 duplicate || correctionOrHearing || (rollExceeded && cents>2000) || (perjury && cents<2000)
theorem twenty_gap (roll perjury : Bool) :
 simplified false false roll perjury 2000 = false := by simp [simplified]
structure Request where
 cause : Basis
 route : Period
 paid : Date
 evaluation : Date
 eligibleRefundCents : Nat
 verifiedWrittenProperClaim : Option Date
 timelyAppealDesignatingRefund : Bool
 noTransferSinceOrDuringLevyFY : Bool
 local5105Adopted : Bool
 solelyExemptionOtherThanVeterans : Bool
 solelyVeteranOrSurvivor2055 : Bool
 sufficientConditionsAndNominalDatesVerified : Bool
 deriving Repr,ToJson,FromJson
def canWaive (q : Request) :=
 (q.local5105Adopted && freshOwner q.noTransferSinceOrDuringLevyFY q.eligibleRefundCents) ||
 q.solelyVeteranOrSurvivor2055 || otherExempt q.solelyExemptionOtherThanVeterans q.eligibleRefundCents
structure Assessment where
 standardGround5096 : Bool
 nominalLastDate : Option Date
 sufficientClaim : Bool
 mayDispenseWithClaim : Bool
 orderPermittedOnTheseGrounds : Bool
 deriving Repr,ToJson,DecidableEq
def assess (q : Request) : Except String Assessment := do
 let valid := fun (d : Date) => d.valid && d.stamp≤q.evaluation.stamp
 if !q.sufficientConditionsAndNominalDatesVerified || !q.evaluation.valid || q.evaluation.year != 2025 ||
    !valid q.paid || q.eligibleRefundCents=0 || !(dates q.route).all (·.valid) ||
    q.verifiedWrittenProperClaim.any (fun d => !valid d || d.stamp<q.paid.stamp) ||
    (q.solelyExemptionOtherThanVeterans && q.solelyVeteranOrSurvivor2055) then
   throw "Review the amount, claim, applicable deadline and local authority."
 let d := byDate q.paid q.route
 if d.isNone != q.timelyAppealDesignatingRefund then throw "Verify §1603 designation."
 let paidClaim := q.timelyAppealDesignatingRefund ||
     q.verifiedWrittenProperClaim.any (fun t => d.any (fun limit => t.stamp≤limit.stamp))
 let ground := q.cause != .noneEstablished
 let waived := ground && canWaive q
 return ⟨statutoryGround q.cause,d,paidClaim,waived,ground && (paidClaim || waived)⟩
def requiredOnClaim : Article "CA:5096" :=
  ⟨onFacts statutoryGround⟩
def periodForClaim : Article "CA:5097" :=
  ⟨onFacts assess⟩
def specify : Article "CA:5097.02" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (written,wholeOrSpecifiedPart,grounds) := q
    written && wholeOrSpecifiedPart && grounds)⟩
def notImpounded : Article "CA:5097.03" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (tax,disputed) := q
    tax-disputed)⟩
def collectorRefund : Article "CA:5097.2" :=
  ⟨onFacts (fun q : Date × Date × Bool × Bool × Bool × Bool × Nat =>
    let (paid,refunded,duplicate,correction,aboveRoll,perjury,cents) := q
    paid.stamp≤refunded.stamp && refunded.stamp≤(months paid 48).stamp && simplified duplicate correction aboveRoll perjury cents)⟩
def veteranCorrection : Article "CA:5097.3" :=
  ⟨onFacts (fun q : Bool × Nat × Date × Date =>
    let (correction2055,excess,paid,returned) := q
    if correction2055 && paid.stamp≤returned.stamp && returned.stamp≤(months paid 96).stamp then some excess else none)⟩
def otherPayee : Article "CA:5104" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (reductionCorrectionCancellation,noTransfer,cents) := q
    reductionCorrectionCancellation && freshOwner noTransfer cents)⟩
def countyDispense : Article "CA:5105" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (authorizingResolutionOrOrdinance,noTransfer,cents) := q
    authorizingResolutionOrOrdinance && freshOwner noTransfer cents)⟩
def automaticVeterans : Article "CA:5108" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (recipientVeteranOrSurvivingSpouse,due2055) := q
    recipientVeteranOrSurvivingSpouse && due2055)⟩
def otherExemption : Article "CA:5109" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (butForQualifyingExemption,cents) := q
    otherExempt butForQualifyingExemption cents)⟩
end TaxLaw.ParcelRefund
