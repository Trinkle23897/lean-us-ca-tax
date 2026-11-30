import TaxLaw.ElectionsAndPublicTreasury
import TaxLaw.RelatedBuybacks
namespace TaxLaw.EntityIncomeLaw
open Lean
deriving instance Repr, ToJson, FromJson for Payout.Control
deriving instance Repr, ToJson, FromJson for Payout.Redemption
deriving instance Repr, ToJson, FromJson for Payout.RelatedSale
deriving instance Repr, ToJson, DecidableEq for Payout.RelatedResult

open Payout (Redemption independent canWaive)

structure Reacquisition where
    redemption : Redemption
    additionalInterestCausesAssessment : Bool
    requiredNotice : Option California.Date
    deriving Repr, ToJson, FromJson

inductive TaxPeriods where
   | federal6501and6502 | stateIndividualAndCorporatePart10_2Chapters4and5
   deriving Repr,ToJson,DecidableEq

def agencyPeriods (ca : Bool) :=
  if ca then TaxPeriods.stateIndividualAndCorporatePart10_2Chapters4and5 else .federal6501and6502

inductive ExtraYear where
   | noneAdded
   | covers (periods : TaxPeriods) (fromExclusive throughInclusive : Nat)
   deriving Repr,ToJson,DecidableEq

def notificationYear (ca : Bool) (s : Reacquisition) :=
   s.requiredNotice.bind fun d =>
      let e := ISO.afterMonths d 12
      if d.valid && e.valid then some (ExtraYear.covers (agencyPeriods ca) d.stamp e.stamp) else none

def reopening (ca : Bool) (s : Reacquisition) :=
   if Payout.reopened s.redemption && s.additionalInterestCausesAssessment
   then notificationYear ca s else some ExtraYear.noneAdded

theorem assessment_and_collection (ca : Bool) (s : Reacquisition) (e : ExtraYear) :
    reopening ca s=some e ↔
    let r := s.redemption
    let trigger := r.allStockTerminatedIgnoringFamily && r.familyRequired &&
       canWaive r.waiver && r.waiver.subsequentAcquisitionWithinTenYearsNotInherited &&
       !independent r && s.additionalInterestCausesAssessment
    (¬trigger ∧ e = .noneAdded) ∨
      (trigger ∧ ∃ d, s.requiredNotice=some d ∧ d.valid ∧ (ISO.afterMonths d 12).valid ∧
        e = .covers (agencyPeriods ca) d.stamp (ISO.afterMonths d 12).stamp) := by
  cases notice : s.requiredNotice <;>
     simp [reopening,notificationYear,notice,Payout.reopened,Payout.relyOnWaiver] <;> grind

def repurchase (later : Bool) : Reacquisition :=
  ⟨Payout.redemption (Payout.redemptionTest .parent true later),true,some ⟨2025,10,3⟩⟩

theorem redemption_for_stock (s : Redemption) (b : Bool) :
   some (Payout.exchange s)=some b ↔
     (b ↔ independent s ∨ s.demandRedemptionOpenPublicRIC ∨
       (s.allStockTerminatedIgnoringFamily ∧
          (¬s.familyRequired ∨ (canWaive s.waiver ∧ ¬s.waiver.subsequentAcquisitionWithinTenYearsNotInherited)))) := by
   simp [Payout.exchange,Payout.reopened,Payout.relyOnWaiver]; grind

def estateCap (p : Payout.Executor) :=
    if Payout.permissible p then some (Payout.afterDeath p) else none

theorem estate_exchange_cap (x : Payout.Executor) (v : Nat) :
   estateCap x=some v ↔
   Payout.permissible x ∧
   let onTime := x.distributedDay ≤ Payout.close x
   let large := 7*(x.estate-x.deductions2053and2054) < 20*Payout.concentration x
   let normal := min x.amountDistributed (Payout.residual x)
   ((¬onTime ∨ ¬large) ∧ v=0 ∨
     onTime ∧ large ∧
      ((x.distributedDay ≤ x.fourthAnniversaryDay ∧ v=normal) ∨
       (x.distributedDay > x.fourthAnniversaryDay ∧ v=min normal (min x.unpaidImmediatelyBefore x.paidFollowingYear)))) := by
    simp [estateCap,Payout.afterDeath]; grind

def reviewedSale (s : Payout.RelatedSale) :=
   DRD.validStake s.issuerControlsAcquirer && DRD.validStake s.sellersControlIssuer &&
     DRD.validStake s.sellersControlAcquirer && s.neitherTaxedNorCFCEarnings ≤ s.dividendsBeforeForeignRestriction

def portfolioSale (ca : Bool) (s : Payout.RelatedSale) :=
   if reviewedSale s then some (Payout.related ca s) else none

theorem acquirer_exclusion (ca : Bool) (s : Payout.RelatedSale) (b : Bool) :
   some (Payout.noAcquirerEP ca s)=some b ↔
    (b ↔ (¬ca ∨ s.acquisitionStamp ≥ 20150101) ∧ s.foreignAcquirer ∧
     s.dividendsBeforeForeignRestriction < 2*s.neitherTaxedNorCFCEarnings) := by
    simp [Payout.noAcquirerEP]; grind

theorem acquisition_dividend (ca : Bool) (s : Payout.RelatedSale) (r : Payout.RelatedResult) :
   portfolioSale ca s=some r ↔
    reviewedSale s ∧
    let subsidiary := Payout.control304 s.issuerControlsAcquirer
    let common := Payout.control304 s.sellersControlIssuer && Payout.control304 s.sellersControlAcquirer
    let buyer := min s.subjectAfterLoanExceptions (if Payout.noAcquirerEP ca s then 0 else s.eligibleBuyerEP)
    let seller := min (s.subjectAfterLoanExceptions-buyer) s.eligibleIssuerEP
    (¬subsidiary ∧ ¬common ∧ r = .independent) ∨
     (subsidiary ∨ common) ∧
       ((s.qualifiesExchangeTestingIssuer ∧ r = .exchange subsidiary) ∨
        (¬s.qualifiesExchangeTestingIssuer ∧ r = .distribution subsidiary buyer seller (s.subjectAfterLoanExceptions-buyer-seller))) := by
     simp [portfolioSale,Payout.related]; grind

def overseasBuyer (stamp fraction : Nat) : Payout.RelatedSale :=
   ⟨⟨0,0⟩,⟨5000,4800⟩,⟨4200,5000⟩,100000,false,true,80000,100000,fraction,30000,stamp⟩
end TaxLaw.EntityIncomeLaw
