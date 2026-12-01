import TaxLaw.CheckCorporateDealerSchedule

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)

structure ReportedAmount where
  submitted : Date
  reportedSalesCents : Nat
  reportedTaxCents : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

structure DealerFiling where
  transaction : DealerSale
  notifiedOfDMVPaymentMethod : Bool
  reportingPeriodBegan : Date
  salesTaxCents : Nat
  districtUseTaxCents : Nat
  application : Option ReportedAmount
  delinquentRegistrationOrTransferPenalty : Bool
  unpaidWhenRequiredCents : Nat
  untimely6452 : Bool
  deriving Repr, ToJson, FromJson

def coherentFiling (f : DealerFiling) :=
  let t := f.transaction
  t.sale.valid && t.sale.stamp ≤ t.asOf.stamp &&
    (t.license != .licensed11700 || t.decision.all (fun q =>
       t.originallyLicensed.valid && t.originallyLicensed.stamp ≤ q.assessed.stamp &&
       q.timelyReturnsPaymentsPrepaymentsForLastTwelveQuarters.length == 12 && authorized q t.asOf)) &&
    (!licensedRetail t ||
      (t.originallyLicensed.valid && t.originallyLicensed.stamp ≤ t.sale.stamp && t.startApprovedForOperationalNeeds.all Date.valid &&
       Registration.withinSchedule (dealerRecord t) &&
       f.reportingPeriodBegan.valid && f.reportingPeriodBegan.stamp ≤ t.sale.stamp &&
       f.application.all (fun r => r.submitted.valid &&
         t.sale.stamp ≤ r.submitted.stamp && r.submitted.stamp ≤ t.asOf.stamp) &&
       f.unpaidWhenRequiredCents ≤ f.salesTaxCents + f.districtUseTaxCents))

def filingGap := "Sale, report, license dates, approved schedule, grant and notice evidence, or payment record"

def dmvFiling (f : DealerFiling) : Registration.Application :=
  ⟨f.application.map (fun r => r.submitted.stamp), f.delinquentRegistrationOrTransferPenalty,
    f.unpaidWhenRequiredCents, f.untimely6452⟩

def amountAlreadyFiled (f : DealerFiling) :=
  if 20250627 ≤ f.transaction.asOf.stamp && 20210101 ≤ f.reportingPeriodBegan.stamp
    then f.application else none

def RetroactiveFiling (f : DealerFiling) (r : Option ReportedAmount) :=
  (f.transaction.asOf.stamp < 20250627 ∨ f.reportingPeriodBegan.stamp < 20210101) ∧ r = none ∨
  (20210101 ≤ f.reportingPeriodBegan.stamp ∧ 20250627 ≤ f.transaction.asOf.stamp ∧ r = f.application)

theorem retroactive_for_amount_reported (f : DealerFiling) (r : Option ReportedAmount) :
    amountAlreadyFiled f = r ↔ RetroactiveFiling f r := by
  simp [amountAlreadyFiled,RetroactiveFiling]
  grind

def DefaultsFor (a : Registration.Application) (c : Registration.Default) :=
  (c.penalty6591NoInterestForApplication ↔
    (∃ d, a.submittedStamp = some d) ∧ a.lateAndSubjectToRegistrationPenalty) ∧
  c.chapter5OnUnpaidAmount = a.unpaidWhenRequired

theorem independent_application_and_tax_defaults (a : Registration.Application) (c : Registration.Default) :
    Registration.defaults a = c ↔ DefaultsFor a c := by
  rcases c with ⟨late,unpaid⟩
  cases h : a.submittedStamp <;> simp [Registration.defaults,DefaultsFor,h] <;> grind

inductive DealerPayment where
  | outsideDealerSale
  | directlyToCDTFA (cents : Nat) (defaultsWhenPhaseBegan : Option Registration.Default)
  | statutoryDMVWithCDTFADirectPendingNotice (cents : Nat) (deemedFiledOnlyFor : Option ReportedAmount)
      (defaults : Registration.Default)
  | toDMVAsCDTFAAgent (cents : Nat) (deemedFiledOnlyFor : Option ReportedAmount)
      (defaults : Registration.Default)
  deriving Repr, ToJson, DecidableEq

def salesAndDistrict (f : DealerFiling) := f.salesTaxCents + f.districtUseTaxCents

def sendPayment (f : DealerFiling) : DealerPayment :=
  if !licensedRetail f.transaction then .outsideDealerSale else
  let defaults := Registration.defaults (dmvFiling f)
  if !remitsToDMV f.transaction then
    let active := Registration.start (dealerRecord f.transaction) ≤ f.transaction.sale.stamp
    .directlyToCDTFA (salesAndDistrict f) (if active then some defaults else none)
  else if !f.notifiedOfDMVPaymentMethod then
    .statutoryDMVWithCDTFADirectPendingNotice (salesAndDistrict f) (amountAlreadyFiled f) defaults
  else .toDMVAsCDTFAAgent (salesAndDistrict f) (amountAlreadyFiled f) defaults

def PayThrough (f : DealerFiling) : DealerPayment → Prop
  | .outsideDealerSale => ¬CoveredDealerSale f.transaction
  | .directlyToCDTFA n c => CoveredDealerSale f.transaction ∧ ¬ByVehicleDepartment f.transaction ∧
      n = f.districtUseTaxCents + f.salesTaxCents ∧
      ((f.transaction.sale.stamp < Registration.start (dealerRecord f.transaction) ∧ c = none) ∨
       (Registration.start (dealerRecord f.transaction) ≤ f.transaction.sale.stamp ∧
         ∃ d, c = some d ∧ DefaultsFor (dmvFiling f) d))
  | .statutoryDMVWithCDTFADirectPendingNotice n r c => ByVehicleDepartment f.transaction ∧
      ¬f.notifiedOfDMVPaymentMethod ∧ n = f.districtUseTaxCents + f.salesTaxCents ∧
        RetroactiveFiling f r ∧ DefaultsFor (dmvFiling f) c
  | .toDMVAsCDTFAAgent n r c => ByVehicleDepartment f.transaction ∧ f.notifiedOfDMVPaymentMethod ∧
      n = f.districtUseTaxCents + f.salesTaxCents ∧ RetroactiveFiling f r ∧ DefaultsFor (dmvFiling f) c

theorem payment_route (f : DealerFiling) (p : DealerPayment) : sendPayment f = p ↔ PayThrough f p := by
  have d := (class_and_deadline f.transaction 0).1
  have q := phased_automatic_and_actual f.transaction
  have s : ByVehicleDepartment f.transaction → CoveredDealerSale f.transaction := And.left
  cases p <;> simp [PayThrough,sendPayment,salesAndDistrict,←retroactive_for_amount_reported,
    ←independent_application_and_tax_defaults,←d,←q] <;> grind

structure VehicleDealership where
  payment : DealerPayment
  statutoryPhaseDeadline : Option Nat
  volumeAndStandingPermittedGrantAtTest : Bool
  revocationConditionsMetAsOf : Bool
  section6452ReturnStillDueForDealer : Bool
  dmvMustAdoptAdditionalImplementationRequirementsByRegulation : Bool
  registrationApplicationUnderPartOneWhenDeemedReturn : Bool
  deriving Repr, ToJson, DecidableEq

def dealer2025 (f : DealerFiling) : VehicleDealership :=
  let t := f.transaction
  ⟨sendPayment f,if licensedRetail t then some (Registration.latest (dealerRecord t)) else none,
   t.license == .licensed11700 && t.decision.any eligibleGrant,
   t.license == .licensed11700 && t.decision.any (fun q => canRevokeOn q t.asOf),
   licensedRetail t, true,
   remitsToDMV t && (amountAlreadyFiled f).isSome⟩

def Dealership (f : DealerFiling) (v : VehicleDealership) :=
  let t := f.transaction
  PayThrough f v.payment ∧
  ((v.statutoryPhaseDeadline = none ∧ ¬CoveredDealerSale t) ∨
    ∃ d, v.statutoryPhaseDeadline = some d ∧ CoveredDealerSale t ∧ Schedule t d) ∧
  (v.volumeAndStandingPermittedGrantAtTest ↔
     t.license = .licensed11700 ∧ ∃ q, t.decision = some q ∧ QualifiesForGrant q) ∧
  (v.revocationConditionsMetAsOf ↔
     t.license = .licensed11700 ∧ ∃ q, t.decision = some q ∧ AuthorityToRevoke q t.asOf) ∧
  (v.section6452ReturnStillDueForDealer ↔ CoveredDealerSale t) ∧
  v.dmvMustAdoptAdditionalImplementationRequirementsByRegulation ∧
  (v.registrationApplicationUnderPartOneWhenDeemedReturn ↔
     ByVehicleDepartment t ∧ ∃ r, RetroactiveFiling f (some r))

theorem deadlines_and_powers (f : DealerFiling) (v : VehicleDealership) :
    dealer2025 f = v ↔ Dealership f v := by
  have d := (class_and_deadline f.transaction 0).1
  have lim (k : Option Nat) :
      (if licensedRetail f.transaction then some (Registration.latest (dealerRecord f.transaction))
        else none) = k ↔ ((k = none ∧ ¬CoveredDealerSale f.transaction) ∨
          ∃ n, k = some n ∧ CoveredDealerSale f.transaction ∧ Schedule f.transaction n) := by
    have a (n : Nat) := (class_and_deadline f.transaction n).2
    simp only [←d,←a]
    cases k <;> cases licensedRetail f.transaction <;> simp
  rcases v with ⟨p,k,b,c,u,g,a⟩
  simp only [dealer2025,Dealership,VehicleDealership.mk.injEq,lim,←payment_route,←d,
    ←phased_automatic_and_actual,←retroactive_for_amount_reported]
  cases f.transaction.decision <;> cases amountAlreadyFiled f <;>
    simp [←thirty_day_notice,←eligibility_at_issuance] <;> grind

def dealerOrder (f : DealerFiling) :=
  let day := f.transaction.asOf
  requireFacts (coherentFiling f) filingGap <|
    underText (versionAt dealerFormer dealerCurrent 20250627 day) dealerCurrent day (dealer2025 f)

def DealerTax (f : DealerFiling) (y : Outcome (Enactment VehicleDealership)) :=
  let day := f.transaction.asOf
  Supported (coherentFiling f) filingGap
    (VersionOf (SelectedText dealerFormer dealerCurrent 20250627 day) dealerCurrent day (Dealership f) y) y

theorem authorized_payment_and_limited_return (f : DealerFiling) (y : Outcome (Enactment VehicleDealership)) :
    dealerOrder f = y ↔ DealerTax f y := by
  apply supported Iff.rfl
  exact edition (takes_effect _ _ _ _) (deadlines_and_powers _) _

def juneReturn : DealerFiling :=
  ⟨⟨⟨2025,6,27⟩,⟨2025,5,3⟩,.licensed11700,⟨2022,2,18⟩,true,true,.other,
      false,false,72,none,none⟩,true,⟨2025,4,1⟩,72500,1000,
    some ⟨⟨2025,5,10⟩,1000000,73500⟩,false,0,false⟩

def usedCarTax := rule DealerTax dealerOrder authorized_payment_and_limited_return juneReturn

theorem retrospective_filing_keeps_6452 :
    amountAlreadyFiled {juneReturn with transaction.asOf := ⟨2025,6,26⟩} = none ∧
    sendPayment juneReturn = .toDMVAsCDTFAAgent 73500 juneReturn.application ⟨false,0⟩ ∧
    (dealer2025 juneReturn).section6452ReturnStillDueForDealer ∧
    sendPayment {juneReturn with notifiedOfDMVPaymentMethod := false} =
      .statutoryDMVWithCDTFADirectPendingNotice 73500 juneReturn.application ⟨false,0⟩ := by
  decide +kernel

def julyRelease : Permission :=
  ⟨⟨2025,7,1⟩,1000,0,List.replicate 12 true,true,true,some ⟨2025,7,2⟩,some ⟨2025,8,2⟩⟩

theorem exemption_survives_thirty_days :
    ¬eligibleGrant {julyRelease with retailVehiclesCurrentCalendarYear := 999} ∧
    eligibleGrant julyRelease ∧ ¬canRevokeOn julyRelease ⟨2025,8,1⟩ ∧
    canRevokeOn julyRelease ⟨2025,8,2⟩ ∧ protectedOn julyRelease ⟨2025,8,1⟩ ∧
    ¬protectedOn julyRelease ⟨2025,8,2⟩ := by decide +kernel

theorem exemption_only_changes_collection_route :
    let record := { juneReturn with
      transaction.sale := ⟨2025,7,10⟩
      transaction.asOf := ⟨2025,9,1⟩
      transaction.decision := some julyRelease
      reportingPeriodBegan := ⟨2025,7,1⟩
      application := some ⟨⟨2025,8,15⟩,0,0⟩
      delinquentRegistrationOrTransferPenalty := true
      unpaidWhenRequiredCents := 73500
      untimely6452 := true }
    coherentFiling record ∧ sendPayment record = .directlyToCDTFA 73500 (some ⟨true,73500⟩) := by
  decide +kernel

end TaxLaw.CheckCorporate
