import TaxLaw.UseAdministration
import TaxLaw.VehicleFlow
import TaxLaw.TravelUse
namespace TaxLaw.PurchaseTax
open Lean
open SalesAct Retail

theorem timing (c : Collection) (v : Variant) :
    let reached := c.soldForUseHere ∧ engaged c v ∧ ¬c.applicable6292or6293OrExemption
    let dueAt := collecting c v
    (dueAt = .noDutyHere ↔ ¬reached) ∧ (dueAt = .leasePayment ↔ reached ∧ c.taxableLease) ∧
    (dueAt = .taxableUse ↔ reached ∧ ¬c.taxableLease ∧ c.taxableOnlyLater) ∧
    (dueAt = .sale ↔ reached ∧ ¬c.taxableLease ∧ ¬c.taxableOnlyLater) := by
  simp [collecting]; grind

theorem engagement (c : Collection) :
    let r := c.retailer
    engaged c .economic ↔
      r.officeOrPlace ∨ representative r.representative ∨ c.rentalsOfPropertyHere ∨
      c.otherSubstantialOrFederallyAllowed ∨ r.otherEstablishedStateDuty ∨
      50000000 < r.stateDeliveries.prior.sum ∨ 50000000 < r.stateDeliveries.beforeThisSale.sum := by
  simp [engaged,physical,stateNexus,reaches,California.Sales.economicNexusCents]; grind

theorem mail_before (c : Collection) :
    engaged c .original ↔ physical c ∨
      (¬physical c ∧ c.congressionalAuthorization ∧ c.recurringSubstantialMailOrdersAndStateBenefits) ∨
      (c.otherSubstantialOrFederallyAllowed ∧
        (¬c.independentGeneralNetworkOrdersOnly ∨ c.congressionalAuthorization)) := by
  simp [engaged,mailOnly,and_assoc]

theorem court_trigger (c : Collection) :
    variant c = some .alternative ↔ c.date.stamp ≥ 20190401 ∧
      ∃ d, c.finalJudicialTrigger = some d ∧ d.stamp ≤ c.date.stamp := by
  cases h : c.finalJudicialTrigger <;> simp [variant,h] <;> grind

theorem alternative (c : Collection) :
    engaged c .alternative ↔ physical c ∨ c.otherSubstantialOrFederallyAllowed ∨
      c.qualifyingCombinedAndControlledServices ∨ ∃ r, c.referralAgreement = some r ∧ referral r := by
  cases h : c.referralAgreement <;> simp [engaged,h,or_assoc]

theorem referral_rule (r : Referral) :
    referral r ↔ r.paidReferralsInCA ∧ (¬r.ad ∨ r.basedOnSales) ∧
      (¬r.localWebsite ∨ r.targetedSolicitation) ∧ 1000000 < r.previous12MonthsReferredCents ∧
       100000000 < r.previous12MonthsTotalCents ∧ ¬r.establishedLackOfQualifyingReferrals := by
  simp [referral,and_assoc]

-- Collection duty and receipt do not displace civil-process
-- jurisdiction. Original mail-only limitation is version-specific.
structure Directive where
  reason : WhenDue
  prescribedReceipt : Bool
  limitedToParts1And1_5 : Bool
  civilProcessJurisdictionLimited : Bool

def details (c : Collection) (v : Variant) : Directive :=
  ⟨collecting c v, collecting c v != .noDutyHere, v == .original && mailOnly c, false⟩

theorem receipt_scope (c : Collection) (v : Variant) :
    let d := details c v
    (d.prescribedReceipt ↔ collecting c v ≠ .noDutyHere) ∧
    (d.limitedToParts1And1_5 ↔ v = .original ∧ mailOnly c) ∧
    ¬d.civilProcessJurisdictionLimited := by simp [details]

theorem debtor (z : VehicleFlow.Settlement) (excess returned : Nat) :
    let due := VehicleFlow.obligations z
    (due.1 = 0 ↔ VehicleFlow.brokerRelease z ∨
      z.useDue ≤ z.distinctStatePayment + z.separateValid6203ReceiptTax) ∧
    (VehicleFlow.debt due.2 excess returned = due.2 ↔ excess ≤ returned) := by
  unfold VehicleFlow.obligations VehicleFlow.debt; grind

theorem other_payment (t : VehicleFlow.Interstate) :
    let c := VehicleFlow.distribute t (VehicleFlow.eligible t)
    c.allowed = min (VehicleFlow.total t)
      (if t.caPeriodicMeasure then
        t.sameItemTaxOrReimbursementPaidBeforeUse - t.priorLeasePeriodsAmongPaid
       else t.sameItemTaxOrReimbursementPaidBeforeUse) := by
  cases h : t.caPeriodicMeasure <;> simp [VehicleFlow.distribute,VehicleFlow.eligible,h]

-- §6406 adds a rule for sales of qualifying digital products on
-- January 1, 2027. The 2025 form route never takes this sales credit.
def otherSaleCredit (year : Nat) (v : Shops.PriorTax) :=
  if year < 2027 then 0 else Shops.allowanceAfter {v with sale := true}

theorem electronic_only (y : Nat) (v : Shops.PriorTax) :
    otherSaleCredit y v =
      if 2027 ≤ y ∧ v.digitalByRemoteOrElectronic ∧ v.timeOfSaleByRetailerOrBeforeLocalUse ∧
        ¬v.bothPeriodicEarlierLease then min v.imposedHere v.paidOnSameToOtherStateLocalOrDC else 0 := by
  simp [otherSaleCredit,Shops.allowanceAfter]; grind
end TaxLaw.PurchaseTax
