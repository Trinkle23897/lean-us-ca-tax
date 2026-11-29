import TaxLaw.ConstructionFuel
namespace TaxLaw.ExciseReimbursement
open SourceReading Procedure Merchants Lean
structure Passenger where
 forCompensation : Bool
 publicTransit : Bool
 certifiedNonFranchiseContract : Bool
 exclusiveLocalPUC : Bool
 oneWayMiles : Nat
 singleCityRouteCarrierNotStage : Bool
 inCityMiles : Nat
 totalMiles : Nat
 charterIncluding5353Exceptions : Bool
def sixCents (p : Passenger) (gallons : Nat) :=
 if p.forCompensation && !p.charterIncluding5353Exceptions &&
   (p.publicTransit || p.certifiedNonFranchiseContract ||
    (p.exclusiveLocalPUC && p.oneWayMiles ≤ 50) ||
    (p.singleCityRouteCarrierNotStage && p.totalMiles > 0 &&
     p.inCityMiles ≤ p.totalMiles && 100*p.inCityMiles ≥ p.totalMiles*98))
 then 6*gallons else 0
def expiration (issued : Date) (newCard : Option Date) := earlier (months issued 12) newCard
structure Vendor where
 authorizedSwornUnchangedCredibleCertificate : Bool
 issued : Date
 replaced : Option Date
 relied : Date
 registeredFarmOrExemptBusSale : Bool
 completeTimelyUniqueFormAndInvoice : Bool
 imposedTaxPaidMills : Nat
 includedOrCollected : Bool
 visibleMoreThanDeMinimisDye : Bool
 claimDays : Nat
 exemptBusGallonsRefundedOrExemptUsed : Nat
 deriving Repr,ToJson,FromJson
def certificate (v : Vendor) :=
 v.authorizedSwornUnchangedCredibleCertificate && v.issued.stamp ≤ v.relied.stamp &&
 v.relied.stamp < (expiration v.issued v.replaced).stamp
def vendorEligible (v : Vendor) :=
 v.registeredFarmOrExemptBusSale && v.completeTimelyUniqueFormAndInvoice &&
 !v.includedOrCollected && !v.visibleMoreThanDeMinimisDye && certificate v &&
 v.imposedTaxPaidMills ≥ 200000 && v.claimDays ≥ 7
structure Entitlement where
 certificateExpires : Date
 vendorRefundMills : Nat
 separateBusTaxMills : Nat
 deriving Repr,DecidableEq,ToJson
def refundToVendor (v : Vendor) : Entitlement :=
 ⟨expiration v.issued v.replaced,if vendorEligible v then v.imposedTaxPaidMills else 0,
  10*v.exemptBusGallonsRefundedOrExemptUsed⟩
theorem invoice_excludes (v : Vendor) (h : v.includedOrCollected) :
 (refundToVendor v).vendorRefundMills = 0 := by simp [refundToVendor,vendorEligible,h]
theorem expired_excludes (v : Vendor) (h : (expiration v.issued v.replaced).stamp ≤ v.relied.stamp) :
 (refundToVendor v).vendorRefundMills = 0 := by
 simp [refundToVendor,vendorEligible,certificate,Nat.not_lt_of_ge h]
def certificateCase (v : Vendor) : Except String Entitlement :=
 if !v.issued.valid || !v.relied.valid || v.replaced.any (fun d => !d.valid || d.stamp < v.issued.stamp)
 then .error "Confirm dates of the certificate, replacement and relevant reliance."
 else .ok (refundToVendor v)
def farmSale (expired : Bool) : Vendor :=
 ⟨true,⟨2024,9,15⟩,none,⟨2025,9,if expired then 15 else 12⟩,true,true,233000,false,false,7,0⟩
-- Exact penalty in quarter cents for one certificate.
def misconduct (known gain evade : Bool) (taxCents : Nat) :=
 (known && evade, if known then taxCents else 0,
  if known && (gain || evade) then max 400000 taxCents else 0)
theorem misconduct_floor (gain evade : Bool) (tax : Nat) (p : gain || evade) :
 (misconduct true gain evade tax).2.2 ≥ 400000 := by
 simp only [misconduct,Bool.true_and,p,ite_true]; omega
def interestWindow (diesel onReturn : Bool) (received approved paid : Date) :=
 let twenty := California.Statute.plusDays 20 received
 if onReturn || paid.stamp ≤ twenty.stamp then none else
 if diesel then some (following received 1,following approved 31,"Section 6591.5")
 else some (California.Statute.plusDays 21 received,paid,"PMIA annual yield on preceding date")
def busFare_8101_6 : Article "CA:8101.6" :=
  ⟨onFacts (fun q : Passenger × Nat =>
    let (p,gallons) := q
    sixCents p gallons)⟩
def vendor_60502 : Article "CA:60502" :=
  ⟨onFacts refundToVendor⟩
def invoice_60502_1 : Article "CA:60502.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (includedInPrice,separatelyInvoiced) := q
    !(includedInPrice || separatelyInvoiced))⟩
def taxBus_60502_2 : Article "CA:60502.2" :=
  ⟨onFacts (fun exemptOrRefundedGallonsUsed : Nat => 10 * exemptOrRefundedGallonsUsed)⟩
def validCard_60503 : Article "CA:60503" :=
  ⟨onFacts certificate⟩
def misuse_60503_1 : Article "CA:60503.1" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (certified,soldOrDiverted,tax,penalty,interest) := q
    if certified && soldOrDiverted then tax+penalty+interest else 0)⟩
def falseCard_60503_2 : Article "CA:60503.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (known,gain,evade,taxCents) := q
    misconduct known gain evade taxCents)⟩
def dye_60504 : Article "CA:60504" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (visible,deMinimis) := q
    visible && !deMinimis)⟩
def authenticated_60505_5 : Article "CA:60505.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (approvedMedium,prescribedAuthentication) := q
    approvedMedium && prescribedAuthentication)⟩
def inspect_60506 : Article "CA:60506" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (demand,ignored,_) := q
    (demand && ignored,(none : Option Date)))⟩
def inspect_8104 : Article "CA:8104" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (demand,ignored,refundDate) := q
    (demand && ignored,some (months refundDate 48)))⟩
def pay_60505 : Article "CA:60505" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (validClaim,originalOrAllowedProof,noOriginal,electronicLinkedOriginalShipping,tax) := q
    if validClaim && (originalOrAllowedProof || (noOriginal && electronicLinkedOriginalShipping)) then tax else 0)⟩
def pay_8103 : Article "CA:8103" :=
  ⟨pay_60505.rule⟩
def felony_8103_5 : Article "CA:8103.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (willful,signedOrMade,disbeliefMaterial) := q
    willful && signedOrMade && disbeliefMaterial)⟩
def overTwenty_60511 : Article "CA:60511" :=
  ⟨onFacts (fun q : Bool × Date × Date × Date =>
    let (credit,received,approved,paid) := q
    interestWindow true credit received approved paid)⟩
def overTwenty_8108 : Article "CA:8108" :=
  ⟨onFacts (fun q : Bool × Date × Date × Date =>
    let (credit,received,approved,paid) := q
    interestWindow false credit received approved paid)⟩
def expedited_60512 : Article "CA:60512" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (qualifyingClaim,properOrEquivalent,received) := q
    if qualifyingClaim && properOrEquivalent then some (California.Statute.plusDays 20 received) else none)⟩
def expedited_8109 : Article "CA:8109" :=
  ⟨expedited_60512.rule⟩
end TaxLaw.ExciseReimbursement
