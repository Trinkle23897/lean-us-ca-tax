import TaxLaw.PermitAssignment
import TaxLaw.DigitalThreshold
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights
deriving instance Repr, ToJson, FromJson for TraderRights.Direct,PaymentCertificate

inductive PermitSignature where
  | proprietor (signedByOwner : Bool)
  | associationOrFirm (memberOrPartner : Bool)
  | corporation (executiveOrSpecificallyAuthorized : Bool)
  deriving Repr, ToJson, FromJson

def PermitSignature.valid : PermitSignature → Bool
  | .proprietor ok | .associationOrFirm ok | .corporation ok => ok

inductive SelfPay where
  | assume (holder : TraderRights.Direct)
  | obtain (sales : Bool) (x : SalesAct.Digital) (applicant : Applicant) (signature : PermitSignature)
  | certify (year : Nat) (q : PaymentCertificate)
  deriving Repr, ToJson, FromJson

inductive SelfPayEffect where
  | inapplicable
  | mayIssue (eligible accelerateAsRequested retailerAllocationWithEachReturn : Bool)
  | additionalPenalties (retailerProvisions : Bool) (misallocationCents : Nat)
  | usePermit (terms : Permit) (additionalApplicationStepsRequired : Bool)
  | acceptedCertificate (relieveCollection soleSalesLiabilityIncludingInterestPenalties : Bool)
      (liableAndAllocateAtFirstUse : Option String)
  deriving Repr, ToJson, DecidableEq

def operativePermit (k : String) (year : Nat) :=
  if year≥2027 then k=="amended7051.3" else k=="prior7051.3"

def payForSeller (k : String) : ProcedureRule SelfPay SelfPayEffect
  | .assume q => do
    if k="7051.1" then
      let may := q.sellerPermit && q.agreesAssumeRetailerTax &&
        q.facilitatesCollectionMutualConvenienceNoTaxOrCashLossFound
      return .onlyWhen may (.mayIssue false false q.permitGranted)
        (.mayIssue true (q.accelerationDays≤10) q.permitGranted)
    guard (k=="7051.2")
    let likeSeller := q.certificateGiven && q.unpaidTimely
    return ⟨q.permitGranted,q.negligenceOrIntentionalDisregard,.inapplicable,
      .additionalPenalties likeSeller 0,.additionalPenalties likeSeller (Merchants.nearest q.misallocatedCents 10)⟩
  | .obtain sales q a sign => do
    guard (["prior7051.3","amended7051.3"].contains k && q.year≥2025)
    let shifted := SalesAct.remote sales q
    guard (!operativePermit k q.year || shifted  !=  .requireReview)
    let valid := a.properlyFiled && sign.valid
    let form := {a with properlyFiled:=valid}
    let terms := process (q.year≥2027) (shifted == .buyerSelfAssessWithPermit) form
    return .onlyWhen (operativePermit k q.year) .inapplicable
      (.usePermit terms (!valid || terms.registerAllFirstUseLocations))
  | .certify year q => do
    guard (["prior7051.3","amended7051.3"].contains k && year≥2025)
    let r := reassignment q
    return .onlyWhen (operativePermit k year) .inapplicable
      (.acceptedCertificate r.1 r.2.1 (r.2.2.map Prod.snd))

def allocationError (days : Nat) (careless : Bool) :=
  SelfPay.assume ⟨true,true,true,days,true,true,true,93000,careless⟩

theorem different_seller_sanctions :
  resolve (payForSeller "7051.1") (allocationError 11 true)=some (.mayIssue true false true) ∧
  resolve (payForSeller "7051.2") (allocationError 10 false)=some (.additionalPenalties true 0) ∧
  resolve (payForSeller "7051.2") (allocationError 10 true)=some (.additionalPenalties true 9300) :=
  by decide +kernel

def crossingPermit (year receipts prior : Nat) : SelfPay :=
  .obtain true ⟨year,true,false,none,0,receipts,false,false,false,false,false⟩
    ⟨true,true,prior,false,false,false⟩ (.corporation true)

theorem calendar_and_threshold :
  resolve (payForSeller "amended7051.3") (crossingPermit 2025 500000001 50000000)=some .inapplicable ∧
  resolve (payForSeller "prior7051.3") (crossingPermit 2025 500000001 50000000)=
    some (.usePermit ⟨true,false,none,false,false⟩ false) ∧
  resolve (payForSeller "amended7051.3") (crossingPermit 2027 500000000 0)=
    some (.usePermit ⟨false,false,none,false,false⟩ false) ∧
  resolve (payForSeller "amended7051.3") (crossingPermit 2027 500000001 0)=
    some (.usePermit ⟨false,true,some 12,true,true⟩ true) := by decide +kernel

theorem mandatory_permit_requires_threshold (sale : Bool) (x : SalesAct.Digital) (a : Applicant)
    (needed : (process true (SalesAct.remote sale x == .buyerSelfAssessWithPermit) a).mandatoryRemote) :
    GoodsLaw.Crossed sale x ∧ ¬ x.departmentGrantedEfficientWaiver := by
  have eq : SalesAct.remote sale x = .buyerSelfAssessWithPermit := by simpa [process] using needed
  exact (GoodsLaw.crossing_order_itself sale x .buyerSelfAssessWithPermit).mp (by rw [eq])

theorem permit_authority (k : String) (x : SelfPay) (v : SelfPayEffect) :
    resolve (payForSeller k) x=some v ↔ permits (payForSeller k) x v :=
  prescribed_effect (payForSeller k) x v
end TaxLaw.ReturnsAndCollectionLaw
