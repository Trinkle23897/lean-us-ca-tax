import TaxLaw.ResaleTerms
namespace TaxLaw.Conditional
open Lean
open Quoted California Sales
set_option maxRecDepth 20000

-- Only ordinary goods, identified amounts, no disqualifying
-- non-resale use in the first two cases. The seller has a
-- duty to collect where kind is taxableUse for CA delivery.
inductive Evidence where
  | unproved | resold | heldOnly | buyerReportedDirectly | buyerPaidOnAssessment
  deriving Repr, ToJson, FromJson, DecidableEq

structure Disposition where
  certificate : Option ProofOfResale
  otherFactsEstablishedBySeller : Evidence
  deriving Repr, FromJson, ToJson

def obtained (d : Disposition) := d.certificate.any (fun p => resaleStatement p.wording)

def burden (d : Disposition) := !d.certificate.any protectedByCertificate

def relieved (d : Disposition) := !burden d || d.otherFactsEstablishedBySeller != .unproved

theorem alternative_evidence (d : Disposition) :
    interpret (.implication saleBurden) (some true) (given (obtained d)) = implied (!obtained d) ∧
    interpret (.implication useBurden) (some true) (given (obtained d)) = implied (!obtained d) ∧
    (obtained d = false → burden d) ∧
    (burden d → (relieved d ↔ d.otherFactsEstablishedBySeller ≠ .unproved)) := by
  refine ⟨consequences saleBurden (by decide) _,consequences useBurden (by decide) _,?_,?_⟩
  · cases h : d.certificate <;> simp [obtained,burden,h,protectedByCertificate,
       ordinaryPaper,Retail.resaleProof,explained,LocalReading.met,paper] <;> grind
  · intro h; simp [relieved,h]

structure Withdrawal where
  firstUsed : Date
  place : Location
  deriving Repr, FromJson, ToJson

structure Inquiry where
  kind : Kind
  purchased : Date
  place : Location
  priceCents : Nat
  evidence : Disposition
  tookForOwnUseAfterGoodFaithResalePurchase : Option Withdrawal
  ordinarySitusDutyEvidenceAndNoOtherReliefConfirmed : Bool
  deriving Repr, FromJson, ToJson

structure Exposure where
  burdenOnSeller : Bool
  noPermitRegulatoryPath : Bool
  sellerRelieved : Bool
  salesTaxExposureCents : Nat
  dutyToCollectExposureCents : Nat
  buyerUseTaxAtWithdrawalBeforePaymentsCents : Option Nat
  deriving Repr, ToJson

def obligations (d : Disposition) (t : Kind) (retail : Nat) (later : Option Nat) : Exposure :=
  let n := if relieved d then 0 else retail
  ⟨burden d,d.certificate.any explained,relieved d, if t == .retailSale then n else 0,
     if t == .taxableUse then n else 0, later⟩

theorem separate_liabilities (d : Disposition) (t : Kind) (n : Nat) (b : Option Nat) :
    let v := obligations d t n b
    v.salesTaxExposureCents + v.dutyToCollectExposureCents = (if relieved d then 0 else n) ∧
      v.buyerUseTaxAtWithdrawalBeforePaymentsCents = b := by
  cases t <;> simp [obligations]

def exposure (x : Inquiry) : Except String Exposure := do
  let d := x.evidence
  if !x.ordinarySitusDutyEvidenceAndNoOtherReliefConfirmed then
    throw "Check duties, certificate scope, pricing and evidence. Exclude exceptions, credits, misuse and interposition."
  let s ← compute ⟨x.purchased,x.place,x.kind,x.priceCents,.ordinary,0⟩
  let mut later := none
  if let some w := x.tookForOwnUseAfterGoodFaithResalePurchase then
    if w.firstUsed.stamp < x.purchased.stamp || !relieved d ||
      d.otherFactsEstablishedBySeller == .resold || d.otherFactsEstablishedBySeller == .heldOnly then
      throw "Check seller relief, disposition, whether the same transaction bore sales tax and the date of use"
    let z ← compute ⟨w.firstUsed,w.place,.taxableUse,(SalesAct.measure x.priceCents .other).1,.ordinary,0⟩
    later := some z.grossCents
  return obligations d x.kind s.grossCents later

def ordinaryDoc (onTime : Bool) : ProofOfResale :=
  ⟨false,onTime,false,false,true,.issued true,true,true,true,false,true,.explicitlyForResale⟩

def saleRecord (onTime proved : Bool) : Inquiry :=
  ⟨.retailSale,⟨2025,2,10⟩,.verifiedAllIn 72500,300000,
    ⟨some (ordinaryDoc onTime),if proved then .resold else .unproved⟩,none,true⟩

def collectionDuty : Inquiry := {saleRecord false false with kind := .taxableUse}

def divertedStock : Inquiry :=
  {saleRecord true false with
     tookForOwnUseAfterGoodFaithResalePurchase := some ⟨⟨2025,5,3⟩,.verifiedAllIn 82500⟩}

def explanation (sufficient : Bool) : Inquiry :=
  let doc := {ordinaryDoc true with permit := .noneRequiredNoSalesHere sufficient}
  {saleRecord true false with evidence := ⟨some doc,.unproved⟩}
end TaxLaw.Conditional
