import TaxLaw.MarketplaceOnBothForms
import TaxLaw.SaleDispositions
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Conditional (ProofOfResale Disposition licensed permitEvidence)

/-- The statutory conditions are necessary. The separate regulatory
    path covers a buyer with no permit requirement and an explanation. -/
structure CertificateTest where
    statutoryCredentials : Bool
    statutoryContents : Bool
    ordinaryRelief : Bool
    alternativeNoPermitUnder1668 : Bool
    deriving Repr,ToJson,DecidableEq

def testDocument (x : ProofOfResale) : CertificateTest :=
   let c := Conditional.paper x
   ⟨LocalReading.necessary false c,licensed x.permit && LocalReading.necessary true c,
    Conditional.ordinaryPaper x,Conditional.explained x⟩

theorem requirements_and_explanation (x : ProofOfResale) (r : CertificateTest) :
   some (testDocument x)=some r ↔
     (r.statutoryCredentials ↔ licensed x.permit ∧ x.beliefInGoodFaith ∧ x.salesBusiness) ∧
     (r.statutoryContents ↔ x.permit = .issued true ∧ x.authorizedSignatureAndNameAndAddress ∧
         x.identifiesGoods ∧ x.inProperFormOtherwise) ∧
     (r.ordinaryRelief ↔ r.statutoryCredentials ∧ r.statutoryContents ∧ Conditional.timely x ∧
       Conditional.resaleStatement x.wording ∧ ¬x.revokedInWritingBeforeSale) ∧
     r.alternativeNoPermitUnder1668=Conditional.explained x := by
    have number : licensed x.permit ∧ permitEvidence x.permit ↔ x.permit = .issued true := by
       cases x.permit <;> simp [licensed,permitEvidence]
    cases r
    simp [testDocument,LocalReading.necessary,Conditional.ordinaryPaper,Conditional.paper,Retail.resaleProof]
    grind

/-- Relevant seller and tangible property. Without delivery to the
    state, §6241 creates no such presumption. The independent
    evidence discharges exposure, even if the seller bore the burden. -/
structure SaleEvidence where
   receiptsFromSaleWithinSalesTaxSitus : Bool
   forDeliveryInCA : Bool
   evidence : Disposition
   deriving Repr,ToJson,FromJson

def subjectPresumption (useTax : Bool) (q : SaleEvidence) :=
   if useTax then q.forDeliveryInCA else q.receiptsFromSaleWithinSalesTaxSitus

inductive ProofResult where
   | beyondPresumption | certificateRelief | sellerProvedOtherwise | burdenNotMet
   deriving Repr,ToJson,DecidableEq

def exposureByProof (useTax : Bool) (x : SaleEvidence) : ProofResult :=
   if !subjectPresumption useTax x then .beyondPresumption
   else if !Conditional.burden x.evidence then .certificateRelief
   else if Conditional.relieved x.evidence then .sellerProvedOtherwise else .burdenNotMet

theorem taxable_until_proved (useTax : Bool) (x : SaleEvidence) (v : ProofResult) :
   some (exposureByProof useTax x)=some v ↔
    (v = .beyondPresumption ↔ ¬subjectPresumption useTax x) ∧
    (v = .certificateRelief ↔ subjectPresumption useTax x ∧
          x.evidence.certificate.any Conditional.protectedByCertificate) ∧
    (v = .sellerProvedOtherwise ↔ subjectPresumption useTax x ∧ Conditional.burden x.evidence ∧
          x.evidence.otherFactsEstablishedBySeller≠.unproved) ∧
    (v = .burdenNotMet ↔ subjectPresumption useTax x ∧ Conditional.burden x.evidence ∧
          x.evidence.otherFactsEstablishedBySeller = .unproved) := by
    cases v <;> simp [exposureByProof,Conditional.relieved,Conditional.burden] <;> grind

def dutyRecord (timely proved : Bool) : SaleEvidence :=
   ⟨true,true,(Conditional.saleRecord timely proved).evidence⟩

theorem matching_exposures (s : SaleEvidence) (useTax : Bool) (tax : Nat)
    (a : subjectPresumption useTax s) :
    let x := Conditional.obligations s.evidence (if useTax then .taxableUse else .retailSale) tax none
    x.salesTaxExposureCents+x.dutyToCollectExposureCents =
      if exposureByProof useTax s = .burdenNotMet then tax else 0 := by
    dsimp only
    rw [(Conditional.separate_liabilities _ _ _ _).1]
    simp [exposureByProof,a,Conditional.relieved]
    grind
end TaxLaw.RetailTransactionsLaw
