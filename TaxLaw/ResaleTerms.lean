import TaxLaw.SaleTerms
namespace TaxLaw.Conditional
open Lean
open Quoted Retail California
set_option maxRecDepth 20000

-- Ordinary, identified resale (Reg. 1668). When the purchaser
-- does not need a permit, use the separate regulatory rule.
inductive Permit where
  | issued (numberShown : Bool)
  | noneRequiredOnlyNontaxable (sufficientExplanation : Bool)
  | noneRequiredNoSalesHere (sufficientExplanation : Bool)
  | missingRequired
  deriving DecidableEq, FromJson, ToJson, Repr

def permitEvidence : Permit → Bool
  | .issued p | .noneRequiredOnlyNontaxable p | .noneRequiredNoSalesHere p => p
  | .missingRequired => false

def licensed : Permit → Bool | .issued _ => true | _ => false

inductive Wording where
  | explicitlyForResale
  | qualifiedCertificate (matchedTimelyOrderRetained itemExpresslyDesignated : Bool)
  | onlyNontaxableOrTaxBlank
  deriving Repr, FromJson, ToJson

def resaleStatement : Wording → Bool
  | .explicitlyForResale => true
  | .qualifiedCertificate q r => q && r
  | .onlyNontaxableOrTaxBlank => false

structure ProofOfResale where
  beforeBilling : Bool
  inNormalBillingAndPaymentCycle : Bool
  noLaterThanDelivery : Bool
  revokedInWritingBeforeSale : Bool
  salesBusiness : Bool
  permit : Permit
  authorizedSignatureAndNameAndAddress : Bool
  identifiesGoods : Bool
  inProperFormOtherwise : Bool
  dated : Bool
  beliefInGoodFaith : Bool
  wording : Wording
  deriving Repr, FromJson, ToJson

def timely (p : ProofOfResale) :=
  p.beforeBilling || p.inNormalBillingAndPaymentCycle || p.noLaterThanDelivery

def paper (p : ProofOfResale) : Certificate :=
  ⟨resaleStatement p.wording,p.beliefInGoodFaith,p.salesBusiness,licensed p.permit,
   p.authorizedSignatureAndNameAndAddress && permitEvidence p.permit,
   p.identifiesGoods,p.inProperFormOtherwise⟩

def ordinaryPaper (p : ProofOfResale) :=
  timely p && !p.revokedInWritingBeforeSale && resaleProof (paper p)

def explained (p : ProofOfResale) :=
  timely p && !p.revokedInWritingBeforeSale && !licensed p.permit && permitEvidence p.permit &&
    p.beliefInGoodFaith && p.salesBusiness && LocalReading.met true (paper p)

def protectedByCertificate (p : ProofOfResale) := ordinaryPaper p || explained p

theorem both_duties (p : ProofOfResale) :
    let cred := LocalReading.necessary false (paper p)
    interpret (.implication salePermit) (some true) (given cred) = required cred ∧
    interpret (.implication usePermit) (some true) (given cred) = required cred ∧
    (ordinaryPaper p ↔ cred ∧ timely p ∧ !p.revokedInWritingBeforeSale ∧ LocalReading.met true (paper p)) := by
  refine ⟨consequences salePermit (by decide) _,consequences usePermit (by decide) _,?_⟩
  simp [ordinaryPaper,resaleProof,LocalReading.met,LocalReading.necessary]
  grind

theorem absent_number (p : ProofOfResale) (k : p.permit = .missingRequired ∨ p.permit = .issued false) :
    protectedByCertificate p = false := by
  rcases k with k|k <;>
    simp [protectedByCertificate,explained,ordinaryPaper,paper,resaleProof,k,permitEvidence,licensed]

theorem no_retroactivity (p : ProofOfResale) :
    (protectedByCertificate p →
      (p.noLaterThanDelivery ∨ p.beforeBilling ∨ p.inNormalBillingAndPaymentCycle) ∧
        !p.revokedInWritingBeforeSale ∧ p.beliefInGoodFaith) ∧
    protectedByCertificate {p with dated := false} = protectedByCertificate p := by
  constructor
  · simp [protectedByCertificate,ordinaryPaper,explained,timely,resaleProof,paper]; grind
  · rfl

theorem order_identifies (p : ProofOfResale) (q : Bool) :
    protectedByCertificate {p with wording := .qualifiedCertificate q false} = false ∧
    protectedByCertificate {p with wording := .onlyNontaxableOrTaxBlank} = false := by
  simp [protectedByCertificate,ordinaryPaper,explained,paper,LocalReading.met,resaleProof,resaleStatement]
end TaxLaw.Conditional
