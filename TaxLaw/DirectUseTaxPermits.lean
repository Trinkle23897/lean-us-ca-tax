import TaxLaw.SelfAssessedPrograms
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive PaymentEntity where
  | individual | associationOrPartnership | corporation | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive UsePermitSigner where
  | owner | memberOrPartner | executiveOfficer | specificallyAuthorized | absent
  deriving DecidableEq, Repr, ToJson, FromJson
inductive PermitPublicBody where
  | cityOrCountyOrBoth | redevelopmentAgency | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure UsePermitApplication where
  seeksPermit : Bool
  prescribedFormFiled : Bool
  businessNamePaymentLocationsAndRequestedDetails : Bool
  entity : PaymentEntity
  signer : UsePermitSigner
  agreesToSelfAssessAndPay : Bool
  certifiedCost : Bool
  priorCalendarOwnPurchasesCents : Nat
  priorCalendarLeasedCents : Nat
  certifiedStatus : Bool
  body : PermitPublicBody
  registeredFirstUseSites : List Nat
  deriving Repr, ToJson, FromJson
def signsUseApplication (p : UsePermitApplication) : Bool :=
  match p.entity with
  | .individual => p.signer == UsePermitSigner.owner
  | .associationOrPartnership => p.signer == UsePermitSigner.memberOrPartner
  | .corporation => p.signer == UsePermitSigner.executiveOfficer ||
      p.signer == UsePermitSigner.specificallyAuthorized
  | .other => p.signer == UsePermitSigner.specificallyAuthorized
def certifiedPriorCost (a : UsePermitApplication) :=
  if a.certifiedCost then a.priorCalendarOwnPurchasesCents + a.priorCalendarLeasedCents else 0

structure UsePaymentEvidence where
  validHolderNow : Bool
  issuedAsValidPermitholder : Bool
  registeredRecipient : Bool
  prescribedCertificate : Bool
  signedHolderNameAddressAndPermitNumber : Bool
  revised : Bool
  withdrawn : Bool
  revocationActuallyNotifiedToRecipient : Bool
  recipientAcceptedInGoodFaith : Bool
  laterDeterminedSalesInstead : Bool
  purchasesSubjectToUseTax : Bool
  actualFirstUseSites : List BusinessPlace
  deriving Repr, ToJson, FromJson
def useCertificate (c : UsePaymentEvidence) : TraderRights.PaymentCertificate :=
  ⟨c.issuedAsValidPermitholder && c.registeredRecipient && c.prescribedCertificate &&
      c.signedHolderNameAddressAndPermitNumber,
    !c.revised && !c.withdrawn && !c.revocationActuallyNotifiedToRecipient,
    c.recipientAcceptedInGoodFaith,c.laterDeterminedSalesInstead,"§6009"⟩
def continuingUseCertificate (x : UsePaymentEvidence) :=
  let c := useCertificate x
  c.issuedByValidHolderInFormToRegisteredSeller &&
    c.beforeRevisionWithdrawalOrActualNoticeOfRevocation
def retailerUseCertificateRelief (x : UsePaymentEvidence) :=
  (TraderRights.reassignment (useCertificate x)).1

structure DirectUseRequest where
  date : Date
  digital : Option DigitalAssessment
  applicant : UsePermitApplication
  evidence : UsePaymentEvidence
  deriving Repr, ToJson, FromJson
def expectedPermitSites (q : DirectUseRequest) :=
  (q.digital.map (fun d => d.deal.account.expectedFirstUses)).getD []
def needsDigitalPermit (q : DirectUseRequest) :=
  q.digital.any (fun d => civilDay d.deal.sale.date ≤ civilDay q.date &&
    digitalParty d.salesTaxAtIssue d.deal == .buyerSelfAssessWithPermit)
def useApplicant (q : DirectUseRequest) : TraderRights.Applicant :=
  let a := q.applicant
  let registered := ((expectedPermitSites q).filterMap firstUseKey).all
    fun site => a.registeredFirstUseSites.contains site
  ⟨a.prescribedFormFiled && a.businessNamePaymentLocationsAndRequestedDetails &&
      signsUseApplication a,
   a.agreesToSelfAssessAndPay && (a.certifiedStatus || a.certifiedCost),
   certifiedPriorCost a,a.certifiedStatus && a.body == .cityOrCountyOrBoth,
   a.certifiedStatus && a.body == .redevelopmentAgency,registered⟩
def directUseEntitlement (newText : Bool) (q : DirectUseRequest) :=
  TraderRights.process newText (needsDigitalPermit q) (useApplicant q)
def directPermitRows (key : String) (newText : Bool) (q : DirectUseRequest) : Plan PaymentEffect :=
  let now := GoodsLaw.inEdition newText q.date
  let a := q.applicant
  let p := useApplicant q
  let c := q.evidence
  let permit := directUseEntitlement newText q
  let mandatory := now && permit.mandatoryRemote
  let seeking := now && (a.seeksPermit || a.prescribedFormFiled || mandatory)
  let holder := now && c.validHolderNow
  let issued := now && continuingUseCertificate c
  let relieved := now && retailerUseCertificateRelief c
  let localDuty := holder && issued && c.purchasesSubjectToUseTax
  let name := paymentRow now
    "A direct payment permit allows the taxpayer to self-assess and remit state and local use taxes under Parts 1, 1.5 and applicable 1.6 and 1.7."
  let form := paymentRow seeking
    "File the prescribed application with business name, payment locations and all other required information."
  let places := [clause seeking mandatory (PaymentEffect.instruction
    "May register California places of business expected to be places of first use.")]
  let signing := paymentRow seeking "Obtain the signature appropriate to the applicant's form of organization."
  let individual := paymentRow (seeking && a.entity == .individual) "Owner must sign."
  let partner := paymentRow (seeking && a.entity == .associationOrPartnership) "Member or partner must sign."
  let officer := paymentRow (seeking && a.entity == .corporation)
      "Executive officer or person specifically authorized by the corporation must sign."
  let ordinary := paymentRow (now && permit.ordinaryEntitlement) "Issue the ordinary use tax direct payment permit."
  let consent := paymentRow (seeking && a.agreesToSelfAssessAndPay) "Applicant agreed to self-assess and pay directly."
  let cost := decide (certifiedPriorCost a ≥ 50000000)
  let publicBody := p.cityCountyOrBoth || (!newText && p.redevelopmentAgency)
  let certify := paymentRow (seeking && (cost || publicBody)) "One statutory alternative certified."
  let costs := [clause (seeking && cost) False (PaymentEffect.cents (certifiedPriorCost a))]
  let civic := paymentRow (seeking && publicBody) "Applicant certified a qualifying public body."
  let pay := [clause localDuty False (PaymentEffect.instruction
      "Self-assess and remit all use tax due under the certificate and report local amounts by first-use jurisdiction on the §6452 return."),
    clause localDuty False (PaymentEffect.firstUsePlaces c.actualFirstUseSites)]
  let allow := paymentRow (holder && c.registeredRecipient) "Allow a direct payment certificate to the registered seller or retailer."
  let details := paymentRow (holder || (now && c.issuedAsValidPermitholder))
      "Use the prescribed form with the holder's signature, name, address and permit number."
  let continues := paymentRow issued
      "Certificate continues until revision, withdrawal or the retailer's actual notice of revocation."
  let burden := [clause relieved False (PaymentEffect.instruction "Seller relieved from collecting use tax."),
      clause (relieved && c.laterDeterminedSalesInstead) False (PaymentEffect.instruction
        "Purchaser alone owes sales tax and associated interest and penalties on the reclassified transaction.")]
  let penalties := paymentRow issued "The permit holder also incurs seller or retailer penalties."
  let purpose := paymentRow now (if newText then
      "Administer to give local use tax to the county, city, or city and county of first use."
      else "Administer to give local use tax to the locality or redevelopment agency of first use.")
  if newText then ⟨key,[name,form,places,
    [clause mandatory False (.instruction "Register California business locations of expected first use of digital purchases."),
     clause (mandatory && permit.registerAllFirstUseLocations) False
       (.firstUsePlaces ((expectedPermitSites q).filter (fun place => (firstUseKey place).isSome)))],
    signing,individual,partner,officer,ordinary,consent,certify,costs,civic,
    [clause mandatory False (.instruction "Issue a mandatory direct-payment permit for 12 months."),
     clause (now && q.digital.any (fun d => digitalParty d.salesTaxAtIssue d.deal == .requireReview))
       False (.review "Resolve the digital transaction before determining mandatory issuance.")],
    pay,paymentRow mandatory "Issue an exemption certificate to the retailer of electronic or remotely accessed digital products.",
    allow,details,continues,burden,penalties,purpose,paymentRow now "Operative January 1, 2027."]⟩
  else ⟨key,[name,form ++ places ++ signing ++ individual ++ partner ++ officer,
    ordinary,consent,certify,costs,civic,pay,allow,details,continues,burden,penalties,purpose]⟩

def directDigitalExample : DirectUseRequest :=
  ⟨⟨2027,1,1⟩,some ⟨true,digitalPairExample⟩,
    ⟨true,true,true,.corporation,.executiveOfficer,true,true,20000000,30000000,false,.other,[23]⟩,
    ⟨true,true,true,true,true,false,false,false,true,false,true,[.california 23]⟩⟩
def agencyDirectExample : DirectUseRequest :=
  {directDigitalExample with
    date := ⟨2026,12,31⟩
    digital := none
    applicant := ⟨true,true,true,.other,.specificallyAuthorized,true,false,0,0,true,.redevelopmentAgency,[]⟩}
theorem direct_permit_transition :
    (directUseEntitlement false agencyDirectExample).ordinaryEntitlement ∧
    ¬(directUseEntitlement true agencyDirectExample).ordinaryEntitlement ∧
    (directUseEntitlement true directDigitalExample).ordinaryEntitlement ∧
    (directUseEntitlement true directDigitalExample).mandatoryTermMonths = some 12 ∧
    ¬(directUseEntitlement true {directDigitalExample with applicant :=
      {directDigitalExample.applicant with priorCalendarLeasedCents := 29999999}}).ordinaryEntitlement :=
  by decide +kernel
theorem certificate_ends_on_notice (e : UsePaymentEvidence)
    (h : e.revocationActuallyNotifiedToRecipient) : retailerUseCertificateRelief e = false := by
  simp [retailerUseCertificateRelief,TraderRights.reassignment,useCertificate,h]
end TaxLaw.StateProcedureLaw
