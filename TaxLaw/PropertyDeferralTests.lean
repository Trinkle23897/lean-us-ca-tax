import TaxLaw.HomeAssistanceFacts

namespace TaxLaw.Postponement
open Lean
deriving instance Repr, ToJson, FromJson for Escrow, Pledge, Proof
end TaxLaw.Postponement

namespace TaxLaw.IncomeDeductionsLaw
open Lean Postponement CodeConstructionLaw
open California (Date)

def titleExclusions (x : Application) : List EstimateLine :=
  let q := x.security
  let ordinary := track x.home == .ordinary
  let r := match x.home with
    | .realty r => r
    | _ => Realty.mk .none false false false false []
  let eligible := eligibleRealty x.qualifiedCaliforniaMainHomeAtRequiredDates r q
  let needsConsent := r.ownership == .buyerInPossession || r.ownership == .lifeEstate
  [taxLine (ordinary && eligible) "Qualifying residential dwelling.",
   taxLine (ordinary && recordTitle r) "Ownership recognized.",
   taxLine (ordinary && r.ownership == .registeredManufactured) "Deem registered owner the owner.",
   taxUnless (ordinary && !r.recordedLocallyByTestDate) (r.ownership == .registeredManufactured)
     "Record title where the dwelling is located.",
   taxLine (ordinary && !eligible) "Outside the §20583 dwelling test.",
   taxLine (ordinary && !sufficient q) "Retest equity of at least 40% each filing.",
   taxUnless (ordinary && needsConsent) r.vendorOrReversionWrittenConsentToLienAndDelay
     "Written consent required to postponement and lien.",
   taxLine (ordinary && !r.securedBill) "Exclude unsecured tax bill.",
   taxLine (ordinary && r.ownership == .possessory) "Use Chapter 3.5."]

def attributableRows (b : Bill) : List EstimateLine :=
  let ok := 0 < b.unitValue && b.unitValue ≤ b.combinedValue
  [installmentLine ok (b.countyCurrentIncludingAssessmentsUsers+b.ownCharteredCityCurrent),
   installmentLine ok (attributable b),installmentLine ok b.pastDelinquency ++
    taxLine (b.pastDelinquency > 0) "Exclude the prior years' delinquency."]

structure PostponementCeiling where
  start : Nat
  aggregateCents : Int
  certifiedDollars : Option Nat
  decemberChangeUrbanAndWageBps : Option (Int × Int)
  deriving Repr, ToJson, FromJson
def ptpCeilingRows (x : PostponementCeiling) : List EstimateLine :=
  let y := x.start
  let cap := ceilingDollars y x.certifiedDollars
  let disposition := limitTest y x.certifiedDollars x.aggregateCents
  let factor := x.decemberChangeUrbanAndWageBps.map (fun q => latestFactor q.1 q.2)
  [taxLine (disposition == some false) "Excess household income bars postponement." ++
     taxLine (disposition == some true) "Within income limit." ++
     missingEstimate cap.isNone "Confirm this year's Controller limit.",
   baseLine (2016 ≤ y && y ≤ 2019) 35500, baseLine (2020 ≤ y) 45000,
   baseLine (y ≥ 2021 && cap.isSome) (cap.getD 0),
   numbers (y ≥ 2021 && (factor.getD 0) > 0) (factor.getD 0).toNat]

structure DesignateHome where
  eligible : List Nat
  selectedPreviously : Option Nat
  byAgreement : Option Nat
  byController : Option Nat
  deriving Repr, ToJson, FromJson
def householdPickRows (x : DesignateHome) : List EstimateLine :=
  let winner := choose x.eligible x.selectedPreviously x.byAgreement x.byController
  [numbers winner.isSome (winner.getD 0) ++
    missingEstimate winner.isNone "Verify prior selection, agreement or Controller determination."]

def statusText : Postponement.Status → String
  | .authorized => "Payment authorized."
  | .ineligible => "Ineligible."
  | .missingEvidence => "Evidence incomplete."
  | .awaitingNoticeOrSecurity => "Complete election or security."
  | .awaitingApproval => "Application pending."
  | .fundingUnconfirmed => "Confirm appropriation."
  | .needsReview => "Review the facts and governing law."

def postRequest (p : Program) (x : Application) : EstimateLine :=
  let correct := track x.home == p
  installmentLine (correct && (barriers x).isEmpty) (amount x) ++
    taxLine correct (statusText (stage x))
def postPayment (p : Program) (x : Application) : EstimateLine :=
  let r := evaluate x
  installmentLine (p == r.program) r.authorizedCents ++
    taxLine (p == r.program && r.authorizedCents > 0) (match r.payee with
      | .county => "Pay county tax collector."
      | .countyOrAppropriatePayee => "Pay county or other appropriate payee."
      | .countyOrCollectingCharterCity => "Pay county or charter city collecting its own taxes.")
def appointmentRows (eligibleIncapacitated : Bool × Bool) : List EstimateLine :=
  [taxLine (eligibleIncapacitated.1 && eligibleIncapacitated.2)
    "May appoint spouse or authorized agent in the manner the Controller prescribes."]
def escrowRows (e : Escrow) : List EstimateLine :=
  let free := e.evidenceSubmittedAndElection && !escrowContinues e
  [taxLine e.debtToMaintainExistingAccount "Existing account obligations continue.",
   taxUnless e.evidenceSubmittedAndElection (escrowContinues e)
     "Lender cannot require tax impounds on these terms. Refund unused applicable payments within 30 days." ++
     installmentLine free e.unusedApplicablePayments]

def postTiming (x : Postmark) : EstimateLine :=
  let status := Postponement.file x
  taxLine (status == .onTime) "Filed in time." ++
    taxLine (status == .controllerExtension) "Controller's extension applies." ++
    taxLine (status == .outside) "Filed outside the period." ++
    missingEstimate (status == .review) "Review filing calendar." ++
    missingEstimate (status == .instructionsDiffer) "SCO opens October 1. RTC specifies after October 1."

def homeDocument : Document → String
  | .suppliedControllerForm => "Controller's form"
  | .penaltyOfPerjury => "declaration"
  | .status => "status evidence"
  | .household => "income statement"
  | .dwelling => "dwelling description"
  | .allAdditional => "additional required information"
  | .countyAddressParcel => "county, address and parcel"
  | .liensJudgmentsMortgages => "encumbrance evidence"
  | .certificateTitleHCD => "certificate of title"
  | .registrationHCD => "registration card"
  | .signedOfficerTaxAndMethod => "officer's signed tax and allocation statement"
  | .recognitionExecutedLeaseStock => "executed recognition and assignment of lease and stock"
  | .mailElection => "election notice"
  | .additionalSecurityIfRequired => "additional security if required"
  | .dulyExecutedIfRequested => "executed instruments if required"
  | .writtenConsentDefaults => "default notice consents"
  | .coOwnersConsent => "all co-owners' consents"
  | .certifiedInterestOrCopyWithCertifiedRecordedMemo => "instrument with required county certification"
  | .allHoldersAndGrantorsConsentNotice => "holders' and grantors' consents"
def needHomeDoc (p : Program) (x : Application) (items : List Document) : EstimateLine :=
  let same := track x.home == p
  let undone := missing items x.docs
  taxLine (same && undone.isEmpty) ("Provided " ++ String.intercalate ", " (items.map homeDocument)) ++
    missingEstimate (same && !undone.isEmpty) (String.intercalate ", " (undone.map homeDocument))

def ordinaryPapers (x : Application) : List EstimateLine :=
  let docs := needHomeDoc .ordinary x
  let r := evaluate x
  [docs [.suppliedControllerForm,.penaltyOfPerjury],docs [.status],docs [.household],docs [.dwelling],
   docs [.countyAddressParcel],docs [.countyAddressParcel],docs [.liensJudgmentsMortgages],
   installmentLine (r.program == .ordinary) r.principalSecuredCents,docs [.allAdditional]]

def proofNotice (p : Program) (a : Application) : EstimateLine :=
  taxLine (track a.home == p && a.recordedEligibilityAndMethodVerified == some true)
    "Controller must mail election or security instruments for execution."
def priorDefault (p : Program) (a : Application) : EstimateLine :=
  taxLine (track a.home == p && priorExcludes p a.delinquentAtApplicationIncludingDistrict)
    "Delinquency at application bars postponement."
def sharedApartment (a : Application) : Option Shares :=
  match a.home with | .shares s => some s | _ => none
def eligibleShares (a : Application) :=
  owner .cooperative a.applicant && a.qualifiedCaliforniaMainHomeAtRequiredDates &&
    (sharedApartment a).any (fun s => entitled s && apartment s)
def memberClaimRows (a : Application) : List EstimateLine :=
  [taxLine (eligibleShares a) "Qualifying tenant-stockholder at the year-end test."]
def coopDwellingRows (a : Application) : List EstimateLine :=
  [taxLine ((sharedApartment a).any apartment) "Residential unit in a California cooperative."]
def coopTaxRows (a : Application) : List EstimateLine :=
  [installmentLine (eligibleShares a) (ceiling a.bill a.home)]
def stockElectionRows (a : Application) : List EstimateLine :=
  let d := needHomeDoc .cooperative a
  [postRequest .cooperative a,proofNotice .cooperative a ++ d [.mailElection],
   d [.signedOfficerTaxAndMethod],d [.recognitionExecutedLeaseStock],
   d [.additionalSecurityIfRequired],postPayment .cooperative a]
def stockPapers (a : Application) : List EstimateLine :=
  let d := needHomeDoc .cooperative a
  [postTiming a.calendar ++ d [.suppliedControllerForm,.penaltyOfPerjury],
   d [.status],d [.household],d [.dwelling],d [.allAdditional]]

def ceilingCase (year : Nat) (extra : Nat) : Application :=
  let charge := (ceilingDollars year none).getD 0 * 100 + extra
  let bill := {home.bill with pastDelinquency := 5500}
  { home with
    calendar := ⟨year,⟨year,10,2⟩,[],none⟩
    household := ⟨{adjusted17072 := charge},none,[]⟩
    bill := bill,certifiedCosts20621 := 5100 }
def firstOctoberCase := {ceilingCase 2026 0 with calendar := ⟨2026,october 2026,[],none⟩}

theorem ceiling_2026 (cents : Int) (overrideAmount : Option Nat) :
    limitTest 2026 overrideAmount cents = some true ↔ cents ≤ 5700200 := by
  simp [limitTest,ceilingDollars]

theorem household_years_and_opening :
    let n := evaluate (ceilingCase 2026 0)
    n.householdIncomeYear = 2025 ∧ n.incomeCents = 5700200 ∧
    n.authorizedCents = 400000 ∧ n.principalSecuredCents = 395000 ∧
    (evaluate (ceilingCase 2026 1)).authorizedCents = 0 ∧
    (evaluate (ceilingCase 2025 1)).authorizedCents = 0 ∧
    (evaluate firstOctoberCase).filed = .instructionsDiffer ∧
    (evaluate firstOctoberCase).authorizedCents = 0 := by decide +kernel
end TaxLaw.IncomeDeductionsLaw
