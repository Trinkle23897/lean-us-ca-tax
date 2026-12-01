import TaxLaw.ReviewFederalBasics
import TaxLaw.VesselCapitalFunds
import TaxLaw.TaxYearDeposits
import TaxLaw.AccuracyBasis
import TaxLaw.TaxServicePrograms

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (ConstructionFund settleFleet principalFleet AnnualEntity entityDeposit8752
  payAfterElection GrantRequest freeAgency grantCeiling)

/-- Both pre-exclusion income bases include actual and deemed withdrawals. -/
structure CarryAtWithdrawal where
  fleet : ConstructionFund
  lossCarriedTo2025Cents : Nat
  modified172b2aIncomeIncludingDrawCents : Int
  incomeBefore172199a250IncludingDrawCents : Int
  olderLosses172a2aCents : Nat
  deriving Repr, ToJson, FromJson

def exclusion7518 (x : ConstructionFund) := do
  let f ← settleFleet x
  return f.taxableDebit.gain + f.taxableDebit.ordinary + x.taxableCapital + f.recapture - f.deduction172

/-- Exact fifths of one cent after the §172(b)(2)(C) adjustment. -/
def carryFifths (x : CarryAtWithdrawal) (excluded : Nat) :=
  let pre := (x.modified172b2aIncomeIncludingDrawCents - excluded).toNat
  let excess := (x.incomeBefore172199a250IncludingDrawCents - excluded - x.olderLosses172a2aCents).toNat
  5*x.lossCarriedTo2025Cents - (5*pre - excess)

def carryExample : CarryAtWithdrawal := ⟨principalFleet,1000000,600000,600000,0⟩

def carryFleet : Rule := follow "2025 nonqualified draw and §172(b)(2) income before excluding the draw"
  (fun x => withFact "Fund accounts, withdrawal, no-benefit deposits and capital treatment"
    (exclusion7518 x.fleet) fun excluded =>
    [give (.units "Withdrawal excluded from §172 absorption, cents" excluded),
     give (.units "Loss remaining after 2025 absorption, fifths of a cent" (carryFifths x excluded))])
  carryExample

theorem fleet_exclusion_preserves_carry :
    exclusion7518 principalFleet = some 200000 ∧
    carryFifths carryExample 200000 = 3400000 ∧ carryFifths carryExample 0 = 2600000 :=
  by decide +kernel

theorem unrestored_disposition_preserves_carry :
    let q := {principalFleet with historicalBasisReductions := 50000, gainOnDisposition := 70000}
    exclusion7518 q = some 250000 ∧
    exclusion7518 {q with properRestoration := true} = some 200000 ∧
    carryFifths carryExample 250000 = 3600000 :=
  by decide +kernel

inductive Navigation where
  | foreignUS | greatLakes | noncontiguousUS | otherDomesticUS | usFisheries | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure ShipAgreement where
  builtInUS : Bool
  rebuiltAbroad : Bool
  documentedUS : Bool
  documentedApril15_1970 : Bool
  builtForUSForeignTradeUnderEarlierContract : Bool
  operation : Navigation
  agreedOperation : Option Navigation
  commercialFishingVessel : Bool
  ownedByCitizen : Bool
  homePortInUS : Bool
  netTonsThousandths : Nat
  fundAgreementCoversVessel : Bool
  deriving Repr, ToJson, FromJson

def usConstruction (x : ShipAgreement) := x.builtInUS && !x.rebuiltAbroad
def documentedVessel (x : ShipAgreement) := x.documentedUS && (usConstruction x ||
  (!x.builtInUS && (x.documentedApril15_1970 || x.builtForUSForeignTradeUnderEarlierContract)))

def smallFishingVessel (x : ShipAgreement) :=
  x.commercialFishingVessel && usConstruction x && x.ownedByCitizen && x.homePortInUS &&
  x.netTonsThousandths ≥ 2000 && x.netTonsThousandths < 5000 && x.operation == .usFisheries

def eligibleVessel (x : ShipAgreement) :=
  smallFishingVessel x || (documentedVessel x && x.operation != .other)

def qualifiedVessel (frozen : Bool) (x : ShipAgreement) :=
  smallFishingVessel x || (documentedVessel x && x.agreedOperation.any (fun op =>
    op != .other && !(frozen && op == .otherDomesticUS)))

def vesselDefinitions (x : ShipAgreement) : Findings :=
  let qualified := qualifiedVessel true x
  let eligible := eligibleVessel x
  let fish := (eligible || qualified) && (x.operation == .usFisheries || x.agreedOperation == some .usFisheries)
  [give (.date ⟨1986,10,22⟩),
   test "Eligible vessel" eligible,
   test "Qualified under §7518(i) enactment-date definition" qualified,
   test "Qualified under 46 USC §53501 after the 2022 amendment" (qualifiedVessel false x),
   test "Agreement vessel under the frozen definition" (x.fundAgreementCoversVessel && (eligible || qualified)),
   give (.finding "Commerce administers a fisheries vessel" fish),
   give (.finding "Transportation administers other vessels" (!fish)),
   give (.reference "US:7518/a/3")]

def domesticVessel : ShipAgreement :=
  ⟨true,false,true,false,false,.otherDomesticUS,some .otherDomesticUS,false,true,true,900000,true⟩

def shipTerms : Rule := follow "Construction, documentation, operation and vessel agreement"
  vesselDefinitions domesticVessel

theorem later_expansion_of_qualified_domestic_trade :
    eligibleVessel domesticVessel ∧ qualifiedVessel false domesticVessel ∧
    qualifiedVessel true domesticVessel = false ∧
    qualifiedVessel true {domesticVessel with agreedOperation := some .greatLakes} := by decide +kernel

structure RequiredPayment where
  entity : AnnualEntity
  shownOnReturnCents : Nat
  priorAdditionalAssessmentOrCollectionCents : Nat
  rebatesCents : Nat
  deriving Repr, ToJson, FromJson

def paymentUnderstatement (x : RequiredPayment) := do
  let e ← entityDeposit8752 x.entity
  let due := e.account.extraCents
  let t : Sanctions.TaxFigures :=
    ⟨due,x.shownOnReturnCents,x.priorAdditionalAssessmentOrCollectionCents,x.rebatesCents⟩
  return (due,Sanctions.underpaid t,e.underpaid)

def paymentExample : RequiredPayment := ⟨payAfterElection,83600,0,0⟩

def paymentAsTax : Rule :=
  follow "§444 election, required payment, return amount, additional assessments and rebates"
    (fun x => withFact "2025 required payment under §7519" (paymentUnderstatement x)
      fun (due,underpaid,late) =>
      [whenTrue (due > 0) (.duty "Treat §7519 payment as a tax under chapter 68, subchapter A, part II"),
       give (.units "Tax required in cents" due),
       give (.units "§6664(a) underpayment before accuracy or fraud findings, cents" underpaid),
       give (.units "Separate §7519(f)(4)(A) late amount in cents" late),
       give (.reference "US:6662"),give (.reference "US:6663")])
    paymentExample

theorem late_and_understated_are_distinct :
    paymentUnderstatement paymentExample = some (83600,0,10000) ∧
    paymentUnderstatement {paymentExample with shownOnReturnCents := 53600} = some (83600,30000,10000) :=
  by decide +kernel

structure ClinicFactors where
  request : GrantRequest
  expectedClients : Nat
  localTaxpayersEnglishSecondLanguage : Nat
  otherClinicsServingSamePopulation : Nat
  administratorCredentials : List String
  representativeCredentials : List String
  pastClientsServed : Option Nat
  otherGrantsDollars : Nat
  contributionsDollars : Nat
  sponsorEndowmentDollars : Nat
  sponsorOtherResourcesDollars : Nat
  deriving Repr, ToJson, FromJson

def clinicTerms (x : ClinicFactors) : Findings :=
  [give (.duty "Secretary must consider local need, overlapping coverage, quality and alternative resources"),
   give (.units "Projected taxpayers served" x.expectedClients),
   give (.units "Taxpayers using English as a second language in service area" x.localTaxpayersEnglishSecondLanguage),
   give (.units "Other clinics serving same population" x.otherClinicsServingSamePopulation),
   give (.duty ("Assess administrators' qualifications " ++ String.intercalate ", " x.administratorCredentials)),
   give (.duty ("Assess representatives' qualifications " ++ String.intercalate ", " x.representativeCredentials)),
   whenTrue x.pastClientsServed.isSome (.duty "Review prior service record"),
   whenTrue x.pastClientsServed.isSome (.units "Prior clients served" (x.pastClientsServed.getD 0)),
   give (.units "Other grants and contributions, dollars" (x.otherGrantsDollars + x.contributionsDollars)),
   give (.units "Sponsor endowment and other resources, dollars" (x.sponsorEndowmentDollars + x.sponsorOtherResourcesDollars)),
   give (.units "Annual statutory grant ceiling in dollars" (grantCeiling false x.request).annualAwardLimit)]

def clinicRecord : ClinicFactors :=
  ⟨freeAgency,600,4800,1,["Director"],["Attorney","Enrolled agent"],none,10000,5000,100000,20000⟩

def clinicConsiderations : Rule := follow "Clinic, beneficiaries, qualifications, record and other funding"
  clinicTerms clinicRecord

theorem new_clinic_remains_eligible :
    ((clinicTerms clinicRecord).map judge)[6]? = some .unmet ∧
    ((clinicTerms clinicRecord).map judge)[10]? =
      some (.enacted (.units "Annual statutory grant ceiling in dollars" 139000)) :=
  by decide +kernel

end TaxLaw.ReviewFederal
