import TaxLaw.SalesAmendments
namespace TaxLaw.SalesAct
open SourceReading Lean California

def specialPurpose := direct (fun p : Bool × Bool × Bool => p.1 && !p.2.1 && !p.2.2)
  (fun _ => "Mobile transportation lessor not exempt under §6352 and otherwise unable to issue. Limited to fair rental reporting under §§6094(d) and 6244(d). Includes pending merger/acquisition matters.")

def leaseSale : Article "CA:6092.1" := ⟨specialPurpose⟩
def leaseUse : Article "CA:6243.1" := ⟨specialPurpose⟩

structure Auction where
  auctionOrLicensedDismantler : Bool
  coveredMobileCoachVehicleTrailerOrSalvage : Bool
  certifiesAuthorizedDealerDismantlerRepairerOrProcessor : Bool
  timelyPrescribedForm : Bool
  licenseInformationWhereRequired : Bool
  permitOrSufficientNoSalesExplanation : Bool
  alternativeRebuttalUnderBoardRules : Bool

def accepts (p : Auction) :=
  p.certifiesAuthorizedDealerDismantlerRepairerOrProcessor && p.timelyPrescribedForm &&
    p.licenseInformationWhereRequired && p.permitOrSufficientNoSalesExplanation

def licensed : Article "CA:6092.5" := ⟨direct
    (fun p => p.auctionOrLicensedDismantler && p.coveredMobileCoachVehicleTrailerOrSalvage)
    (fun p => (accepts p, !accepts p && !p.alternativeRebuttalUnderBoardRules))⟩

inductive Use where
  | holdsForSaleRetentionDisplayOnly
  | deliveryOrRepairAccommodation (rentalPerLoan : List Nat)
  | frequentDemoMixed (otherUseRent : Nat)
  | onlyMTELease (timelyProperElection : Bool) (rentNetOfReimbursedTax : Nat)
      (agencyNominalRentReplacement : Option Nat)
  | other

def measure (price : Nat) : Use → Nat × Bool
  | .holdsForSaleRetentionDisplayOnly => (0,false)
  | .deliveryOrRepairAccommodation loans => (loans.sum,false)
  | .frequentDemoMixed other => (other,false)
  | .onlyMTELease true net alternate => (alternate.getD net,true)
  | _ => (price,false)

structure UseCase where
  certificate : Bool
  boughtForResale : Bool
  storageOnly : Bool
  use : Use
  price : Nat
  firstUseOrStorage : Date

def taken (storage : Bool) := direct
   (fun p : UseCase => if storage then p.certificate || p.boughtForResale
                         else p.certificate && !p.storageOnly)
   (fun p => (p.firstUseOrStorage,measure p.price p.use,
      "MTE election by first lease return due date binds this equipment each period even outside CA."))
def taxableUse : Article "CA:6094" := ⟨taken false⟩
def taxableStorage : Article "CA:6244" := ⟨taken true⟩

structure FalseResale where
  exception6012_8or9 : Bool
  knowinglyGaveCertificateForNonResale : Bool
  personalGain : Bool
  evadeTax : Bool
  ordinaryTaxCents : Nat

def misuse (p : FalseResale) :=
  let fine := if p.personalGain || p.evadeTax then max 50000 ((p.ordinaryTaxCents+5)/10) else 0
  (p.ordinaryTaxCents,fine,p.evadeTax)

def wrongful : Article "CA:6094.5" := ⟨direct
  (fun p => p.knowinglyGaveCertificateForNonResale && !p.exception6012_8or9) misuse⟩

theorem distinguish_intent (p : FalseResale) (gain : p.personalGain = true)
    (noCrime : p.evadeTax = false) : 50000 ≤ (misuse p).2.1 ∧ (misuse p).2.2 = false := by
  simp [misuse,gain,noCrime]; omega

-- Process movements in chronological order. For consumption
-- the non-resale layer is exhausted first, for sales vice versa.
structure Inventory where
  resale : Nat
  other : Nat
  deriving DecidableEq

def draw (q : Inventory) (sale : Bool) (n : Nat) : Inventory :=
  if sale then ⟨min n q.resale,n-q.resale⟩ else ⟨n-q.other,min n q.other⟩
def step (q : Inventory) (sale : Bool) (n : Nat) : Option (Inventory × Inventory) :=
  if n > q.resale+q.other then none else
  let d := draw q sale n
  some (d,⟨q.resale-d.resale,q.other-d.other⟩)

theorem drawing (q : Inventory) (direction : Bool) (n : Nat) (bound : n ≤ q.resale+q.other) :
    let d := draw q direction n
    d.resale+d.other = n ∧ d.resale ≤ q.resale ∧ d.other ≤ q.other := by
  cases direction <;> simp [draw] <;> omega

def commingled := direct (fun p : Bool × Inventory × Bool × Nat => p.1)
  (fun p => step p.2.1 p.2.2.1 p.2.2.2)
def fungibleSale : Article "CA:6095" := ⟨commingled⟩
def fungibleUse : Article "CA:6245" := ⟨commingled⟩

structure Excise where
  permit : Bool
  similarBusiness : Bool
  wasEligible : Nat
  priorPurchases : Nat
  expectedEligible : Nat
  expectedPurchases : Nat
  gaveCertificate : Bool
  usedNotEligible : Bool
  affectedExcise : Nat

def fuelPermit (p : Excise) :=
  p.permit && p.similarBusiness && 2*p.wasEligible > p.priorPurchases &&
    2*p.expectedEligible > p.expectedPurchases
def fuelCertificate : Article "CA:6245.5" := ⟨direct (fun _ => true) (fun p =>
  (fuelPermit p, if p.gaveCertificate && p.usedNotEligible then p.affectedExcise else 0,
   "Use tax on unrefundable federal §4081/4091 amount with period of use."))⟩

end TaxLaw.SalesAct
