import TaxLaw.CarrierScope
namespace TaxLaw.Insurers
open Lean SourceReading

inductive PensionSection where
  | other | s401a | s403b | s404 | s408b | s501a
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PremiumClass where
  | reinsuranceReceived | oceanMarine | ordinary | pension | homeProtectionFee | funding130d
  deriving Repr, DecidableEq, ToJson, FromJson

def classify (assumedReinsurance marine home qualifiedAnnuity qualifiedPensionOrSharing : Bool)
    (code : PensionSection) : PremiumClass :=
  if marine then .oceanMarine else if assumedReinsurance then .reinsuranceReceived
  else if home then .homeProtectionFee
  else if qualifiedAnnuity then .funding130d
  else if qualifiedPensionOrSharing && code != .other then .pension else .ordinary

-- Current rates. None means the receipts are outside the base; some 0 means in it at 0%.
def premiumBP : PremiumClass → Option Nat
  | .oceanMarine | .reinsuranceReceived => none
  | .ordinary | .homeProtectionFee => some 235
  | .pension => some 50
  | .funding130d => some 0

structure Collect where
  isCaliforniaBusiness : Bool
  reinsuranceAssumed : Bool
  policy : Option Voyage
  homeContract : Bool
  qualifiedFundingAssetAnnuity130d : Bool
  pensionOrSharingPlanQualified : Bool
  qualifiedUnder : PensionSection
  received : Nat
  returnedToInsured : Nat
  deriving Repr, ToJson, FromJson

def premiumKind (r : Collect) := classify r.reinsuranceAssumed (r.policy.any ocean)
  r.homeContract r.qualifiedFundingAssetAnnuity130d r.pensionOrSharingPlanQualified r.qualifiedUnder

def assigned (r : Collect) := if r.isCaliforniaBusiness then premiumBP (premiumKind r) else none
def receivedNet (r : Collect) : Int := (r.received:Int)-r.returnedToInsured
def receipts (r : List Collect) (bp : Option Nat) :=
  ((r.filter (fun x => assigned x == bp)).map receivedNet).sum

def basis2025 : Article "CA:12221" := ⟨direct (fun _ => true)
  (fun r : Collect => (assigned r, receivedNet r))⟩
def normalRate : Article "CA:12202" := ⟨direct (fun _ => true) assigned⟩
def transitional : Article "CA:12202.1" :=
  ⟨direct (fun date : Nat => 19881108 ≤ date && date < 19910101)
    (fun _ => "January board adjustment to compensate for revenue change")⟩

inductive TitleKind where
  | interestDividend | realtyRent | investmentSale | otherInvestment
  | investmentFromSettledClaim | recordsOrPlant | trustDepartmentOtherwiseTaxed
  | ordinary
  deriving Repr, DecidableEq, ToJson, FromJson

def titleIncluded (k : TitleKind) := k == .recordsOrPlant || k == .ordinary
structure TitleReceipt where
  isCaliforniaBusiness : Bool
  kind : TitleKind
  amount : Nat
  deriving Repr, ToJson, FromJson
def titleTaxable (x : TitleReceipt) := if x.isCaliforniaBusiness && titleIncluded x.kind then x.amount else 0
def titleBasis : Article "CA:12231" := ⟨direct (fun _ => true) titleTaxable⟩
def plantRecordIncome : Article "CA:12232" := ⟨direct (fun _ => true) titleIncluded⟩

structure Deposit where
  taxedOnReceiptElection : Bool
  requestingChange : Bool
  commissionerConsented : Bool
  newMoney : Nat
  previouslyTaxedAppliedThisYear : Nat
  untaxedPrincipalAppliedThisYear : Nat
  interestThereonAppliedThisYear : Nat
  eligiblePreviouslyTaxedWithdrawnBeforePurchase : Nat
  deriving Repr, ToJson, FromJson

def effective (x : Deposit) :=
  if x.requestingChange && x.commissionerConsented then !x.taxedOnReceiptElection
  else x.taxedOnReceiptElection
-- Untaxed applied and previously taxed applied are mutually exclusive lots.
def accrued (x : Deposit) :=
  (if effective x then x.newMoney else 0) +
  x.untaxedPrincipalAppliedThisYear + x.interestThereonAppliedThisYear

def creditedDeposit (x : Deposit) := (effective x, accrued x, x.eligiblePreviouslyTaxedWithdrawnBeforePurchase)
def purchaseElection : Article "CA:12222" := ⟨direct (fun _ => true) creditedDeposit⟩

def centTax (dollars bp : Nat) := (dollars*bp + 50)/100
def generalCents (ordinary plan : Nat) := centTax ordinary 235 + centTax plan 50
def fundEqualRates : Article "CA:12203" :=
  ⟨direct (fun p : Carrier × Nat × Nat => p.1 == .compensationFund)
    (fun p => generalCents p.2.1 p.2.2)⟩

theorem distinct_bases (x : Collect) (r : List Collect) (h : x.policy.any ocean) (bp : Nat) :
    receipts (x::r) (some bp) = receipts r (some bp) := by
  simp [receipts,assigned,premiumKind,classify,h,premiumBP]

theorem annuity_once (x : Deposit) (n : Nat) :
    accrued {x with previouslyTaxedAppliedThisYear := n} = accrued x ∧
    effective {x with commissionerConsented := false} = x.taxedOnReceiptElection := by
  simp [accrued,effective]

theorem plant_exclusion_boundary (m : Nat) :
    titleTaxable ⟨true,.recordsOrPlant,m⟩ = m ∧
    titleTaxable ⟨true,.investmentFromSettledClaim,m⟩ = 0 ∧
    titleTaxable ⟨false,.recordsOrPlant,m⟩ = 0 := by simp [titleTaxable,titleIncluded]

end TaxLaw.Insurers
