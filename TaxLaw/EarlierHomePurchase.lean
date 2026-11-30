import TaxLaw.ProjectCreditTerms
import TaxLaw.PaymentsLedger

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)

inductive OwnerDuty where
  | uniformed | foreignService | intelligence | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive BuyerFiling where
  | joint | separate | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure HouseAcquisition where
  purchaseOrInitialOccupancy : Date
  builtByBuyer : Bool
  officialDuty121OfEitherSpouse : OwnerDuty
  qualifyingOverseasDaysInWindow : Nat
  bindingContractAndScheduledClose : Option (Date × Date)
  noPrincipalInterestInThreeYearsEitherSpouse : Bool
  bothFiveConsecutiveOfEightYears : Bool
  filing : BuyerFiling
  principalInUnitedStates : Bool
  priceBasis : Nat
  allocatedCeilingForUnmarriedCoOwners : Option Nat
  priorYearElection : Bool
  agiForElectedYear : Int
  exclusions911or931or933 : Nat
  olderSpouseOrSingleAge : Nat
  relatedBuyer : Bool
  relatedSpouse : Bool
  carryoverBasis : Bool
  inheritedBasis : Bool
  nonresidentAlien : Bool
  dependentExemptionAllowable : Bool
  ceasedByClaimYearWithoutDutyException : Bool
  requiredClosingEvidenceProvided : Bool
  noOtherHistoricalBarsAndDocumentsChecked : Bool
  deriving Repr, ToJson, FromJson

def extendedPurchase (x : HouseAcquisition) :=
  x.officialDuty121OfEitherSpouse != .other && x.qualifyingOverseasDaysInWindow ≥ 90
def meetsContract (x : HouseAcquisition) :=
  let year := if extendedPurchase x then 2011 else 2010
  x.bindingContractAndScheduledClose.any fun (signed,scheduled) =>
    signed.valid && scheduled.valid && signed.stamp ≤ scheduled.stamp &&
      signed.stamp ≤ x.purchaseOrInitialOccupancy.stamp &&
      signed.stamp < 10000*year+501 && scheduled.stamp < 10000*year+701
def laterPurchase (x : HouseAcquisition) := decide (x.purchaseOrInitialOccupancy.stamp > 20091106)
def longResident (x : HouseAcquisition) :=
  !x.noPrincipalInterestInThreeYearsEitherSpouse && laterPurchase x && x.bothFiveConsecutiveOfEightYears
def houseLimit (x : HouseAcquisition) :=
  let cap := if longResident x then 6500 else if x.purchaseOrInitialOccupancy.year == 2008 then 7500 else 8000
  if x.filing == .separate then cap / 2 else cap
def phaseBegins (x : HouseAcquisition) :=
  if laterPurchase x then (if x.filing == .joint then 225000 else 125000)
  else if x.filing == .joint then 150000 else 75000
def buyerMagi (x : HouseAcquisition) := (x.agiForElectedYear + x.exclusions911or931or933).toNat
def basePurchaseGrant (x : HouseAcquisition) :=
  let maximum := min (houseLimit x) (DRD.ratio 1 10 x.priceBasis)
  min maximum (x.allocatedCeilingForUnmarriedCoOwners.getD maximum)
def housePurchaseKnown (x : HouseAcquisition) :=
  x.noOtherHistoricalBarsAndDocumentsChecked && x.purchaseOrInitialOccupancy.valid &&
    (!x.priorYearElection || x.purchaseOrInitialOccupancy.year ≥ 2009) &&
    (x.allocatedCeilingForUnmarriedCoOwners.isNone || x.filing == .other)
def housePurchased (x : HouseAcquisition) :=
  Marketplace.purchased x.purchaseOrInitialOccupancy.stamp (extendedPurchase x) (meetsContract x)
def newPurchaseGrant (x : HouseAcquisition) :=
  let after := laterPurchase x
  let live := housePurchaseKnown x && housePurchased x && x.principalInUnitedStates &&
    (x.noPrincipalInterestInThreeYearsEitherSpouse || longResident x) &&
    !x.relatedBuyer && !x.carryoverBasis && !x.inheritedBasis && !x.nonresidentAlien &&
    x.requiredClosingEvidenceProvided && !x.ceasedByClaimYearWithoutDutyException &&
    (!after || (x.olderSpouseOrSingleAge ≥ 18 && x.priceBasis ≤ 800000 &&
      !x.dependentExemptionAllowable && !x.relatedSpouse))
  if live then DRD.ratio (20000 - (buyerMagi x - phaseBegins x)) 20000 (basePurchaseGrant x) else 0

inductive HomeChange where
  | death
  | transfer1041 (heldByNewSpouse : Bool)
  | orders (duty : OwnerDuty)
  | conversion1033 (replacement : Option Date)
  | unrelatedSale (amountRealized adjustedBasisBeforeReduction : Nat)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure BuyerReview where
  buyer : HouseAcquisition
  assessedYear : Nat
  /-- Each separate owner after a joint return accounts for one half.
      Full is also used if both owners have the same outcome. -/
  oneJointShare : Bool
  earlierInstallmentsAssessed : Nat
  event : Option (Date × HomeChange)
  originalCreditAndSingleEventConfirmed : Bool
  deriving Repr, ToJson, FromJson

def assignedHome (x : BuyerReview) :=
  let amount := newPurchaseGrant x.buyer
  if x.oneJointShare then DRD.ratio 1 2 amount else amount
def transferException : Date → HomeChange → Bool
  | _, .transfer1041 _ => true
  | d, .conversion1033 next => next.any (creditPeriodContains d 2)
  | _, _ => false
def terminatedBy : Date → HomeChange → Bool
  | _, .death | _, .transfer1041 false => true
  | d, .orders duty => duty != .other && d.year > 2008
  | _, _ => false
def dispositionWindow (purchase eventDate : Date) :=
  if purchase.year == 2008 then decide (eventDate.year ≤ 2024)
  else creditPeriodContains purchase 3 eventDate
def claimEvent (x : BuyerReview) := x.event.filter fun (d,_) =>
  d.year ≤ x.assessedYear && dispositionWindow x.buyer.purchaseOrInitialOccupancy d
def stoppedHome (x : BuyerReview) := (claimEvent x).any fun (d,k) => terminatedBy d k
def acceleratedHome (x : BuyerReview) :=
  (claimEvent x).any fun (d,k) => !terminatedBy d k && !transferException d k
def outstandingGrant (x : BuyerReview) := assignedHome x - x.earlierInstallmentsAssessed

def acceleratedAmount (x : BuyerReview) :=
  let left := outstandingGrant x
  match claimEvent x with
  | none => 0
  | some (d,e) => if x.assessedYear != d.year then 0 else
      match e with
      | .unrelatedSale proceeds basis => min left (proceeds+left-basis)
      | _ => left

def buyerKnown (x : BuyerReview) :=
  let date := x.buyer.purchaseOrInitialOccupancy
  housePurchaseKnown x.buyer && x.originalCreditAndSingleEventConfirmed && x.assessedYear ≥ date.year &&
    (!x.oneJointShare || (x.buyer.filing == .joint && newPurchaseGrant x.buyer % 2 == 0)) &&
    x.earlierInstallmentsAssessed ≤ assignedHome x &&
    x.event.all (fun (d,_) => d.valid && d.stamp ≥ date.stamp)
def repaymentFor (x : BuyerReview) :=
  if !buyerKnown x || x.assessedYear > 2024 || stoppedHome x then 0
  else if acceleratedHome x then acceleratedAmount x
  else if x.buyer.purchaseOrInitialOccupancy.year == 2008 && Marketplace.installmentYear x.assessedYear then
    if x.assessedYear == 2024 then outstandingGrant x
    else min (outstandingGrant x) (DRD.ratio 1 15 (assignedHome x))
  else 0

theorem no_home_installments_after_2024 (x : BuyerReview) (done : 2024 < x.assessedYear) :
    repaymentFor x = 0 := by simp [repaymentFor,done]

def buyer2008 (year : Nat) : BuyerReview :=
  let b := HouseAcquisition.mk ⟨2008,6,1⟩ false .other 0 none true false .other true 200000 none
    false 67000 0 26 false false false false false false false true true
  ⟨b,year,false,7000,none,true⟩
def sale2008 (sales : Nat) :=
  {buyer2008 2024 with event := some (⟨2024,5,1⟩,.unrelatedSale sales 200000)}

theorem home_sale_capped_at_gain :
    repaymentFor (buyer2008 2024) = 500 ∧ repaymentFor (buyer2008 2025) = 0 ∧
    repaymentFor (sale2008 199500) = 0 ∧ repaymentFor (sale2008 199600) = 100 ∧
    repaymentFor (sale2008 210000) = 500 := by decide +kernel

def dutyClosing (days : Nat) : HouseAcquisition :=
  {(buyer2008 2024).buyer with
    purchaseOrInitialOccupancy := ⟨2011,6,30⟩
    officialDuty121OfEitherSpouse := .foreignService
    qualifyingOverseasDaysInWindow := days
    bindingContractAndScheduledClose := some (⟨2011,4,30⟩,⟨2011,6,30⟩)
    agiForElectedYear := 135000}

theorem overseas_purchase_window :
    newPurchaseGrant (dutyClosing 89) = 0 ∧ newPurchaseGrant (dutyClosing 90) = 4000 ∧
    newPurchaseGrant {(dutyClosing 90) with purchaseOrInitialOccupancy := ⟨2011,7,1⟩} = 0 := by
  decide +kernel
end TaxLaw.BusinessCreditsLaw
