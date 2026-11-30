import TaxLaw.PlaceOfSaleAndUse
import TaxLaw.PermitAssignment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive BusinessPlace where
  | california (site : Nat) | elsewhere (site : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson
def firstUseKey : BusinessPlace → Option Nat
  | .california k => some k
  | .elsewhere _ => none

structure DigitalBill where
  seller : Nat
  purchaser : Nat
  receiptsCents : Nat
  priceCents : Nat
  deriving Repr, ToJson, FromJson
structure EarlierDigitalBill where
  date : Date
  subject : LocationSubject
  bill : DigitalBill
  deriving Repr, ToJson, FromJson
structure DigitalIndex where
  computedOn : Date
  october2026 : Nat
  atCalculation : Nat
  deriving Repr, ToJson, FromJson
def adjustmentYear (y : Nat) := y ≥ 2031 && (y-2031)%5 == 0
def calculatedDigitalCents (c : DigitalIndex) : Option Nat :=
  let d := c.computedOn
  if !d.valid || civilDay d > civilDay ⟨d.year,10,1⟩ || c.atCalculation < c.october2026
  then none
  else (SalesAct.candidateLimitDollars d.year c.october2026 c.atCalculation).map
         (fun (_,_,dollars) => dollars*100)
structure DigitalWaiver where
  requestInPrescribedFormAndManner : Bool
  placesToDepartment : List BusinessPlace
  placesToRetailer : List BusinessPlace
  necessaryForEfficientAdministration : Bool
  grantedByDepartment : Bool
  deriving Repr, ToJson, FromJson
structure DigitalAccount where
  current : DigitalBill
  -- Earlier bills exclude the current one, including when billed on the
  -- same date. Include every electronic or remote sale of this pair.
  earlier : List EarlierDigitalBill
  insurerArticleXIII28 : Bool
  -- Official first operative year and amount in cents. The CPI
  -- calculation is a separate check of the published amount.
  officialLimit : Option (Nat × Nat)
  index : Option DigitalIndex
  expectedFirstUses : List BusinessPlace
  waiver : Option DigitalWaiver
  onlyInstallationOrDeploymentForSoleUseOutside : Bool
  deriving Repr, ToJson, FromJson
structure DigitalDeal where
  sale : SaleLocationFacts
  account : DigitalAccount
  deriving Repr, ToJson, FromJson
def samePair (a b : DigitalBill) := a.seller == b.seller && a.purchaser == b.purchaser
def billingMeasure (sales : Bool) (b : DigitalBill) :=
  if sales then b.receiptsCents else b.priceCents
def digitalYearGross (q : DigitalDeal) (sales : Bool) (year : Nat) :=
  q.account.earlier.foldl (fun total b =>
    if b.date.year == year && samePair b.bill q.account.current && electronicSubject b.subject
    then total + billingMeasure sales b.bill else total) 0
def completeDigitalDates (q : DigitalDeal) :=
  q.sale.date.valid && q.account.earlier.all fun b =>
    !samePair b.bill q.account.current || !electronicSubject b.subject ||
      (b.date.valid && civilDay b.date ≤ civilDay q.sale.date)
def officialDigitalLimit (q : DigitalDeal) : Option Nat := do
  let (start,amount) ← q.account.officialLimit
  let y := q.sale.date.year
  if !adjustmentYear (start-1) || start > y || start+5 ≤ y ||
      amount == 0 || amount % 100000000 != 0 then none
  else if q.account.index.any (fun c => c.computedOn.year+1 == start &&
      calculatedDigitalCents c != some amount) then none
  else some amount
def suppliesPlaces (expected reported : List BusinessPlace) :=
  expected.all (fun p => reported.contains p)
def submitsDigitalWaiver (q : DigitalDeal) :=
  q.account.waiver.any fun w => w.requestInPrescribedFormAndManner &&
    suppliesPlaces q.account.expectedFirstUses w.placesToDepartment
def digitalInputs (q : DigitalDeal) (sales : Bool) : SalesAct.Digital :=
  let y := q.sale.date.year
  {year := y
   remoteOrElectronic := q.sale.sellerIsRetailer && electronicSubject q.sale.subject
   insurerArticleXIII28 := q.account.insurerArticleXIII28
   thresholdCertifiedCents := officialDigitalLimit q
   priorOnePairCents := digitalYearGross q sales (y-1)
   currentOnePairIncludingTransactionCents :=
     digitalYearGross q sales y + billingMeasure sales q.account.current
   departmentGrantedEfficientWaiver := q.account.waiver.any (·.grantedByDepartment)
   applicationIncludingLocations := submitsDigitalWaiver q &&
      q.account.waiver.any (·.necessaryForEfficientAdministration)
   furnishedLocationsToRetailer := q.account.waiver.any
      (fun w => suppliesPlaces q.account.expectedFirstUses w.placesToRetailer)
   deemedOutside6010_5 := stateSaleLocation q.sale == some .outsideCalifornia
   reasonableAddressEffortProven := q.sale.reasonableEffortForCompleteAccurateAddressShownToDepartment}

-- Section 6052 excludes an insurer expressly. Under Regulation 1567(b)
-- an insurance company has no use tax to transfer under §6201.55.
def digitalParty (sales : Bool) (q : DigitalDeal) : SalesAct.Party :=
  if !GoodsLaw.inEdition true q.sale.date then .inactive
  else if q.account.insurerArticleXIII28 then .unaffected
  else if !completeDigitalDates q then .requireReview
  else SalesAct.remote sales (digitalInputs q sales)
def digitalExceeded (sales : Bool) (q : DigitalDeal) :=
  let p := digitalInputs q sales
  GoodsLaw.inEdition true q.sale.date && p.remoteOrElectronic &&
    !p.insurerArticleXIII28 && completeDigitalDates q &&
    (SalesAct.threshold p).any fun limit =>
      p.currentOnePairIncludingTransactionCents > limit ||
      (p.year ≥ 2028 && p.priorOnePairCents > limit)
def digitalCrossing (sales : Bool) (q : DigitalDeal) :=
  let p := digitalInputs q sales
  digitalExceeded sales q && (SalesAct.threshold p).any fun limit =>
    digitalYearGross q sales p.year ≤ limit && (p.year < 2028 || p.priorOnePairCents ≤ limit)
def directDigitalUseExcluded (sales : Bool) (q : DigitalDeal) :=
  let who := digitalParty sales q
  (who == .buyerSelfAssessWithPermit || (!sales && who == .retailerAfterWaiver)) &&
    q.account.onlyInstallationOrDeploymentForSoleUseOutside

def digitalPairExample : DigitalDeal :=
  let s := rankedDeliveryExample
  let earlier :=
    [⟨s.date,s.subject,⟨1,2,499999900,499999900⟩⟩,
     ⟨s.date,s.subject,⟨3,2,400000000,400000000⟩⟩]
  ⟨s,⟨⟨1,2,101,101⟩,earlier,false,none,none,[.california 23],none,false⟩⟩
def waiverExample : DigitalDeal :=
  let q := digitalPairExample
  let places := q.account.expectedFirstUses
  {q with account := {q.account with waiver := some ⟨true,places,places,true,true⟩}}
def priorYearDigitalExample (year : Nat) : DigitalDeal :=
  let q := digitalPairExample
  {sale := {q.sale with date := ⟨year,1,2⟩}
   account := {q.account with
     earlier := [⟨⟨year-1,12,31⟩,q.sale.subject,⟨1,2,500000001,500000001⟩⟩]}}
theorem digital_insurer_excluded (q : DigitalDeal)
    (operative : GoodsLaw.inEdition true q.sale.date) (insurer : q.account.insurerArticleXIII28)
    (s : Bool) : digitalParty s q = .unaffected := by simp [digitalParty,operative,insurer]
theorem digital_pair_boundary :
    let q := digitalPairExample
    let equal := {q with account := {q.account with current := ⟨1,2,100,100⟩}}
    digitalParty true equal = .unaffected ∧ digitalCrossing true q ∧
    digitalParty true q = .buyerSelfAssessWithPermit ∧
    digitalParty false waiverExample = .retailerAfterWaiver ∧
    digitalParty true (priorYearDigitalExample 2027) = .unaffected ∧
    digitalParty true (priorYearDigitalExample 2028) = .buyerSelfAssessWithPermit ∧
    digitalParty true (priorYearDigitalExample 2032) = .requireReview := by decide +kernel
theorem five_year_price_adjustment :
    calculatedDigitalCents ⟨⟨2031,10,1⟩,100,110⟩ = some 600000000 ∧
    calculatedDigitalCents ⟨⟨2032,10,1⟩,100,110⟩ = none ∧
    calculatedDigitalCents ⟨⟨2036,10,2⟩,100,110⟩ = none := by decide +kernel
end TaxLaw.StateProcedureLaw
