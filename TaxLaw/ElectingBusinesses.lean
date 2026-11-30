import TaxLaw.PropertyCreditSale
import TaxLaw.DividingEligibleCredits

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)
open ReturnsAndCollectionLaw (resolve permits Resolution prescribed_effect)

def energyProgram : SpecialExcise.Credit → CreditSection
  | .station30CBusiness => .c30C
  | .renewable => .c45
  | .sequestration => .c45Q
  | .nuclear => .c45U
  | .hydrogen => .c45V
  | .commercial45Wd3 => .c45W
  | .manufacturing => .c45X
  | .cleanProduction => .c45Y
  | .cleanFuel => .c45Z
  | .energy => .c48
  | .advancedProject => .c48C
  | .cleanInvestment => .c48E
  | .smallAgriBiodiesel => .c40A

def documentedService : EarnedCredit → Option Date
  | .cleanPlant q => some q.service
  | .hydrogen q => some (hydrogenClock q)
  | .manufactured q => some q.produced
  | .sequestration q => some (effectiveService q)
  | .transport q => some q.facility.service
  | .energyFactory q => some q.award.assetService
  | .legacyPower q => some q.project.service
  | .legacyAsset q => some q.project.service
  | _ => none

def checkCreditOffered (x : AnnualEnergyContract) (q : EarnedCredit) : Option IssuedCredit := do
  let p := x.details
  let sourceDate ← documentedService q
  guard (sourceDate.stamp == p.firstInServiceOrBiofuelSaleUse.stamp &&
    (productionTerm p.credit == 0 || sourceDate.year == x.originalServiceTaxYear))
  let generated ← creditFromWork q
  match generated with
  | [item] =>
    guard (item.lot.origin == 2025 && item.lot.component == energyProgram p.credit &&
      item.lot.dollars == p.asDeterminedOriginally && item.federalExpenseDisallowed == 0)
    return item
  | _ => none

structure EnergyFiling where
  contract : AnnualEnergyContract
  project : EarnedCredit
  /-- Direct calendar-year taxable producer. Only this one elected
      property. Income inputs reflect both jurisdictions' treatment
      of sale proceeds and depreciation. Exclude this credit from
      both existing schedules. -/
  issuer : JointBusiness
  buyer : Option JointBusiness
  distinctPropertyNoPassiveOrAgencyAdjustment : Bool
  deriving Repr, ToJson, FromJson

structure MonetizedTax where
  issuer : JointCreditResult
  buyer : Option JointCreditResult
  netElectivePayment : Nat
  issuerFederalAfterDeemedPayment : Int
  issuerCombinedAfterDeemedPayment : Int
  buyerCredit : Nat
  cashConsideration : Nat
  deriving Repr, DecidableEq, ToJson

def postProjectBasis (s : JointCreditResult) (credit : IssuedCredit) :=
  {s with business :=
    {s.business with basisDecrease := s.business.basisDecrease + credit.ordinaryBasisReduction}}

def companyOpening : JointBusiness → Option JointBusiness
  | .owner .. => none
  | .company c t s =>
    if s.otherClaims.any (·.origin > 2025) then none
    else some (.company c t {s with pastRooms := []})

-- §1.6417-2(e). First compute usage with the whole elected amount,
-- before allocating §38(d) seniority. Rerun §39 only on the credits
-- remaining after the net election. For calendar C corporations
-- §38(c)(6) gives a common aggregate capacity for all three baskets.
def electOnCorporateReturn (q : EnergyFiling) (a : IssuedCredit) : Option MonetizedTax := do
  guard (q.buyer.isNone && ordinaryElectingKind q.contract.details.credit)
  let original ← companyOpening q.issuer
  let withGross ← fileBusinessReturn (withEarlierCredit original a.lot)
  let amount := a.lot.dollars
  let full := basketTotal withGross.business.claimed
  let absorbed := basketTotal withGross.business.used
  let payment := netElection amount (full-amount) absorbed
  let adjusted := {a.lot with dollars := amount-payment}
  let result ← fileBusinessReturn (withEarlierCredit q.issuer adjusted)
  guard (basketTotal result.business.used == absorbed &&
    (payment == amount || basketTotal result.business.claimed == absorbed))
  let r := postProjectBasis result a
  return ⟨r,none,payment,r.usNetTax-payment,r.combinedNetTax-payment,0,0⟩

def transferOnReturns (q : EnergyFiling) (a : IssuedCredit) (sold : Nat) : Option MonetizedTax := do
  let terms ← q.contract.transfer
  let buyer ← q.buyer
  guard (!terms.recoveryEvent && terms.firstBuyerYearEnd.stamp == 20251231 &&
    terms.precedingBuyerYearEnd.stamp == 20241231)
  let kept := {a.lot with dollars := a.lot.dollars-sold}
  let transferred := {a.lot with dollars := sold}
  let seller ← fileBusinessReturn (withEarlierCredit q.issuer kept)
  let r := postProjectBasis seller a
  let recipient ← fileBusinessReturn (withEarlierCredit buyer transferred)
  return ⟨r,some recipient,0,r.usNetTax,r.combinedNetTax,sold,terms.cash⟩

def monetizedIncome (q : EnergyFiling) : Option MonetizedTax := do
  let x := q.contract
  guard (q.distinctPropertyNoPassiveOrAgencyAdjustment && x.details.agencyFinalAllowable.isNone &&
    x.details.starts.stamp == 20250101 && x.filing.yearEnds.stamp == 20251231 && x.owner == .taxablePerson)
  let amount ← grossShifting x
  let credit ← checkCreditOffered x q.project
  if x.details.election == .directPay then electOnCorporateReturn q credit
  else transferOnReturns q credit amount

def electionBooksRule (k : String) (q : EnergyFiling) : Option (Resolution MonetizedTax) := do
  let key := if q.contract.details.election == .directPay then "US:6417" else "US:6418"
  guard (k == key)
  let v ← monetizedIncome q
  return .onlyWhen true v v

theorem electionBooks_exact (k : String) (q : EnergyFiling) (v : MonetizedTax) :
    resolve (electionBooksRule k) q = some v ↔ permits (electionBooksRule k) q v :=
  prescribed_effect _ _ _

def factorySale : EnergyFiling :=
  let baseline := annualTransfer false
  let q := plantLetter 2000
  let details := {baseline.details with
    credit := .advancedProject,firstInServiceOrBiofuelSaleUse := q.award.assetService,
    asDeterminedOriginally := 54000,paymentOrBuyerClaim := 35000,agencyFinalAllowable := none}
  let sale := baseline.transfer.map fun t => {t with cash := 30000}
  let base := JointBusiness.company Cases.company .standard ⟨[],[],[],true⟩
  ⟨{baseline with details,transfer := sale},.energyFactory q,base,some base,true⟩

def domesticModuleElection (other : Nat) : EnergyFiling :=
  let sample := localGrant
  let m := moduleLot 2
  let details := {sample.details with
    credit := .manufacturing,firstInServiceOrBiofuelSaleUse := m.produced,entity6417d1A := false,
    electingTaxpayerApprovedYears6417d := true,asDeterminedOriginally := 90,paymentOrBuyerClaim := 90}
  let corp := JointBusiness.company Cases.company .standard ⟨[],[currentLot .c45B other],[],true⟩
  ⟨{sample with details,owner := .taxablePerson,grant := none},.manufactured m,corp,none,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

theorem buyer_and_factory_share_once :
    (monetizedIncome factorySale).map (fun r =>
      (r.issuer.business.basisDecrease,r.issuer.usNetTax,r.buyerCredit,r.buyer.map (·.usNetTax))) =
        some (54000,144,35000,some 0) := by decide +kernel

theorem election_applies_before_priority :
    let report := fun (n : Nat) => (monetizedIncome (domesticModuleElection n)).map (fun r =>
      (r.netElectivePayment,r.issuer.business.used.specified,r.issuerFederalAfterDeemedPayment))
    report 0 = some (0,0,19054) ∧ report 19100 = some (46,19100,-46) ∧
    report 20000 = some (90,19144,-90) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
