import TaxLaw.BusinessCreditReturns
import TaxLaw.IntegrationChecks

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution permits resolve prescribed_effect)

inductive JointBusiness where
  | company (income : Corp.Corporation2025) (threshold : Threshold) (schedule : CreditSchedule)
  | owner (income : TaxLaw.Return) (spouseHasCarryOrCurrent : Bool) (schedule : CreditSchedule)
  deriving Repr, ToJson, FromJson

structure OwnerCredits where
  agiUS : Int
  agiCA : Int
  itemized : Bool
  qbiDeduction : Int
  minCredit : Int
  minCarry : Int
  caPteCredit : Int
  unusedPte : Option Nat
  /-- Balance due less refund, federal then state. -/
  settlement : Option (Int × Int)
  deriving Repr, DecidableEq, ToJson

structure JointCreditResult where
  business : BusinessLedger
  usTaxable : Int
  caTaxable : Int
  usNetTax : Int
  caNetTax : Int
  combinedNetTax : Int
  owner : Option OwnerCredits
  deriving Repr, DecidableEq, ToJson

def ownerAccounts (r : TaxLaw.Receipt) (ledger : BusinessLedger) : JointCreditResult :=
  let f := r.owner.federal
  let us := f.line
  let ca := r.owner.california
  let balance := fun (p : Payments.Settlement) => (p.balanceDueDollars:Int)-p.refundDollars
  let pay := r.settlement.map fun p => (balance p.federal,balance p.california)
  let account := OwnerCredits.mk us.agi ca.worldAGI f.audit.itemizing us.qbiDeduction
    f.audit.minimumCredit f.audit.minimumCarry ca.creditsUsed.pte r.unusedPte2025 pay
  ⟨ledger,us.taxableIncome,ca.source.taxable,us.netTax,ca.netTax,r.owner.netTax,some account⟩

def companyAccounts (r : Corp.Both) (ledger : BusinessLedger) : JointCreditResult :=
  ⟨ledger,r.federal.loss.taxable,r.california.taxable,
   r.federal.netTax,r.california.tax,r.netTax,none⟩

def fileBusinessReturn : JointBusiness → Option JointCreditResult
  | .company x t q => do
    let (r,b) ← corporationWithGBC x t q
    return companyAccounts r b
  | .owner r spouse q => do
    let (v,b) ← personalWithGBC r spouse q
    return ownerAccounts v b

def businessJointRule (k : String) (x : JointBusiness) : Option (Resolution JointCreditResult) := do
  let q := match x with | .owner _ _ s | .company _ _ s => s
  guard (k == "US:38" || k == "US:39" ||
    q.accruals.any (fun claim => applicationUses claim k))
  let r ← fileBusinessReturn x
  return .onlyWhen true r r

theorem businessJoint_exact (k : String) (x : JointBusiness) (v : JointCreditResult) :
    resolve (businessJointRule k) x = some v ↔ permits (businessJointRule k) x v :=
  prescribed_effect _ _ _

def oneCompany (claim : EarnedCredit) : JointBusiness :=
  .company Cases.company .standard ⟨[claim],[],[],true⟩

def cafeClaims : CreditSchedule :=
  let worker := ShopWorker.mk .commonLaw false false 0 false false false 200 1400 30000 3000 3300
  let shop := {seasonalShop 120 with workers := [worker]}
  let month := {tippedWorkerMonth .foodOrBeverage with
    wagesWithoutTipsCents := 200000,customerTipsCents := 100000}
  ⟨[.shop shop,.tips ⟨[month],true,false⟩],[],[],true⟩

def incorporatedCafe : JointBusiness :=
  .company Cases.company .standard cafeClaims

def ownerCafe (priorMinimum : Nat) : JointBusiness :=
  let r := Cases.shareholder
  let income := {r.income with credits := {r.income.credits with priorAMTAvailable8801Line21 := priorMinimum}}
  let s := {Cases.sBusiness with
    corporateActivity := {Cases.regularCA with payroll := ⟨130000,130000⟩},
    wageLimitationBasis := 130000}
  .owner {r with business := some s,income,payments := some Cases.onTime} false cafeClaims

def batteryPlantLoss : JointBusiness :=
  let old := (List.range' 2022 3).map (fun y => PastRoom.mk y ⟨20,20,20⟩)
  let q := CreditSchedule.mk [.manufactured (moduleLot 2)] [] old true
  .company {Cases.company with operatingProfit := 0} .standard q

def taxablePlant (e : Production.Elect) :=
  let c := cleanFacility e 15
  oneCompany (.cleanPlant {c with products := {c.products with directPay6417 := false}})

end TaxLaw.BusinessCreditsLaw
