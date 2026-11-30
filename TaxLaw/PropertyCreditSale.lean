import TaxLaw.InvestmentAnnualClaims
import TaxLaw.FuelCarryReturn

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Income already reflects disposition gain/loss using restored basis
    and any state adjustments. Exclude this property's carry and
    post-disposition installment from the incoming business schedule. -/
structure PropertySaleReturn where
  otherIncomeAndCredits : JointBusiness
  disposed : RecaptureProperty
  installment : Option RestorationClaim
  dispositionBasesAndDistinctCreditsChecked : Bool
  deriving Repr, ToJson, FromJson

def postSurcharge (s : JointCreditResult) (tax : Nat) : JointCreditResult :=
  let owner := s.owner.map (fun v =>
    {v with settlement := v.settlement.map (fun (f,c) => (f+tax,c))})
  {s with usNetTax := s.usNetTax+tax,combinedNetTax := s.combinedNetTax+tax,owner}

theorem recapture_creates_no_credit_room (s : JointCreditResult) (tax : Nat) :
    (postSurcharge s tax).business = s.business ∧
    (postSurcharge s tax).combinedNetTax = s.combinedNetTax + tax := ⟨rfl,rfl⟩

/-- Historic credits remaining after an ordinary sale. The five
    tax years need not match the five placement anniversaries. -/
def historicAfterSale (x : RecaptureProperty) (q : RestorationClaim) : Option Nat := do
  guard (x.kind == .rehab && x.placed.stamp == q.placed.stamp && x.placed.year < 2025 &&
    q.unrecoveredProgressQRE == 0 && q.use.user == .taxableOrCoop521)
  match x.event with
  | .disposition .other =>
    let (annual,_) ← rehabShares q x.placed.year
    let years := min 5 (2025-x.placed.year)
    let (_,share,remaining) ← StateCreditLaw.historicExit
      ⟨.other,annual,anniversaryCount x.placed x.changed,years⟩
    return if remaining == 0 then 0 else DRD.ratio 1 500 share
  | _ => none

structure SaleAndCreditBooks where
  event : RecaptureNotice
  annualRetained47 : Nat
  liability : JointCreditResult
  deriving Repr, DecidableEq, ToJson

def closePropertyYear (q : PropertySaleReturn) : Option SaleAndCreditBooks := do
  let x := q.disposed
  let needsRehab := match x.event with
    | .disposition .other => x.kind == .rehab && x.placed.year < 2025 && x.placed.year+5 > 2025
    | _ => false
  guard (q.dispositionBasesAndDistinctCreditsChecked && (!needsRehab || q.installment.isSome))
  let notice ← investmentRecapture x
  let annual ← match q.installment with
    | none => pure 0
    | some h => historicAfterSale x h
  let opening := notice.retainedCarry.foldl withEarlierCredit q.otherIncomeAndCredits
  let adjusted := if annual == 0 then opening else
    withEarlierCredit opening {currentLot .c47 annual with post2007Rehab := true}
  let r ← fileBusinessReturn adjusted
  return ⟨notice,annual,postSurcharge r notice.additionalTax⟩

def propertySaleRule (k : String) (x : PropertySaleReturn) : Option (Resolution SaleAndCreditBooks) := do
  guard (k == "US:50" || (k == "US:47" && x.installment.isSome))
  let r ← closePropertyYear x
  return .onlyWhen true r r

theorem propertySale_exact (k : String) (x : PropertySaleReturn) (v : SaleAndCreditBooks) :
    resolve (propertySaleRule k) x = some v ↔ permits (propertySaleRule k) x v :=
  prescribed_effect _ _ _

def soldGenerator (day : Nat) : PropertySaleReturn :=
  ⟨.company Cases.company .standard ⟨[],[],[],true⟩,earlyDisposition day,none,true⟩

-- Treasury's numerical example moved forward two calendar years.
def soldHistoric : PropertySaleReturn :=
  let item : RestorationExpense :=
    ⟨⟨2022,5,1⟩,200000,.residentialRental,false,true,true,false,false,false,false,0⟩
  let asset := {borrowingForLandmark 0 with
    expenses := [item], placed := ⟨2023,4,1⟩, periodStart := ⟨2022,1,1⟩}
  let sale : RecaptureProperty :=
    ⟨.rehab,asset.placed,⟨2025,4,2⟩,.disposition .other,[⟨2023,8000,0⟩,⟨2024,8000,0⟩],[],0,true⟩
  ⟨(soldGenerator 1).otherIncomeAndCredits,sale,some asset,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

theorem disposition_returns_repriced :
    (closePropertyYear (soldGenerator 2)).map (fun r =>
       (r.event.basisRestoredBeforeEvent,r.liability.usNetTax,r.liability.caNetTax)) =
         some (6000,26544,8840) ∧
    (closePropertyYear soldHistoric).map (fun r =>
       (r.event.additionalTax,r.annualRetained47,r.liability.usNetTax)) =
         some (9600,3200,25544) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
