import TaxLaw.ForeignShipping
import TaxLaw.CompanyChecks
namespace TaxLaw.Elections
open SourceReading Lean Markets
open California (Date)

structure OceanRevenue where
  core : Nat
  secondary : Nat
  incidental : Nat
  expensesAndLossesAttributableToExclusion : Nat
  interestExpense : Nat
  companyVesselToGroupAssetFMV : Fraction
  deriving Repr, ToJson, FromJson
def ancillary (m : OceanRevenue) :=
   min (m.core/5) m.secondary + min (m.core/1000) m.incidental
def shipIncome (m : OceanRevenue) := m.core+ancillary m
def allocatedInterest (m : OceanRevenue) :=
  scaled m.interestExpense m.companyVesselToGroupAssetFMV.owned m.companyVesselToGroupAssetFMV.total
def rebased (m : OceanRevenue) : Int :=
  (m.expensesAndLossesAttributableToExclusion:Int)+allocatedInterest m-shipIncome m
def activities : Article "US:1356" := ⟨direct (fun _ => true) shipIncome⟩
def exclusions : Article "US:1357" :=
  ⟨direct (fun m : OceanRevenue => m.companyVesselToGroupAssetFMV.valid) rebased⟩
def isolatedTax (regular credit notional : Nat) := (regular-credit)+tonTax notional
def shippingCredit : Article "US:1358" :=
  ⟨direct (fun x : Bool × Nat × Nat × Nat => x.1)
   (fun x => isolatedTax x.2.1 x.2.2.1 x.2.2.2)⟩
theorem credit_firewall (a c b : Nat) : tonTax b ≤ isolatedTax a c b := by
  unfold isolatedTax; omega
theorem earned_only (q : OceanRevenue) :
    shipIncome q ≤ q.core+q.secondary+q.incidental := by unfold shipIncome ancillary; omega

structure ShippingInterest where
  fromGrossAndCostsBeforeExclusions : Corp.Corporation2025
  earning : OceanRevenue
  ships : List Vessel
  adoption : ElectionS
  californiaProfitAndStateDeductionIndependentlyVerified : Bool
  oneCalendarCompanyNoCessationNoOtherOffsets : Bool
  deriving Repr, ToJson, FromJson
structure OceanTax where
  elected : Bool
  grossExcluded : Nat
  interestDisallowed : Nat
  notionalCents : Nat
  ordinaryReturn : Corp.Both
  onlyShippingTax : Nat
  finalFederal : Nat
  federalAndState : Int
  deriving Repr, ToJson
def validElectionS (v : ElectionS) :=
  v.revoked.all (fun d => d.valid2025) &&
  v.prospectiveRevocation.all (fun d => d.valid && v.revoked.any (fun a => a.stamp ≤ d.stamp)) &&
  v.priorOwnedOrBareboat.valid && (v.firstElectionYear || v.previousOwnedOrBareboat.valid)
def shippingReturn (v : ShippingInterest) : Except String OceanTax := do
  let x := v.fromGrossAndCostsBeforeExclusions
  if !v.oneCalendarCompanyNoCessationNoOtherOffsets ||
     !v.californiaProfitAndStateDeductionIndependentlyVerified ||
     !v.earning.companyVesselToGroupAssetFMV.valid || !validElectionS v.adoption ||
     v.ships.isEmpty || !v.ships.all qualifyingUse || Corp.applicable x.us.group ||
     Corp.largeReceipts x.us.group || x.us.retained.isSome || x.us.regularFTC != 0 || !x.us.losses.isEmpty then
     throw "Review qualifying days, co-operator allocations, all revocation dates, disallowed expenses, state apportionment and deductible state tax independently. Exclude controlled groups, unavailable prior-year facts, CAMT, BEAT, NOL, cessation or special zone usage."
  let elect := effectiveS v.adoption
  let z := v.earning
  let ret ← Corp.calculate {x with federalAdjustment := x.federalAdjustment+(if elect then rebased z else 0)}
  let ship := if elect then (v.ships.map deemedCents).sum else 0
  let t := tonTax ship
  return ⟨elect,if elect then shipIncome z else 0,if elect then allocatedInterest z else 0,
    ship,ret,t,ret.federal.netTax+t,ret.netTax+t⟩
def carrier (tons : Nat) (cancel := 16) : ShippingInterest :=
  ⟨{Cases.company with operatingProfit := 5000000},
   ⟨20000000,5000000,22000,20000000,100000,⟨4,5⟩⟩,
   [⟨true,true,50000,tons,⟨1,1⟩,250,0,false,false,false,⟨1,1⟩⟩],
   ⟨true,false,none,false,⟨1,4⟩,⟨1,4⟩,some ⟨2025,4,cancel⟩,none⟩,true,true⟩
theorem IRS_secondary :
    ancillary {(carrier 25000).earning with incidental := 0} = 4000000 ∧
    ancillary {(carrier 25000).earning with secondary := 3000000,incidental := 0} = 3000000 :=
  by decide +kernel

structure Replacement where
  eligibleOperatorAndBothVessels : Bool
  taxableTransactionAndElection : Bool
  sold : Date
  qualifyingPurchase : Date
  endFirstRealizationYear : Date
  approvedLaterDeadline : Option Date
  price : Nat
  originalBasis : Nat
  replacementCost : Nat
def replaced (q : Replacement) :=
  q.eligibleOperatorAndBothVessels && q.taxableTransactionAndElection &&
  q.sold.valid && q.qualifyingPurchase.valid && q.endFirstRealizationYear.valid &&
  (ISO.afterMonths q.qualifyingPurchase 12).valid &&
  (ISO.afterMonths q.qualifyingPurchase 12).stamp ≥ q.sold.stamp &&
  q.qualifyingPurchase.stamp ≤ (q.approvedLaterDeadline.getD (ISO.afterMonths q.endFirstRealizationYear 36)).stamp
def vesselRoll (q : Replacement) :=
  let gain := q.price-q.originalBasis
  let r := min gain (q.price-q.replacementCost)
  (r,q.replacementCost-(gain-r))
def replace : Article "US:1359" := ⟨direct replaced vesselRoll⟩
theorem reinvest (q : Replacement) :
    (vesselRoll q).1+q.replacementCost = q.price-q.originalBasis+(vesselRoll q).2 := by
  simp only [vesselRoll]; omega
end TaxLaw.Elections
