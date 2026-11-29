import TaxLaw.BankReserves

namespace TaxLaw.Financial
open Lean SourceReading

structure SavingsInstitution where
  eligibleCharteredAndSupervised : Bool
  depositDividendOrInterestPaidOrCredited : Nat
  demandWithdrawableExceptCustomaryNotice : Bool
def deposits : Article "US:591" :=
  ⟨direct (fun z => z.eligibleCharteredAndSupervised && z.demandWithdrawableExceptCustomaryNotice)
    SavingsInstitution.depositDividendOrInterestPaidOrCredited⟩

structure Distribution where
  amount : Nat
  baseReserve : Nat
  supplemental : Nat
  post1951EPIncludingApplicableAAA : Nat
  redemptionOrLiquidation : Bool
  exceptionOrDeductible591 : Bool
def reachesReserve (x : Distribution) :=
  if x.baseReserve = 0 || x.exceptionOrDeductible591 then 0 else
    min (x.baseReserve+x.supplemental)
      (x.amount-(if x.redemptionOrLiquidation then 0 else x.post1951EPIncludingApplicableAAA))
def legacyThrift : Article "US:593" :=
  ⟨direct (fun _ => true) (fun s =>
    (reachesReserve s,"gross up reserve charges for attributable federal tax. No 593(a)-(d) additions after 1995."))⟩

theorem reserve_priority (s : Distribution) :
    reachesReserve {s with redemptionOrLiquidation := false} ≤
      reachesReserve {s with redemptionOrLiquidation := true} := by
  simp [reachesReserve]; grind

structure Departments where
  mutualSavingsNoSharesAuthorized : Bool
  distinctLifeBusinessQualified : Bool
  businessTaxExcludingLife : Nat
  lifeDepartmentTax : Nat
def separateBooks : Article "US:594" :=
  ⟨direct (fun v : Departments => v.mutualSavingsNoSharesAuthorized && v.distinctLifeBusinessQualified)
    (fun v => v.businessTaxExcludingLife+v.lifeDepartmentTax)⟩

structure Assistance where
  coveredAgencyAssistance : Bool
  non381AssetAcquisition : Bool
def regulations : Article "US:597" := ⟨direct Assistance.coveredAgencyAssistance (fun q =>
  if q.non381AssetAcquisition then "transferor accounts for aid; allocate basis including rights to assistance"
  else "regulations for aid, basis or attributes and parent adjustments")⟩

structure Common where
  fundBank : Charter
  collectiveFiduciaryOrApprovedCustodianOnly : Bool
  regulatoryConformity : Bool
  participationUnits : Nat
  totalUnits : Nat
  shortTerm : Int
  longTerm : Int
  taxableOrdinary : Int
  withdrawalValueAtEnd : Option Nat
  adjustedBasisOfUnitsWithdrawn : Nat
  withdrawalLong : Bool
  deriving Repr, ToJson, FromJson
def isFund (r : Common) :=
  institution r.fundBank && r.collectiveFiduciaryOrApprovedCustodianOnly && r.regulatoryConformity
def canShare (q : Common) :=
  isFund q && q.participationUnits > 0 && q.participationUnits ≤ q.totalUnits &&
    (q.withdrawalValueAtEnd.isSome || q.adjustedBasisOfUnitsWithdrawn == 0)
def proportionate (q : Common) (value : Int) : Int :=
  let a := DRD.ratio q.participationUnits q.totalUnits value.natAbs
  if value < 0 then -(a:Int) else a
structure Items where
  short : Int
  long : Int
  ordinary : Int
  separateWithdrawal : Int
  deriving Repr, ToJson, DecidableEq
def passToOwner (q : Common) : Items :=
  let gain := (q.withdrawalValueAtEnd.map (fun t => (t:Int)-q.adjustedBasisOfUnitsWithdrawn)).getD 0
  ⟨proportionate q q.shortTerm + (if q.withdrawalLong then 0 else gain),
    proportionate q q.longTerm + (if q.withdrawalLong then gain else 0),
    proportionate q q.taxableOrdinary,gain⟩
def notCorporate : Article "US:584" :=
  ⟨direct canShare (fun q => ("no fund gain on subscriptions or withdrawals; no entity tax",passToOwner q))⟩
theorem withdrawal_counted_once (p : Common) :
    (passToOwner p).short+(passToOwner p).long =
    proportionate p p.shortTerm + proportionate p p.longTerm + (passToOwner p).separateWithdrawal := by
  simp only [passToOwner]; split <;> omega

structure Client where
  pooled : Common
  wages : Nat
  sameAllocationFullYearOnlyThreeClassesNoOtherEvents : Bool
  deriving Repr, ToJson, FromJson
structure PersonalShare where
  distributed : Items
  owner : Personal.Output
  deriving Repr, ToJson

def shareTax (v : Client) : Except String PersonalShare := do
  let q := v.pooled
  let a := passToOwner q
  if !canShare q || !v.sameAllocationFullYearOnlyThreeClassesNoOtherEvents ||
     (v.wages:Int)+min 0 a.ordinary < 60000 || a.short+a.long < -3000 ||
     v.wages + a.ordinary.toNat + a.short.toNat + a.long.toNat > 150000 then
    throw "Single resident, constant share of same items in both jurisdictions. Establish basis, holding period and no separate AMT, NIIT, credits, deductions or carryovers."
  let o := Payout.ordinaryOwner v.wages true a.long 0
  let h := {o.base.household with shortTermGains := a.short,otherIncome := a.ordinary}
  let r ← Personal.calculate {o with base := {o.base with household := h}}
  return ⟨a,r⟩

def pooledShare (long := true) : Client :=
  ⟨⟨⟨false,true,true,true,true⟩,true,true,35,500,20000,130000,50000,some 100000,89000,long⟩,80000,true⟩
theorem withdraw_gain_character :
    passToOwner (pooledShare true).pooled = ⟨1400,20100,3500,11000⟩ ∧
    passToOwner (pooledShare false).pooled = ⟨12400,9100,3500,11000⟩ := by decide +kernel

end TaxLaw.Financial
