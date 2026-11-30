import TaxLaw.ExemptionComponents
import TaxLaw.BusinessInterest

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Interest
deriving instance DecidableEq for Interest.Vehicle

inductive RatesApproved where
  | electricWaterOrSewage | localGasOrSteam | pipelineGasOrSteam | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure BusinessDebtYear where
  year : Nat
  taxpayer : Interest.Business
  income : Interest.IncomeAdjustments
  foreignInclusions951_951A_78 : Nat
  related245Aor250Deductions : Nat
  alreadyCapitalized263g263Af : Nat
  mustOtherwiseCapitalize : Nat
  chosenCapitalizationAfter2025 : Nat
  utility : RatesApproved
  cooperative199Ad : Bool
  vehicle : Interest.Vehicle
  saleOrLeaseInventory : Bool
  vehicleIsCollateral : Bool
  floorPlanClaim : Nat
  deriving Repr, ToJson, FromJson

def receiptsCap448 (y : Nat) := if y==2025 then 31000000 else 32000000

def grossByYear (p : BusinessDebtYear) :=
  decide ((p.taxpayer.preceding.map annual).sum ≤ receiptsCap448 p.year * 27720 * p.taxpayer.preceding.length)

def totalCapitalizable (p : BusinessDebtYear) := p.mustOtherwiseCapitalize+p.chosenCapitalizationAfter2025

def debtAndATI (x : BusinessDebtYear) : Interest.Business :=
  let modern := x.year≥2026
  let floor := floorCredit x.vehicle x.saleOrLeaseInventory x.vehicleIsCollateral x.floorPlanClaim
  let earnings := ati {x.income with floorFinancingLine20:=floor} -
    if modern then ((x.foreignInclusions951_951A_78 : Int) - x.related245Aor250Deductions) else 0
  {x.taxpayer with
    current := x.taxpayer.current + if modern then totalCapitalizable x else 0
    floorExpense := floor
    businessInterestIncome := x.income.interestIncome
    adjustedTaxableIncome := earnings}

structure ExpenseOrBasis where
  cap : Interest.BusinessAmounts
  basis : Nat
  deductible : Nat
  deriving Repr, ToJson

def permittedAndCarried (p : BusinessDebtYear) : ExpenseOrBasis :=
  let x := debtAndATI p
  let test := !excepted x.activity && (x.taxShelter || !grossByYear p)
  let r := carryAt x test
  let base := totalCapitalizable p
  let fromPool := if p.year≥2026 then min base r.federalAllowed else 0
  ⟨r,p.alreadyCapitalized263g263Af+(if p.year≥2026 then fromPool else base),r.federalAllowed-fromPool⟩

def validInterestYear (p : BusinessDebtYear) : Bool :=
  let b := debtAndATI p
  (p.year==2025 || p.year==2026) && b.groupHistoryFrom+b.preceding.length==p.year &&
    (p.year≥2026 || p.chosenCapitalizationAfter2025==0) && b.floorExpense≤p.taxpayer.current &&
    businessValid {b with groupHistoryFrom:=2025-b.preceding.length} &&
    (b.activity != .listedUtility true || p.utility != .other)

theorem no_lost_capital_interest (p : BusinessDebtYear) :
    let s := permittedAndCarried p
    s.basis+s.deductible+s.cap.excessForPartners+s.cap.federalForNextYear =
      p.taxpayer.current+p.taxpayer.priorUS+totalCapitalizable p+p.alreadyCapitalized263g263Af := by
  unfold permittedAndCarried carryAt
  dsimp only
  have e : (debtAndATI p).current = p.taxpayer.current +
    (if p.year≥2026 then totalCapitalizable p else 0) := rfl
  have prior : (debtAndATI p).priorUS = p.taxpayer.priorUS := rfl
  rw [e,prior]
  split <;> split <;> split <;> omega

structure PartnershipInterest where
  partnerOwnATIExcludingShare : Int
  allocatedExcessTaxableIncome : Nat
  previousAllocatedInterest : Nat
  sameSource : Bool
  excessInterestIncome : Nat
  basisBeforeEarlierAllocation : Nat
  releasedPreviously : Nat
  disposedOrTransferred : Bool
  deriving Repr, ToJson, FromJson

def interestAllocations (p : BusinessDebtYear) (k : PartnershipInterest) : List EstimateLine :=
  let b := debtAndATI p
  let u := permittedAndCarried p
  let r := u.cap
  let valid := validInterestYear p
  let dollars := baseLine valid
  let pass := valid && b.entity== .partnership
  let level := baseLine pass
  let eti := excessTaxable b.adjustedTaxableIncome b.current b.floorExpense b.businessInterestIncome
  let old := k.previousAllocatedInterest-k.releasedPreviously
  let checked := pass && k.releasedPreviously≤k.previousAllocatedInterest && k.allocatedExcessTaxableIncome≤eti
  let now := released k.sameSource old k.allocatedExcessTaxableIncome k.excessInterestIncome
  let (basis,restore) := basisChange k.basisBeforeEarlierAllocation k.previousAllocatedInterest (k.releasedPreviously+now)
  let ordinary := 3*b.adjustedTaxableIncome.toNat
  let out := 10*(b.current-b.floorExpense-b.businessInterestIncome)
  let net := baseLine checked k.allocatedExcessTaxableIncome
  [dollars r.federalAllowed ++ missingEstimate (!valid) "Check aggregation, year, business and prior balances.",
   dollars b.businessInterestIncome,fractionLine valid ordinary 10,dollars b.floorExpense,dollars (shareATI b.adjustedTaxableIncome),
   dollars r.federalForNextYear,metTest (valid && !b.taxShelter && grossByYear p),metTest pass,level u.deductible,
   signedLine checked (k.partnerOwnATIExcludingShare+k.allocatedExcessTaxableIncome),
   signedLine checked k.partnerOwnATIExcludingShare,net,net,level r.excessForPartners,
   taxLine pass "No entity carry.",level r.excessForPartners,baseLine checked old,baseLine checked now,
   baseLine (checked && !k.disposedOrTransferred) (old-now),taxLine checked "Use excess allocation first.",
   baseLine checked basis,baseLine (checked && k.disposedOrTransferred) restore ++
      taxLine (checked && k.disposedOrTransferred && restore>0) "Increase basis. No deduction for restored amount.",
   level eti,fractionLine pass (ordinary-out) 10,fractionLine pass ordinary 10,fractionLine pass out 10,
   fractionLine pass ordinary 10,taxLine (valid && b.entity== .s) "Entity computation with §163(j)(4)(D) pass-through."]

def computation163j (p : BusinessDebtYear) : List EstimateLine :=
  let x := debtAndATI p
  let a := p.income
  let r := permittedAndCarried p
  let ok := validInterestYear p
  let m := baseLine ok
  let trade := x.activity
  let real := metTest (trade== .real469c7 true)
  let farmer := trade== .farm263AOrCooperative true
  let utility := trade== .listedUtility true
  let rates := fun k => metTest (utility && p.utility==k)
  let regular := signedLine ok x.adjustedTaxableIncome
  let floor := m x.floorExpense
  let vehicle := fun (k : Interest.Vehicle) => metTest (p.vehicle==k)
  let applicable := ok && p.year≥2026
  let modern := baseLine applicable
  [m x.current,m x.businessInterestIncome,metTest (excepted trade),metTest (excepted trade),
   metTest (trade== .employee),real,metTest farmer,metTest utility,
   rates .electricWaterOrSewage,rates .localGasOrSteam,rates .pipelineGasOrSteam,metTest utility,real,metTest farmer,
   metTest (farmer && !p.cooperative199Ad),metTest (farmer && p.cooperative199Ad),taxLine farmer "Irrevocable.",
   regular,regular,signedLine ok a.nonbusinessNet,m a.deductedCurrentInterest ++ m a.interestIncome,
   m a.deductedNOL,m a.deducted199A,m a.depreciationAmortizationDepletion,
   signedLine applicable ((p.foreignInclusions951_951A_78 : Int)-p.related245Aor250Deductions),
   signedLine ok a.otherRegulatoryAdjustments,floor,floor,floor,metTest p.saleOrLeaseInventory,metTest p.vehicleIsCollateral,
   metTest (floorCredit p.vehicle true true 1==1),vehicle .road,vehicle .boat,vehicle .farmEquipment,vehicle (.camper true true),
   modern r.cap.federalAllowed,modern x.current,modern (totalCapitalizable p),modern r.cap.federalAllowed,
   modern (r.basis-p.alreadyCapitalized263g263Af),modern r.deductible,modern r.cap.federalForNextYear,
   modern (totalCapitalizable p),modern p.mustOtherwiseCapitalize,modern p.chosenCapitalizationAfter2025,
   taxLine applicable "Apply capitalization coordination regulations."]

def capitalYear (y : Nat) : BusinessDebtYear :=
  let b := {grossSample 0 with groupHistoryFrom:=y-3,entity:=.c,taxShelter:=true,current:=45000}
  ⟨y,b,⟨20000,45000,0,0,0,0,0,35000,0⟩,20000,5000,7000,32000,0,.other,false,.other,false,false,0⟩

theorem capitalization_prior_to_deduction :
    (permittedAndCarried (capitalYear 2025)).basis=39000 ∧
    (permittedAndCarried (capitalYear 2025)).deductible=30000 ∧
    (permittedAndCarried (capitalYear 2026)).basis=32500 ∧
    (permittedAndCarried (capitalYear 2026)).deductible=0 ∧
    (permittedAndCarried (capitalYear 2026)).cap.federalForNextYear=51500 := by decide

end TaxLaw.IncomeDeductionsLaw
