import TaxLaw.ProductionItems263
import TaxLaw.PassengerLeaseYears
import TaxLaw.AnnualCostRecovery
import TaxLaw.LossOfBusinessUse

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

/-- The §179 and MACRS bases represent full use, before the common
    §280F ceiling. The post-period balance also assumes full use. -/
structure Vehicle280 where
  weight : ExpenseLaw.VehicleWeight
  listing : ExpenseLaw.Listed
  depreciation : Return168
  deductibleUseBP : Nat
  transportation : Bool := true
  substantiallyAllUnrelatedForHire : Bool := false
  entertainmentType : Bool := false
  listedByRegulation : Bool := false
  employeeUse : Bool := false
  employerConvenience : Bool := false
  employmentCondition : Bool := false
  owner416 : Bool := false
  related267 : Bool := false
  leasedToInsider : Bool := false
  providedAsCompensation : Bool := false
  compensationReportedWithTaxWithheldIfRequired : Bool := false
  section179FullUse : Nat := 0
  separateFullUseWorksheet : Option Nat := none
  adjustedFullUseBasisAfterRecovery : Option Nat := none
  stillDepreciable : Bool := true
  lessee : Option RentingPassenger := none
  nonrecognitionReplacement : Bool := false
  multipleOwners : Bool := false
  deriving Repr, ToJson, FromJson

namespace Vehicle280
def car (x : Vehicle280) := ExpenseLaw.isPassenger x.weight
def listed (x : Vehicle280) :=
  x.car || (x.transportation && !x.substantiallyAllUnrelatedForHire) ||
    x.entertainmentType || x.listedByRegulation

def applies (x : Vehicle280) := x.listed && !x.listing.regularDealerLeasingIt
def employee (x : Vehicle280) :=
  !x.employeeUse || (x.employerConvenience && x.employmentCondition)

def ads (x : Vehicle280) :=
  x.applies && (ExpenseLaw.listedLimit x.listing).any (·.mustUseADS)

def year (x : Vehicle280) := x.depreciation.rule.asset.placed.year
def schedule (x : Vehicle280) : Return168 :=
  let d := x.depreciation
  { d with rule := { d.rule with required280F := x.ads || d.rule.required280F },
           basisAfter179 := d.basisAfter179 + if x.ads then x.section179FullUse else 0 }

def limit (x : Vehicle280) : Option Nat :=
  let d := x.schedule
  let bonus := !x.ads && d.extra false+d.extra true>0
  let yrs := if x.year==2025 then ExpenseLaw.RevenueTable false x.weight.truckOrVan bonus
    else if x.year==2026 then [if bonus then 20300 else 12300,19800,11900,7160] else []
  yrs[min d.serviceYear 3]?

def post (x : Vehicle280) : Bool := x.schedule.offset x.schedule.serviceYear≥x.schedule.term false

def eligible (x : Vehicle280) :=
  x.applies && x.car && x.lessee.isNone && x.schedule.valid && x.schedule.rule.asset.kind== .auto &&
    x.deductibleUseBP≤10000 && x.listing.ordinaryTradeBP≤x.deductibleUseBP &&
    (ExpenseLaw.listedLimit x.listing).isSome

def full (x : Vehicle280) : Option Nat :=
  if !x.eligible then none
  else if !x.stillDepreciable || !x.employee || x.schedule.sameYear then some 0
  else if x.post then x.adjustedFullUseBasisAfterRecovery
  else
    let first := if x.depreciation.serviceYear==0 && !x.ads then x.section179FullUse else 0
    some (x.separateFullUseWorksheet.getD (first+x.schedule.total))

def allowed (x : Vehicle280) : Option Nat := do
  let lim ← x.limit
  let amount ← x.full
  return (min amount lim*x.deductibleUseBP+5000)/10000

def lines (x : Vehicle280) : List EstimateLine :=
  let w := x.weight
  let l := x.listing
  let p := ExpenseLaw.qualifyingUse l
  let v := ExpenseLaw.listedLimit l
  let active := x.applies && v.isSome
  let owner := x.applies && x.car && x.lessee.isNone
  let soldDown := active && x.ads && !(ExpenseLaw.failedPreviously l) &&
    l.qualifiedInFirstYear==some true
  let first := l.qualifiedInFirstYear==some true || (l.qualifiedInFirstYear.isNone && p>5000)
  let limitFor := fun i => knownDollars (if owner && min x.schedule.serviceYear 3==i then x.limit else none)
  let late := x.post && owner
  let rent := active && x.lessee.any (fun z => z.totalDaysIncludingOptions≥30)
  let inclusion := if rent && x.car then x.lessee.bind lease280 else none
  let protect := l.aircraft && l.ordinaryTradeBP≥2500
  let owner5 := x.owner416 || x.related267
  let outside := !protect && active
  let deflate := owner && x.year>2018
  let t := metTest
  let useRate := rateAtRow active p 10000
  [knownDollars x.allowed ++ missingEstimate (owner && x.allowed.isNone)
     "Check service year, use shares, MACRS classification and remaining basis.",
   limitFor 0,limitFor 1,limitFor 2,limitFor 3,
   knownDollars (if late then x.allowed else none),knownDollars (if late then x.limit else none),
   baseLine (late && !x.stillDepreciable) 0,taxLine late "Treat post-period allowance under §168.",
   t owner,t owner,rateAtRow owner x.deductibleUseBP 10000,
   taxLine x.ads "ADS required for this and succeeding years.",
   t soldDown,t (active && first),t soldDown,
   baseLine soldDown (l.totalAllowedThroughLastYear-l.priorWouldHaveBeenADS),
   t soldDown,baseLine soldDown l.totalAllowedThroughLastYear,baseLine soldDown l.priorWouldHaveBeenADS,
   t (active && p>5000),t (x.listed && l.regularDealerLeasingIt),
   knownDollars inclusion ++ missingEstimate (rent && inclusion.isNone)
      "Determine inclusion under lease schedules for this property and year.",
   t rent,numbers rent ((x.lessee.map (·.totalDaysIncludingOptions)).getD 0),t rent,
   t active,baseLine (active && x.schedule.serviceYear==0) (if x.ads then 0 else x.section179FullUse),
   rateAtRow (active && x.deductibleUseBP<10000) 100 100,
   taxLine (active && !x.employee) "Exclude this employee use.",t x.employeeUse,
   t x.listed,t x.car,t (x.transportation && !x.car && !x.substantiallyAllUnrelatedForHire),
   t x.entertainmentType,t x.listedByRegulation,t (x.transportation && x.substantiallyAllUnrelatedForHire),
   t x.car,t w.fourWheelsForPublicRoads,t ((if w.truckOrVan then w.grossWeight else w.unloadedGVW)≤6000),
   numbers w.truckOrVan w.grossWeight,
   t (w.directlyUsedBusinessAmbulanceOrHearse || w.directlyUsedForTransportForHire ||
      (w.truckOrVan && w.regulationTruckException)),
   t w.directlyUsedBusinessAmbulanceOrHearse,t w.directlyUsedForTransportForHire,t (w.truckOrVan && w.regulationTruckException),
   useRate,useRate,rateAtRow outside l.restrictedTradeBP 10000,
   t (outside && owner5 && x.leasedToInsider),t (outside && owner5 && x.providedAsCompensation),
   t (outside && !owner5 && x.providedAsCompensation && !x.compensationReportedWithTaxWithheldIfRequired),
   t (active && protect),t active,t x.owner416,t x.related267,
   knownDollars (if deflate then x.limit else none),t deflate,t deflate,numbers deflate (x.year-1),
   numbers deflate 2017,taxLine deflate "Use the published inflation-adjusted automobile schedule.",
   knownDollars (if late then x.adjustedFullUseBasisAfterRecovery else none),
   taxLine (owner && x.multipleOwners) "Compute a single shared ceiling.",
   taxLine (owner && x.nonrecognitionReplacement) "Use the exchanged property's acquisition date.",
   t active]
end Vehicle280

def car463 (bp : Nat) : Vehicle280 :=
  let d := seventhYearMachine 20
  { weight:=ExpenseLaw.rating false, listing:=⟨bp,0,false,false,none,false,0,0⟩,
    depreciation:={d with basisAfter179:=17500,rule:={asset:={kind:= .auto,placed:=⟨2025,5,1⟩}}},
    deductibleUseBP:=bp }

set_option maxRecDepth 18000 in
theorem business_share_and_first_year_auto :
    (car463 4000).allowed=some 700 ∧
    (car463 5000).allowed=some 875 ∧
    (car463 5100).allowed=some 8925 ∧
    ({car463 10000 with depreciation := { (car463 10000).depreciation with
      basisAfter179:=80000 }} : Vehicle280).allowed=some 20200 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
