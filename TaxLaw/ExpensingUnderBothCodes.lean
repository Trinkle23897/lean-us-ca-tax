import TaxLaw.ExpenseByAssetAndYear

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def amount179 (ok : Bool) (result : Option Capacity179) (field : Capacity179 → Nat) :=
  baseLine (ok && result.isSome) ((result.map field).getD 0)

def state179 (q : Election179) : List EstimateLine :=
  let k := q.item.kind
  let r := usable179 true q
  [baseLine true 25000 ++ amount179 true r (fun v => v.split.current+v.split.prior) ++
      missingEstimate r.isNone "Check California election, period, cost and allocated cap",
   amount179 true r (·.jointCeiling),
   amount179 true r (·.split.carryFromCurrent) ++ amount179 true r (·.split.carryFromPrior),
   taxLine true "Federal revocation provision inapplicable",
   baseLine (k==.offShelfSoftware) 0,
   taxLine true "Omit section 179(e)",
   taxLine true "Disregard section 124 of P.L.114-113",
   baseLine (k==.expansionRealProperty || k==.lodgingExpansion) 0]

-- Subsections (a)–(c), including a bed length only if the configuration
-- and passenger-compartment restrictions are met.
def elected179 (q : Election179) : List EstimateLine :=
  let a := q.item
  let r := usable179 false q
  let amount := amount179 true r
  let mfs := match q.claimant with | .separate _ => true | _ => false
  let v := a.vehicle
  let dim := fun (f : ExpenseLaw.SUV → Bool) => taxLine (v.any f)
  let cap := limits179 false q.year
  let y := cap.getD ⟨0,0,0⟩
  let sedan := v.any ExpenseLaw.suv
  let excepted := fun (s : ExpenseLaw.SUV) => s.integratedClosedDriverAndCargo &&
      s.seatsBehindDriver==0 && s.distanceBodyAheadOfWindshield≤30
  let indexed := cap.isSome && q.year>2025
  [amount (fun n => n.split.current+n.split.prior) ++
     missingEstimate r.isNone "Check period, claimant, cost pool, income and election limits",
   baseLine cap.isSome y.limit,amount (·.jointCeiling),amount (·.split.current),
   amount (·.split.prior),baseLine true q.unexpiredDisallowedUnderLawWhenPlaced,
   amount (fun n => n.incomeCapped-n.split.current),amount (·.incomeCapped),amount (·.split.current),
   [clause True False (.signedDollars q.activeIncomeBefore179)],
   taxLine mfs "Allocate before income test",amount179 mfs r (·.allCosts),amount179 mfs r (·.personalCeiling),
   baseLine (sedan && cap.isSome) (selectable179 false a y),
   taxLine v.isSome "Test statutory SUV limits",taxLine sedan "Sport utility vehicle",
   dim (·.fourRoadWheelsPassengerCapable) "Passenger transport",dim (fun s => !s.subject280F) "Outside 280F",
   dim (fun s => s.grossVehicleWeightRating≤14000) "Upper weight limit",
   dim (fun s => s.seatsBehindDriver>9 || s.qualifyingCargoBedLength≥72 || excepted s) "SUV exclusion",
   dim (fun s => s.seatsBehindDriver>9) "Passenger seating",
   dim (fun s => s.qualifyingCargoBedLength≥72) "Qualifying cargo bed",dim excepted "Integral enclosure",
   baseLine cap.isSome y.vehicle ++ baseLine indexed y.begins,
   baseLine indexed (y.limit-2500000) ++ baseLine indexed (y.begins-4000000) ++
      baseLine cap.isSome (y.vehicle-25000),
   taxLine cap.isSome "Calendar-year index under section 1(f)(3)",
   numbers indexed 2024,numbers cap.isSome 2017,
   baseLine cap.isSome 100 ++ baseLine indexed 10000,
   amount (·.electedTotal),amount179 a.specifiedItemAndPortion r (·.electedItem),
   taxLine a.filedOnReturn "On return",taxLine a.prescribedManner "Prescribed manner",
   taxLine a.validPriorRevocation "Irrevocable withdrawal for this asset"]

def purchaseTerms179 (q : Election179) : List EstimateLine :=
  let a := q.item
  let x := a.purchased
  let basis := purchased179 false a
  let kind := itemIncluded false a
  let real := a.kind==.expansionRealProperty && a.electedReal && real179 a
  let software := a.kind==.offShelfSoftware
  let d := fun (cond : Bool) => baseLine cond basis
  let r := usable179 false q
  let group := match q.claimant with | .corporateMember _ => true | _ => false
  let pass := match q.claimant with | .partnershipOrS _ => true | _ => false
  let acquired := !(x.block267WithFamilyModificationOr707b || x.withinControlledGroup ||
                        x.predecessorOr1014Basis || a.inherited)
  let later := real && a.laterImprovementNonresidential
  let imp := fun (code : ImprovementKind) => d (later && a.improvement==code)
  [baseLine true basis,d kind,d (kind && !software),d software,d kind,d (kind && !real),d real,
   d (acquired && x.activeTrade),d x.exclusion50bOtherThanLodging,
   d acquired,taxLine x.block267WithFamilyModificationOr707b "Disqualified related-party purchase",
   d x.withinControlledGroup,d (x.predecessorOr1014Basis || a.inherited),
   d (x.predecessorOr1014Basis && !a.inherited),d a.inherited,
   baseLine true x.substituteFromOtherProperty,baseLine (q.claimant==.estateOrTrust) 0,
   d (x.noncorporateLessor && !ExpenseLaw.leaseEligible x),d (x.noncorporateLessor && x.madeByLessor),
   d (x.noncorporateLessor && 2*x.leaseTermIncludingOptions<x.classLifeSameUnit &&
            20*x.unreimbursed162OtherThanRent>3*x.firstTwelveMonthsRent),
   amount179 group r (·.jointCeiling),amount179 group r (·.allCosts),amount179 group r (·.personalCeiling),
   taxLine (group || x.withinControlledGroup) "1563(a)(1) uses more than 50 percent",
   taxLine pass "Test both entity and each owner separately",
   amount179 true r (·.electedItem) ++ taxLine (r.any fun c => c.electedItem>0) "Remove elected cost from credit base",
   taxLine a.subsequentLossOfPredominantUse "Recapture deduction benefit under regulations",
   d real,d (real && a.improvement==.qip),d later,imp .roof,imp .hvac,imp .fireAndAlarm,imp .security]

def allExpensing179 (q : Election179) :=
  elected179 q ++ purchaseTerms179 q

end TaxLaw.IncomeDeductionsLaw
