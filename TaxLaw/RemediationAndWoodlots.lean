import TaxLaw.ConservationAndStartUp
import TaxLaw.RemovalOrAccessCredit
import TaxLaw.TimberAndRestoration
import TaxLaw.DeductionUnder193

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def lines173 (p : MinimumLaw.Circulation) : List EstimateLine :=
  let split := match MinimumLaw.periodical p with
    | some (.treatment _ capital direct) => some (capital,direct)
    | _ => none
  [knownDollars (split.map Prod.snd) ++ knownDollars (split.map Prod.fst),
   fractionLine split.isSome (split.getD (0,0)).2 3]

def lines190 (x : ExpenseLaw.Removal) : List EstimateLine :=
  let v := ExpenseLaw.removeBarrier false x
  let t := metTest
  [knownDollars (v.map (·.insteadOfDepreciation)),t x.timelyElection,t v.isSome,
   t (x.ownedOrLeasedInTrade && x.federalFacilityOrPublicTransport && x.improvesAccessForDisabledOrElderly),
   t x.satisfiesFederalStandards,t x.improvesAccessForDisabledOrElderly,baseLine v.isSome 15000]

def lines193 (x : MinimumLaw.Injection) : List EstimateLine :=
  let v := MinimumLaw.injected x
  let qualified := MinimumLaw.qualifies193 x.method
  let june := match x.method with | .june1979 _ => true | _ => false
  let t := metTest
  [numbers v.isSome (max x.paymentOrAccrualYear x.injectionYear) ++ knownDollars (v.map (·.section193)),
   t (MinimumLaw.allowedHere x),knownDollars (v.map (·.excluded)),baseLine v.isSome x.costOfHydrocarbon,
   t qualified,t (qualified && june),t (qualified && !june),
   baseLine (x.elected263c || x.otherwiseDeductibleInChapter1) 0,t x.elected263c,
   t x.otherwiseDeductibleInChapter1]

structure TreePlanting where
  tract : Improvement.Timber
  siteCost : Nat
  seedlings : Nat
  laborEquipment : Nat
  untaxedCostSharing : Nat
  apportionedToBeneficiaries : Nat := 0
  controlledGroupBP : Nat := 0
  additionalPassThroughLimitUsed : Nat := 0
  lifeTenant : Bool := false
  yearsElapsed : Nat := 0
  deriving Repr, ToJson, FromJson

def trees194 (p : TreePlanting) : List EstimateLine :=
  let total := p.siteCost+p.seedlings+p.laborEquipment-p.untaxedCostSharing
  let basis := total-p.apportionedToBeneficiaries
  let x := {p.tract with netOfUntaxedReimbursements:=basis,
                          allocationUsedByOthers:=max p.additionalPassThroughLimitUsed p.tract.allocationUsedByOthers}
  let immediate := Improvement.forestNow x
  let later := basis-immediate
  let n := p.yearsElapsed
  let months := min 84 (12*n+6)-min 84 (12*n-6)
  let ok := x.qualifiedCommercialTimberUS
  let limit := if x.trust then 0 else if x.marriedSeparate then 5000 else 10000
  let group := p.controlledGroupBP>5000
  let exp := baseLine ok
  [fractionLine (ok && x.amortizationElected) (months*later) 84,
   baseLine (ok && n==0 && x.expensesElected) immediate,exp (limit-x.allocationUsedByOthers),
   baseLine (ok && !x.trust && !x.marriedSeparate) 10000,
   baseLine (ok && !x.trust && x.marriedSeparate) 5000,baseLine (ok && x.trust) 0,
   metTest group,taxLine group "Single group.",exp x.allocationUsedByOthers,
   rateAtRow group p.controlledGroupBP 10000,exp p.additionalPassThroughLimitUsed,
   metTest ok,metTest ok,exp later,exp total,exp p.siteCost,exp p.seedlings,exp p.laborEquipment,
   exp p.untaxedCostSharing,exp (total-basis) ++ exp basis,baseLine (ok && x.expensesElected) immediate,
   taxLine (ok && p.lifeTenant) "Life tenant claims as owner."]

inductive RemediationAgent where
  | neither | listed | designated | petroleum
  deriving Repr, BEq, ToJson, FromJson

structure CleanProperty where
  incurred : California.Date
  capitalAbatement : Nat
  depreciableAcquisitionIncluded : Nat := 0
  equipmentDepreciationAllocated : Nat := 0
  federalElection : Bool := false
  heldForIncomeBusinessOrSale : Bool := false
  actualOrThreatenedRelease : Bool := false
  listedOrProposedNationalPriorities : Bool := false
  stateAgencyStatement : Bool := false
  designationInSixtyDays : Bool := false
  agent : RemediationAgent := .neither
  actionBarred104a3 : Bool := false
  already1245 : Bool := false
  deriving Repr, ToJson, FromJson

def lines198 (x : CleanProperty) : List EstimateLine :=
  let hazard := x.agent != .neither && !x.actionBarred104a3
  let site := x.heldForIncomeBusinessOrSale && x.actualOrThreatenedRelease &&
     !x.listedOrProposedNationalPriorities && x.stateAgencyStatement
  let net := x.capitalAbatement-x.depreciableAcquisitionIncluded+x.equipmentDepreciationAllocated
  let qualifies := hazard && site && x.incurred.valid && x.incurred.stamp>19970805 &&
    x.incurred.year≤2011 && (x.agent != .petroleum || x.incurred.year≥2006)
  let ok := qualifies && x.federalElection
  let t := metTest
  [baseLine ok net,t qualifies,baseLine qualifies net,baseLine qualifies x.capitalAbatement,t (site && hazard),
   baseLine qualifies x.equipmentDepreciationAllocated,t site,t site,t x.heldForIncomeBusinessOrSale,
   t x.actualOrThreatenedRelease,t x.listedOrProposedNationalPriorities,t x.stateAgencyStatement,
   taxLine site (if x.designationInSixtyDays then "State designated agency." else "EPA designation."),
   t hazard,t hazard,t (x.agent== .listed),t (x.agent== .designated),t (x.agent== .petroleum),t x.actionBarred104a3,
   t ok,baseLine ok net,taxLine (ok && !x.already1245) "Treat as §1245 property.",
   taxLine ok "Disapply §§280B and 468.",taxLine ok "Use implementing regulations.",
   t (x.incurred.year>2011)]

def seedlingsExample : TreePlanting :=
  {tract:=ExpenseLaw.woodlot true,siteCost:=7500,seedlings:=12500,laborEquipment:=5800,untaxedCostSharing:=1800}

def remediationExample : CleanProperty :=
  {incurred:=⟨2011,12,31⟩,capitalAbatement:=35000,federalElection:=true,
   heldForIncomeBusinessOrSale:=true,actualOrThreatenedRelease:=true,stateAgencyStatement:=true,agent:= .listed}

end TaxLaw.IncomeDeductionsLaw
