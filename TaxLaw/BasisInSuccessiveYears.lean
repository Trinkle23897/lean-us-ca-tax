import TaxLaw.OriginOfOwnership
import TaxLaw.BasisChanges

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Disposition
deriving instance Repr, FromJson, ToJson for Disposition.Wear,Recapture2032,Disposition.Change,
  Disposition.DischargeKind,Disposition.Route,Disposition.Discharge,Candidate

inductive AdjustmentSource where
  | other | carry266 | expense173 | mortality | oldPartI | oldPartII | mine616 | crop268
  | replacementHeir
  deriving BEq, Repr, ToJson, FromJson

structure AdjustmentLot where
  event : Disposition.Change
  source : AdjustmentSource := .other
  deriving Repr, ToJson, FromJson

namespace AdjustmentLot
def delta (x : AdjustmentLot) : Option Int :=
  match change x.event with
  | .ordinary n => some n
  | .elected r _ => some (Savings.rounded r.num.toNat r.den)
  | .see614 | .determineExternally => none
def incorporatedAt : String → Nat
  | "75a2" => 19 | "old1034e" => 20 | "811b" => 29 | "1367" => 30
  | "961" => 31 | "50c" => 32 | "1059" => 34 | "1042d" => 35
  | "1043c" | "1045b3" | "1397Bb4" => 36 | "23g" | "137e" => 39
  | "45Ff1" => 41 | "45Ge3" => 42 | "179Bc" => 43 | "179De" => 44
  | "45Le" => 45 | "25Cg" => 46 | "25Df" => 47 | "30Bh4" => 48
  | "30Ce1" => 49 | "30Df1" => 50 | "1400Z-2b2" | "1400Z-2c" => 51 | _ => 0
def amountsAt (x : AdjustmentLot) : List Nat :=
  match x.event with
  | .capital _ false => [1]
  | .capital _ true =>
    match x.source with
    | .carry266 => [1,2,3,5] | .expense173 => [1,2,4,5] | .mortality => [1,6] | _ => [1]
  | .wear w =>
    if w.stamp<19130301 then [11,12,16]
    else if w.exemptHolderOrApplicableOldInsurance then
      [11,(if x.source== .oldPartI then 14 else if x.source== .oldPartII then 15 else 13),16]
    else [7,10]
  | .distribution .. => [17] | .bond .. => [18] | .commodityCredit .. => [21]
  | .mine616Research174or174Ac .. => [if x.source== .mine616 then 22 else 27]
  | .disallowed268or272 .. => [if x.source== .crop268 then 24 else 28]
  | .deducted59e _ => [33] | .substitute .. => [52] | .incorporated k _ => [incorporatedAt k]
  | .heir p => if p.electionByHeir && p.additionalEstateTax>0 then [53,60] else []
  | .auto _ _ tax => if tax>0 then [64,65,67] else []
  | .mineral => [68]

def lines (x : AdjustmentLot) : List EstimateLine :=
  let total := x.delta
  let wear := match x.event with | .wear w => some w | _ => none
  let heir := match x.event with | .heir q => some q | _ => none
  let auto := match x.event with | .auto d u _ => ISO.within d 12 u | _ => false
  let path := x.amountsAt
  let part := heir.any (fun p => p.electionByHeir && p.wholeTaxDifferenceIfPartial.isSome)
  let shown := fun n =>
    let on := n==0 || path.contains n
    signedLine (on && total.isSome) (total.getD 0) ++ missingEstimate (on && total.isNone)
      "Determine the referenced adjustment, mineral status or apportionment."
  let pre := [shown 0,shown 1,shown 2,shown 3,shown 4,shown 5,shown 6,shown 7,knownDollars (wear.map (·.allowed)),
      knownDollars (wear.map (·.benefitedExcludingChapter2))]
  let middle := (List.range 44).map fun i =>
    shown (i+10) ++ taxLine ([23,25,26,37,38,40].contains (i+10)) "Repealed."
  pre ++ middle ++
    [knownDollars (heir.map (·.valueWithoutSpecialUse)),knownDollars (heir.map (·.specialValue)),
     metTest part,signedLine (part && total.isSome) (total.getD 0),
     rateAtRow part ((heir.map (·.additionalEstateTax)).getD 0) ((heir.bind (·.wholeTaxDifferenceIfPartial)).getD 0),
     metTest part,shown 60,metTest (heir.isSome && x.source== .replacementHeir),
     taxLine (path.contains 53) "Irrevocable election.",taxLine (path.contains 53) "Compute interest from the original payment date.",
     shown 64,shown 65,metTest auto,shown 67,shown 68]
end AdjustmentLot

structure DebtAdjustment where
  discharge : Disposition.Discharge
  property : Candidate
  basisAvailableHere : Nat
  takenAtHigherPriority : Nat
  subsection1501Stock : Bool := false
  partnershipInterest : Bool := false
  revocationRequested : Bool := false
  approval : Bool := false
  deriving Repr, ToJson, FromJson

namespace DebtAdjustment
def object (x : DebtAdjustment) :=
  {x.property with inventoryLandEffectiveElection:=x.property.inventoryLandEffectiveElection &&
    !(x.revocationRequested && x.approval)}
def priority (x : DebtAdjustment) := rank x.discharge x.object
def used (x : DebtAdjustment) :=
  if x.priority.isSome then min x.basisAvailableHere (debtLimit x.discharge-x.takenAtHigherPriority) else 0

def lines (x : DebtAdjustment) : List EstimateLine :=
  let d := x.discharge
  let p := x.object
  let eligible := x.priority.isSome
  let elective := d.route== .elective108b5
  let debt := d.kind== .bankruptcy || d.kind== .insolvency
  let real := d.route== .section108c1
  let farm := d.kind== .farm && d.route== .attributes
  let equity := p.eligibleShareWithCorrespondingPartnershipReductionOrConsolidatedSubConsent
  let tier := fun n => baseLine (farm && x.priority==some n) x.used
  let t := metTest
  [t eligible,baseLine true d.allocatedFrom108,t eligible,baseLine eligible x.used,
   baseLine true (debtLimit d),baseLine (debt && !elective) (d.aggregateAfter-d.liabilitiesAfter),
   baseLine debt d.aggregateAfter,baseLine debt d.liabilitiesAfter,t elective,t (elective || real),
   t p.depreciableAndFollowingDeductionWillDrop,t (equity && x.partnershipInterest),t (equity && x.subsection1501Stock),
   t x.subsection1501Stock,t x.subsection1501Stock,t (equity && x.subsection1501Stock),
   t (p.inventoryLandEffectiveElection && !real),t (x.revocationRequested && x.approval),
   t real,t (real && p.real && eligible),t real,
   taxLine (real && eligible && p.special108c2BAndDisposedBeforeNextTaxYear) "Reduce immediately before disposition.",
   t farm,t (farm && p.qualified108g3C),numbers (farm && eligible) (x.priority.getD 0),
   tier 1,tier 2,tier 3,t p.qualified108g3C,t (farm && equity),
   baseLine (d.kind== .bankruptcy && p.exempt522) 0,
   taxLine eligible "Reduction is not a disposition.",t eligible,numbers eligible (if p.real1250 then 1250 else 1245),
   baseLine eligible x.used,taxLine (eligible && p.real1250) "Compute straight-line comparator ignoring this reduction."]
end DebtAdjustment

def consumedDebt : DebtAdjustment :=
  {discharge:=⟨.insolvency,.attributes,55000,67000,42000,55000⟩,
   property:=⟨false,false,false,true,false,false,false,false,true,false⟩,
   basisAvailableHere:=35000,takenAtHigherPriority:=4000}
def lowWear : AdjustmentLot := {event:= .wear ⟨20250826,false,false,none,true,600,300,300,1200,900⟩}
theorem discharged_basis_not_negative (p : DebtAdjustment) :
    p.used≤p.basisAvailableHere ∧ p.used≤debtLimit p.discharge-p.takenAtHigherPriority := by
  unfold DebtAdjustment.used
  split <;> omega

end TaxLaw.IncomeDeductionsLaw
