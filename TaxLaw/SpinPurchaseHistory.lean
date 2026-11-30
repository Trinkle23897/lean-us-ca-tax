import TaxLaw.ShareholderReorganization
import TaxLaw.SpinOff

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

structure JointPower where
  voteBP : Nat
  valueBP : Nat
  deriving Repr, FromJson, ToJson, DecidableEq
def powerSize (p : JointPower) := max p.voteBP p.valueBP
def combinedSize (ps : List JointPower) :=
  max (ps.map (·.voteBP)).sum (ps.map (·.valueBP)).sum
inductive SpinRisk where
  | option | shortSale | specialStock | otherDevice
  deriving Repr, FromJson, ToJson, DecidableEq
structure SuspendedPeriod where
  reason : SpinRisk
  first : Date
  last : Date
  deriving Repr, FromJson, ToJson

-- Inclusive periods of substantially diminished risk. Sort first;
-- end points already counted move the cursor past overlapping days.
def insertSuspension (a : SuspendedPeriod) : List SuspendedPeriod → List SuspendedPeriod
  | [] => [a]
  | p :: ps =>
    if a.first.stamp ≤ p.first.stamp then a :: p :: ps else p :: insertSuspension a ps
def elapsedBlocked (buy recordDate : Date) (periods : List SuspendedPeriod) : Nat :=
  let spans := periods.foldr insertSuspension []
  (spans.foldl (fun (acc : Nat × Nat) p =>
    let last := min (civilDay recordDate) (civilDay p.last)
    let first := max acc.1 (civilDay p.first)
    (max acc.1 (last+1),acc.2+(last+1-first))) (civilDay buy+1,0)).2
def insideFive (d bought : Date) :=
  (anniversaryBefore d 5).stamp < bought.stamp && bought.stamp ≤ d.stamp
inductive PurchaseMethod where
  | newCost | inherited1014 | carryEarlier (purchaseDate : Option Date)
  | cash351 | marketable351 | transferorDebt351 | otherNonrecognition | regulatoryPurchase
  deriving Repr, FromJson, ToJson, DecidableEq
inductive TraceToControl where
  | direct | onDistributorShares | onDistributorSecurities
  deriving Repr, FromJson, ToJson, DecidableEq
structure PurchasedBlock where
  size : JointPower
  acquired : Date
  method : PurchaseMethod
  trace : TraceToControl := .direct
  throughCorporationValueBP : Option Nat := none
  entityInterestPurchase : Option Date := none
  diminishedRisk : List SuspendedPeriod := []
  removedByRegulation : Bool := false
  deriving Repr, FromJson, ToJson
def priorCost (b : PurchasedBlock) : Option Date :=
  match b.method with
  | .inherited1014 | .otherNonrecognition => none
  | .carryEarlier previous => previous
  | _ => some b.acquired
def purchaseDate355 (b : PurchasedBlock) : Option Date :=
  if b.removedByRegulation || b.throughCorporationValueBP.any (· < 1000) then none else
    match priorCost b, b.entityInterestPurchase with
    | none,t | t,none => t
    | some a,some c => some (if a.stamp > c.stamp then a else c)
def countedPurchase (d : Date) (b : PurchasedBlock) :=
  (purchaseDate355 b).any (fun buy => 19901010 ≤ buy.stamp && buy.stamp ≤ d.stamp &&
    civilDay (anniversaryBefore d 5) < civilDay buy+elapsedBlocked buy d b.diminishedRisk)
def validBlock (d : Date) (b : PurchasedBlock) :=
  b.acquired.valid && b.acquired.stamp ≤ d.stamp &&
    (priorCost b).all (fun t => t.valid && t.stamp ≤ b.acquired.stamp) &&
    b.entityInterestPurchase.all (fun t => t.valid && t.stamp ≤ d.stamp) &&
    b.throughCorporationValueBP.all (· ≤ 10000) &&
    b.diminishedRisk.all (fun h => h.first.valid && h.last.valid && h.first.stamp ≤ h.last.stamp)

-- One record per distinct §355(d)(7) person and issuer. Ownership
-- has already been attributed and duplicate share holdings removed.
-- For mixed-consideration §351 purchases split the block by source.
structure StockCluster where
  distributor : Bool
  relatedPersonsCombined : Bool
  actsUnderPlan : Bool
  blocks : List PurchasedBlock
  increasedOwnershipInAnyIssuerOrObtainedPurchasedBasis : Bool
  deriving Repr, FromJson, ToJson
def badOwnership (d : Date) (c : StockCluster) :=
  combinedSize ((c.blocks.filter (countedPurchase d)).map (·.size))
def validCluster (d : Date) (c : StockCluster) :=
  combinedSize (c.blocks.map (·.size)) ≤ 10000 && c.blocks.all (validBlock d) &&
    (!c.distributor || c.blocks.all (fun b => b.trace == .direct))
def highestBadOwnership (d : Date) (clusters : List StockCluster) :=
  let harms := clusters.filter (·.increasedOwnershipInAnyIssuerOrObtainedPurchasedBasis)
  (harms.map (badOwnership d)).foldl max 0

def spinDay : Date := ⟨2025,6,1⟩
def fiveYearBlock : PurchasedBlock :=
  {size := ⟨0,5000⟩, acquired := ⟨2020,6,1⟩,method := .marketable351,trace := .onDistributorShares}
def overlappingSpinRisk : List SuspendedPeriod :=
  [⟨.shortSale,⟨2025,5,29⟩,⟨2025,5,31⟩⟩,⟨.option,⟨2025,5,28⟩,⟨2025,5,30⟩⟩]
theorem risk_extends_window :
    elapsedBlocked fiveYearBlock.acquired spinDay overlappingSpinRisk = 4 ∧
    ¬countedPurchase spinDay fiveYearBlock ∧
    countedPurchase spinDay {fiveYearBlock with diminishedRisk := overlappingSpinRisk} :=
  by decide +kernel
theorem purchased_entity_date :
    let b := {fiveYearBlock with entityInterestPurchase := some spinDay,throughCorporationValueBP := some 1000}
    countedPurchase spinDay b ∧ ¬countedPurchase spinDay {b with throughCorporationValueBP := some 999} ∧
    purchaseDate355 {b with entityInterestPurchase := some ⟨2019,1,1⟩} = some fiveYearBlock.acquired :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
