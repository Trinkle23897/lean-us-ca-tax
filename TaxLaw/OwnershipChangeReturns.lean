import TaxLaw.CorporationOwnershipLimit
import TaxLaw.SuccessorOperatingReturn
import TaxLaw.ChangedOwnership

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure SubjectLoss where
  available : Nat
  recognized : Recognitions
  electedIncomeBefore : Option Nat := none
  deriving Repr, ToJson, FromJson
structure CompanyAfterShift where
  shift : CompanyChange
  firm : Corp.Corporation2025
  lossYear : Nat
  federal : SubjectLoss
  state : SubjectLoss
  stateAMT : SubjectLoss
  -- Includes regulatory income allocation, independent limits,
  -- the loss vintage and any court interest recomputation. Excludes
  -- other carryovers, current losses and separately allocated items.
  singleChangeAndScopeVerified : Bool
  deriving Repr, ToJson, FromJson

def availableAfterShift (c : CompanyChange) (book : SubjectLoss) (ca : Bool)
    (income independent : Nat) : Option Reorg.Offset := do
  let y := EnterpriseLaw.calendar25
  let gain := builtInIncrease book.recognized (stockDate c) y false
  guard (!book.recognized.election338Connected && unrealizedLoss book.recognized.position == 0 &&
    book.recognized.priorGains == 0 && gain ≤ income)
  let facts : LossLimitFacts :=
    {company := c,measured := y,recognition := book.recognized,
     incomeForAllocation := income-gain,priorOperatingLoss := book.available,
     closingElection := book.electedIncomeBefore.map (fun n => ⟨n,0⟩),
     attributesRegulatoryAdjustmentsAndCourtInterestRecomputationConfirmed := true}
  guard (appliedRestriction facts ca).isSome
  return Reorg.offset (measuredLimitation facts) ca book.available income independent

structure AfterShiftReturn where
  aggregateIncreaseMillionths : Nat
  rateBasisPoints : Nat
  federal : Reorg.Offset
  state : Reorg.Offset
  stateAMT : Reorg.Offset
  combined : CompanyTaxes
  deriving Repr, ToJson, DecidableEq
def returnAfterShift (x : CompanyAfterShift) : Option AfterShiftReturn := do
  let c := x.shift
  let f := x.firm
  guard (x.singleChangeAndScopeVerified && singleLossBase f && c.owners.window.previousChange.isNone &&
    2008 ≤ x.lossYear && x.lossYear < 2025 &&
    f.state.priorMinimumCredit == 0 &&
    (x.federal.available+x.state.available+x.stateAMT.available == 0 ||
      c.owners.window.firstLossOrCreditYearStart.any (fun d => d.year ≤ x.lossYear)) &&
    x.state.electedIncomeBefore.isSome == x.stateAMT.electedIncomeBefore.isSome)
  let gross ← (Corp.calculate f).toOption
  guard (!gross.protectedTrade && gross.classification != .exempt)
  let income := gross.caBeforeLoss.toNat
  let limit := if gross.caNOLSuspended then 0 else income
  let state ← availableAfterShift c x.state true income limit
  let alternative ← availableAfterShift c x.stateAMT true income (min limit ((9*income+5)/10))
  let withState := {f with state := {f.state with ordinaryNOL := state.usable,eligibleAMTNOL := alternative.usable}}
  let first ← (Corp.calculate withState).toOption
  let base := first.federal.beforeLoss.toNat
  let federal ← availableAfterShift c x.federal false base (if x.lossYear < 2018 then base else Corp.eighty base)
  let final ← (Corp.calculate {withState with us := {f.us with losses := [⟨x.lossYear,federal.usable⟩]}}).toOption
  guard (final.federal.loss.old+final.federal.loss.recent == federal.usable &&
    final.california.taxable.toNat+state.usable == income && final.california.amti.toNat+alternative.usable == income)
  return ⟨Reorg.increases (shiftsAtTest c.owners),Reorg.exemptRate (stockDate c).month,
    federal,state,alternative,companyTaxLines final⟩

def ownershipBothRule (k : String) (x : CompanyAfterShift) : Option (Resolution AfterShiftReturn) :=
  if ["US:382","24459"].contains k then (returnAfterShift x).map fun r => .onlyWhen true r r else none
theorem ownershipBoth_cases (k : String) (q : CompanyAfterShift) (r : AfterShiftReturn) :
    resolve (ownershipBothRule k) q = some r ↔ permits (ownershipBothRule k) q r :=
  prescribed_effect _ _ _

def companyWithCarry (shift : CompanyChange) : CompanyAfterShift :=
  let n := SubjectLoss.mk 300000 {methodAndNonrecognitionAdjustmentsVerified := true} none
  ⟨shift,{Cases.company with operatingProfit := 365000},2017,n,n,n,true⟩
def allowancesAfterShift (x : CompanyAfterShift) :=
  (returnAfterShift x).map fun r => (r.federal.usable,r.state.usable,r.combined.totalTax)
theorem rescue_changes_tax_in_one_system :
    allowancesAfterShift (companyWithCarry (changeCompany 500000)) = some (300000,300000,18189) ∧
    allowancesAfterShift (companyWithCarry (changeCompany 500001)) = some (242270,247424,33985) ∧
    allowancesAfterShift (companyWithCarry treasuryReorganization) = some (300000,247424,21861) :=
  by decide +kernel

def booksClosedAfterShift (before : Nat) : CompanyAfterShift :=
  let x := companyWithCarry (changeCompany 500001)
  let n := {x.federal with electedIncomeBefore := some before}
  {x with federal := n,state := n,stateAMT := n}
theorem election_changes_loss_allocation :
    (returnAfterShift (booksClosedAfterShift 0)).map (fun r => r.state.usable) = some 66424 ∧
    (returnAfterShift (booksClosedAfterShift 300000)).map (fun r => r.state.usable) = some 300000 :=
  by decide +kernel
theorem dated_loss_blocks_shortened_history :
    let w := {midyearStockWindow with firstLossOrCreditYearStart := some ⟨2024,1,1⟩}
    let history := {stockChangeExample 500001 with window := w, dates := [⟨2024,1,1⟩,w.day]}
    validHistory history false ∧
      returnAfterShift (companyWithCarry {changeCompany 500001 with owners := history}) = none :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
