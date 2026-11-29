import TaxLaw.ExemptDealings
import TaxLaw.TrustIncome

namespace TaxLaw.TaxExempt
open SourceReading Lean

inductive Operation where
  | ordinary (relatedBeyondUseOfProceeds : Bool)
  | uncompensated | giftedMerchandise | convenienceEligible | qualifyingBingo
  | qualifyingPoleRental | qualifiedSponsor
  deriving DecidableEq, Repr, ToJson, FromJson

def standaloneUnrelated (ca : Bool) : Operation → Bool
  | .ordinary relatedFunction => !relatedFunction
  | .qualifyingPoleRental => ca
  | _ => false

structure Business where
  kind : Operation
  regular : Bool
  gross : Nat
  connected : Nat
  deriving Repr, ToJson, FromJson
def businessGross (ca trust513b : Bool) (x : Business) :=
  if x.regular && (trust513b || standaloneUnrelated ca x.kind) then x.gross else 0

def unconnected : Article "US:513" :=
  ⟨direct (fun _ => true) (fun q : Bool × Business => businessGross false q.1 q.2)⟩

structure Rent where
  total : Nat
  personalPart : Nat
  contingentOnNetOrServicesNotCustomary : Bool
  betweenExemptChurchesForExemptProperty : Bool
  deriving Repr, ToJson, FromJson
def rentIncluded (ca : Bool) (q : Rent) :=
  if ca && q.betweenExemptChurchesForExemptProperty then 0
  else if q.contingentOnNetOrServicesNotCustomary || 2*q.personalPart > q.total then q.total
  else if 10*q.personalPart ≤ q.total then 0 else q.personalPart
def churchRental : Article "CA:23741" :=
  ⟨direct Rent.betweenExemptChurchesForExemptProperty (rentIncluded true)⟩
theorem lease_boundaries (q : Rent)
    (h : !q.contingentOnNetOrServicesNotCustomary) :
    (10*q.personalPart ≤ q.total → rentIncluded false q = 0) ∧
    (10*q.personalPart > q.total → 2*q.personalPart ≤ q.total →
      rentIncluded false q = q.personalPart) ∧
    (2*q.personalPart > q.total → rentIncluded false q = q.total) := by
  simp_all [rentIncluded]; grind

structure Financed where
  relatedUseBP : Nat
  averageAcquisitionDebt : Nat
  highest12MonthsDisposalDebt : Option Nat
  averageBasis : Nat
  other514Exception : Bool
  solelyParticipationInterest69980 : Bool
  previouslyExcludedGrossUnrelatedShare : Nat
  matchingExpensesStraightLine : Nat
  deriving Repr, ToJson, FromJson

structure Bucket where
  gross : Nat
  costs : Nat
  deriving Repr, ToJson, DecidableEq

def debtNumerator (ca : Bool) (x : Financed) :=
  if x.other514Exception || x.relatedUseBP ≥ 8500 ||
      (ca && x.solelyParticipationInterest69980) then 0
  else min x.averageBasis (x.highest12MonthsDisposalDebt.getD x.averageAcquisitionDebt)
def financedBucket (ca : Bool) (x : Financed) : Bucket :=
  let rate := DRD.ratio (debtNumerator ca x) x.averageBasis
  ⟨rate x.previouslyExcludedGrossUnrelatedShare,rate x.matchingExpensesStraightLine⟩
def validDebt (x : Financed) := x.averageBasis > 0 && x.relatedUseBP ≤ 10000
def debtFinanced : Article "US:514" := ⟨direct validDebt (financedBucket false)⟩
def debtException : Article "CA:23735" := ⟨direct validDebt (financedBucket true)⟩

theorem debt_proportion (ca : Bool) (z : Financed) :
    debtNumerator ca z ≤ z.averageBasis ∧
    (z.relatedUseBP ≥ 8500 → debtNumerator ca z = 0) := by
  simp [debtNumerator]; grind

inductive Earnings where
  | trade (x : Business)
  | rent (x : Rent) (allocatedTaxableExpense : Nat)
  | financed (x : Financed)
  deriving Repr, FromJson, ToJson

def usableEarnings (trust special : Bool) : Earnings → Bool
  | .trade p => !special || p.kind == .ordinary true || p.kind == .ordinary false
  | .rent p _ => p.personalPart ≤ p.total
  | .financed x => validDebt x && (!trust || x.highest12MonthsDisposalDebt.isNone)
def included (ca trust513b : Bool) : Earnings → Bucket
  | .trade x => ⟨businessGross ca trust513b x,
    if x.regular && (trust513b || standaloneUnrelated ca x.kind) then x.connected else 0⟩
  | .rent x cost => let g := rentIncluded ca x; ⟨g,if g > 0 then cost else 0⟩
  | .financed x => financedBucket ca x

def ring (xs : List Bucket) := (xs.map (fun m => m.gross - m.costs)).sum
def taxableOf (xs : List Bucket) := ring xs - 1000

theorem separate_business_loss (xs : List Bucket) (loss : Bucket) (h : loss.gross ≤ loss.costs) :
    taxableOf (loss :: xs) = taxableOf xs := by
  have hr : ring (loss :: xs) = ring xs := by simp [ring,Nat.sub_eq_zero_of_le h]
  exact congrArg (fun a : Nat => a - 1000) hr
def separateBusinesses : Article "US:512" := ⟨direct (fun _ => true) taxableOf⟩
def exemptUnrelated : Article "CA:23732" := ⟨separateBusinesses.rule⟩

def ordinary (ca trust : Bool) (base : Nat) : Nat :=
  if trust then
    if ca then (California.schedule (California.bands .single) base).toNat
    else TrustIncome.regular false base 0
  else DRD.ratio (if ca then 884 else 2100) 10000 base
def unrelatedUS : Article "US:511" :=
  ⟨direct (fun _ => true) (fun q : Bool × Nat => ordinary false q.1 q.2)⟩
def unrelatedState : Article "CA:23731" :=
  ⟨direct (fun _ => true) (fun q : Bool × Nat => ordinary true q.1 q.2)⟩
def restrictedFTC (tax allowedUnder901OnUnrelated : Nat) := min tax allowedUnder901OnUnrelated
def foreignOffset : Article "US:515" :=
  ⟨direct (fun _ => true) (fun q : Nat × Nat => restrictedFTC q.1 q.2)⟩

structure ExemptReturn where
  ordinaryTrust : Bool
  trustTest513b : Bool
  distinctBusinesses : List Earnings
  credit901ApprovedForUBIT : Nat
  calendarDomesticFullCAOnlyWithSameBasisNoOtherTaxes : Bool
  codesExclusionsExpenseAllocationsAndNoSpecialRulesConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure IncomeTax where
  gross : Nat
  lines : List Bucket
  taxable : Nat
  net : Nat
  form109Or990T : Option Bool
  deriving Repr, ToJson, DecidableEq
def exemptBill (ca : Bool) (x : ExemptReturn) : IncomeTax :=
  let trades := x.distinctBusinesses.map (included ca x.trustTest513b)
  let gross := (trades.map Bucket.gross).sum
  let base := taxableOf trades
  let before := ordinary ca x.ordinaryTrust base
  let paid := if ca then before else before - restrictedFTC before x.credit901ApprovedForUBIT
  ⟨gross,trades,base,paid,if ca then needs109 gross else some (gross ≥ 1000)⟩
structure ExemptBill where
  federal : IncomeTax
  california : IncomeTax
  bothRegular : Nat
  deriving Repr, ToJson, DecidableEq

def bill (x : ExemptReturn) : Except String ExemptBill := do
  if !x.calendarDomesticFullCAOnlyWithSameBasisNoOtherTaxes ||
      !x.codesExclusionsExpenseAllocationsAndNoSpecialRulesConfirmed ||
      (x.trustTest513b && !x.ordinaryTrust) ||
      !x.distinctBusinesses.all (usableEarnings x.ordinaryTrust x.trustTest513b) then
    throw "One separately computed §512(a)(6) trade per entry. Exclude AMT, capital-rate items, mixed assets, carryovers, control arrangements, extra local units and special §512(a)(3) entities."
  let f := exemptBill false x
  let s := exemptBill true x
  return ⟨f,s,f.net+s.net⟩

def shop (sales : Nat) (donated := false) : ExemptReturn :=
  ⟨false,false,[.trade ⟨if donated then .giftedMerchandise else .ordinary false,true,sales,100⟩],0,true,true⟩
def debtCase (relatedBP : Nat) (trust := false) : ExemptReturn :=
  let z : Financed := ⟨relatedBP,300000,none,750000,false,false,65000,12000⟩
  ⟨trust,false,[.trade ⟨.ordinary false,true,7000,13000⟩,.financed z],0,true,true⟩
def mixed (part : Nat) : ExemptReturn :=
  ⟨false,false,[.rent ⟨50000,part,false,false⟩ 0],0,true,true⟩
theorem distinct_thresholds :
    (exemptBill true (shop 1000)).form109Or990T = none ∧
    (exemptBill false (shop 1000)).form109Or990T = some true ∧
    (exemptBill true (shop 1001)).net = 0 ∧
    (exemptBill true (debtCase 8499)).taxable = 20200 ∧
    (exemptBill true (debtCase 8500)).taxable = 0 := by decide +kernel
end TaxLaw.TaxExempt
