import TaxLaw.DomesticCreditOffsets

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ExpenseLaw (Inquiry QualifiedCost qualifiedInquiry expense41)

/-- Services and employee-wide test for the same jurisdiction. Wages
    allocated to one component net of §51. Enter research, direct
    supervision and direct support as mutually exclusive amounts. -/
structure LabWorker where
  pay3401OrEarned401 : Nat
  already51 : Nat
  conducting : Nat
  directOversightAndSupport : Nat
  annualWages : Nat
  annualQualifiedServices : Nat
  deriving Repr, ToJson, FromJson

def netLabPay (w : LabWorker) := w.pay3401OrEarned401-w.already51
def qualifiedServices (w : LabWorker) := w.conducting + w.directOversightAndSupport
def paidLabWorker (w : LabWorker) :=
  w.already51 ≤ w.pay3401OrEarned401 && qualifiedServices w ≤ netLabPay w &&
  qualifiedServices w ≤ w.annualQualifiedServices && w.annualQualifiedServices ≤ w.annualWages &&
  netLabPay w - qualifiedServices w ≤ w.annualWages - w.annualQualifiedServices
def substantiallyAllWorker (w : LabWorker) :=
  w.annualWages > 0 && 5*w.annualQualifiedServices ≥ 4*w.annualWages
def labWages (w : LabWorker) :=
  if substantiallyAllWorker w then netLabPay w else qualifiedServices w

/-- 318 attribution. Headcounts are §220(c)(4)-adjusted annual averages,
    rounded up. A missing value represents absence for part of the year. -/
structure SmallEnergyVendor where
  previousYear : Option Nat
  secondPreviousYear : Option Nat
  largestOwnershipBps : Nat
  deriving Repr, ToJson, FromJson

def eligibleVendor (v : SmallEnergyVendor) :=
  v.largestOwnershipBps < 5000 &&
  (v.previousYear.any (· ≤ 500) || v.secondPreviousYear.any (· ≤ 500))

structure LabProvider where
  exemptScientific501c3or6NonFoundation : Bool := false
  clientsUnrelated52 : Nat := 0
  energyResearch : Bool := false
  higherEducation3304 : Bool := false
  federalLab : Bool := false
  small : Option SmallEnergyVendor := none
  deriving Repr, ToJson, FromJson

def nonprofitLab (p : LabProvider) :=
  p.exemptScientific501c3or6NonFoundation && 2 ≤ p.clientsUnrelated52
def approvedEnergy (p : LabProvider) :=
  p.energyResearch && (p.higherEducation3304 || p.federalLab || p.small.any eligibleVendor)

/-- Calendar year in which the organization's tax year begins.
    Enter contributions of all positive payers after §52 consolidation. -/
structure EnergyFund where
  primarilyEnergyExempt501c3 : Bool
  primarilyEnergyInPublicInterest : Bool
  privateFoundation : Bool
  unrelatedPayersAfter52 : List Nat
  totalReceived : Nat
  deriving Repr, ToJson, FromJson

def energySupported (f : EnergyFund) :=
  (f.primarilyEnergyExempt501c3 || f.primarilyEnergyInPublicInterest) && !f.privateFoundation &&
  f.unrelatedPayersAfter52.length ≥ 5 && f.totalReceived > 0 &&
  f.unrelatedPayersAfter52.all (fun k => k > 0 && 2*k ≤ f.totalReceived)

inductive ComponentUse where | saleLeaseLicense | taxpayerBusiness | neither
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One component or process, one location, one payee. Supply separate
    state rows when wage allocation or substantive eligibility differs.
    Exclude current §45C claims. Contracts must be on behalf of the
    taxpayer, at its financial risk, and performed this period. -/
structure LabItem where
  purpose : ComponentUse
  inquiry : Inquiry
  trade : Bool
  plannedActiveBusinessOfGroup : Bool := false
  workers : List LabWorker := []
  eligibleSupplies : Nat := 0
  exempt6378 : Nat := 0
  computerRent : Nat := 0
  receivedForIdenticalProperty : Nat := 0
  performanceThisYear : Nat := 0
  prepaidFuture : Nat := 0
  qualifiesAsContract : Bool := false
  provider : LabProvider := {}
  fund : Option EnergyFund := none
  deriving Repr, ToJson, FromJson

def componentResearch (q : LabItem) :=
  {q.inquiry with technologicalDiscoveryForNewOrImprovedComponent :=
    (q.purpose != ComponentUse.neither) && q.inquiry.technologicalDiscoveryForNewOrImprovedComponent}

def qualifiesEnergyItem (q : LabItem) :=
  q.trade && q.provider.energyResearch && q.fund.any energySupported &&
  qualifiedInquiry false (componentResearch q)

def energyGrant (q : LabItem) :=
  if qualifiesEnergyItem q then q.performanceThisYear else 0

def labCosts (state : Bool) (q : LabItem) : QualifiedCost :=
  let contract := q.qualifiesAsContract && (state || !qualifiesEnergyItem q)
  ⟨componentResearch q,q.trade,q.plannedActiveBusinessOfGroup,(q.workers.map labWages).sum,
   q.eligibleSupplies,q.exempt6378,q.computerRent-q.receivedForIdenticalProperty,
   if contract then q.performanceThisYear else 0,nonprofitLab q.provider,approvedEnergy q.provider⟩

def validLabItem (q : LabItem) :=
  q.workers.all paidLabWorker && q.exempt6378 ≤ q.eligibleSupplies &&
  q.provider.small.all (fun s => s.largestOwnershipBps ≤ 10000)

def ordinaryCents (state : Bool) (x : LabItem) :=
  (expense41 state (labCosts state x)).getD 0

theorem no_energy_overlap (q : LabItem) :
    energyGrant q > 0 → (labCosts false q).contractedForThisPeriod = 0 := by
  cases h : qualifiesEnergyItem q <;> simp [energyGrant,labCosts,h]

def grantsAtHalf : EnergyFund := ⟨true,false,false,[50,20,10,10,10],100⟩
def grossPayLab (conducted : Nat) : LabWorker := ⟨11000,1000,conducted,0,10000,conducted⟩

theorem lab_qualification_thresholds :
    labWages (grossPayLab 7999) = 7999 ∧ labWages (grossPayLab 8000) = 10000 ∧
    eligibleVendor ⟨some 501,some 500,4999⟩ = true ∧
    eligibleVendor ⟨some 501,none,4999⟩ = false ∧ eligibleVendor ⟨some 500,some 500,5000⟩ = false ∧
    energySupported grantsAtHalf = true ∧
    energySupported {grantsAtHalf with unrelatedPayersAfter52 := [51,19,10,10,10]} = false ∧
    energySupported {grantsAtHalf with unrelatedPayersAfter52 := [50,20,20,10]} = false := by
  decide +kernel

end TaxLaw.BusinessCreditsLaw
