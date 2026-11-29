import TaxLaw.PowerProject

namespace TaxLaw.Production
open SourceReading Lean
open California (Date)

inductive Component where
  | photoCell | wafer | silicon | backsheet | solarModule | torqueTube | fastener
  | blade | nacelle | tower | fixed | floating | vessel
  | central | utility | commercial | residential | microOrDistributed
  | electrode | mineral | cokingCoal
  | cell | moduleWith | moduleWithout
  deriving Repr, DecidableEq, FromJson, ToJson

/-- Rate in ten-thousandths of a dollar per statutory unit. Vessels
    use dollars sold, electrode/minerals dollars of qualified costs. -/
def unitRate : Component → Nat
  | .photoCell => 400 | .wafer => 120000 | .silicon => 30000
  | .backsheet => 4000 | .solarModule => 700 | .torqueTube => 8700 | .fastener => 22800
  | .blade | .fixed => 200 | .nacelle => 500 | .tower => 300 | .floating => 400
  | .electrode | .mineral | .vessel => 1000 | .cokingCoal => 250
  | .central => 25 | .utility => 150 | .commercial => 200 | .residential => 650
  | .microOrDistributed => 1100
  | .cell => 350000 | .moduleWith => 100000 | .moduleWithout => 450000

structure Part where
  kind : Component
  thousandthsOfApplicableUnit : Nat
  batteryMaximumDischargeW : Nat
  soldYear : Nat
  producedYear : Nat
  taxableYearBegan : Date
  eligibleDomesticProducerSaleAndEntity : Bool
  facilityBasisIn48CAfter2022Enactment : Bool
  deriving Repr, ToJson, FromJson

def phasedRate (q : Part) : Nat :=
  let normal := 100-25*(q.soldYear-2029)
  match q.kind with
  | .mineral => 100-25*(q.producedYear-2030)
  | .cokingCoal => if q.taxableYearBegan.stamp ≤ 20250704 || q.producedYear > 2029 then 0 else 100
  | .fixed | .floating | .vessel | .blade | .nacelle | .tower =>
    if 2027 < q.producedYear && 2027 < q.soldYear then 0 else normal
  | _ => normal

def partCount (x : Part) :=
  match x.kind with
  | .cell | .moduleWith | .moduleWithout =>
    min x.thousandthsOfApplicableUnit (100*x.batteryMaximumDischargeW)
  | _ => x.thousandthsOfApplicableUnit
def componentAmount (p : Part) :=
  if !p.eligibleDomesticProducerSaleAndEntity || p.facilityBasisIn48CAfter2022Enactment then 0
  else DRD.ratio (phasedRate p*unitRate p.kind) 1000000000 (partCount p)

def components : Article "US:45X" :=
  ⟨direct (fun p => p.taxableYearBegan.valid && 2022 < p.producedYear &&
      p.producedYear ≤ p.soldYear) componentAmount⟩
theorem overlapping_property (p : Part) :
    componentAmount {p with facilityBasisIn48CAfter2022Enactment := true} = 0 := by
  simp [componentAmount]

inductive CoalAward where
  | integrated | other | additional
def fossilRate : CoalAward → Nat
  | .integrated => 20
  | .other => 15
  | .additional => 30

structure Certificate where
  acceptedEligibleCertifiedAndNoOverlap : Bool
  investment : Nat
  authorizedInvestment : Nat
  evidenceWithinTwoYears : Bool
  serviceWithinMonths : Nat
  noticeWithinTwoYears : Bool

def plantTotal (p : Certificate) (pct : Nat) :=
  DRD.ratio pct 100 (min p.investment p.authorizedInvestment)
def eligibleProject (p : Certificate) (years : Nat) :=
  p.acceptedEligibleCertifiedAndNoOverlap && p.evidenceWithinTwoYears && p.serviceWithinMonths ≤ 12*years

def advancedCoal : Article "US:48A" :=
  ⟨direct (fun s : Certificate × CoalAward => eligibleProject s.1 5)
    (fun s => plantTotal s.1 (fossilRate s.2))⟩

def approvedGas : Article "US:48B" :=
  ⟨direct (fun s : Certificate × Bool => s.1.acceptedEligibleCertifiedAndNoOverlap &&
      s.1.authorizedInvestment ≤ 650000000)
    (fun s => plantTotal s.1 (if s.2 then 30 else 20))⟩

def advancedFactory : Article "US:48C" :=
  ⟨direct (fun q : Certificate × Bool × Bool =>
      if q.2.1 then eligibleProject q.1 2 && q.1.noticeWithinTwoYears
      else eligibleProject q.1 3)
    (fun q => plantTotal q.1 (if !q.2.1 || q.2.2 then 30 else 6))⟩

structure Semi where
  placed : Date
  startedConstruction : Date
  basisExcludingPriorCostsAndOffices : Nat
  eligibleTaxpayerAndPropertyNoApplicableTransaction : Bool
def chipRate (date : Date) := if date.stamp ≤ 20251231 then 25 else 35
def validChip (q : Semi) :=
  q.placed.valid && q.startedConstruction.valid && q.placed.stamp ≥ 20230101 &&
    q.startedConstruction.stamp ≤ min q.placed.stamp 20261231 &&
    q.eligibleTaxpayerAndPropertyNoApplicableTransaction
def semiconductorFacility : Article "US:48D" :=
  ⟨direct validChip (fun q => DRD.ratio (chipRate q.placed) 100 q.basisExcludingPriorCostsAndOffices)⟩

theorem next_day :
    chipRate ⟨2025,12,31⟩ = 25 ∧ chipRate ⟨2026,1,1⟩ = 35 := by decide +kernel

end TaxLaw.Production
