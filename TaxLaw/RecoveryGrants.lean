import TaxLaw.Wildfire

namespace TaxLaw.Recovery
open SourceReading Lean

def kincade : Article "CA:17139.2" := ⟨Disaster.coverage false .kincade⟩
def zogg : Article "CA:17139.3" := ⟨Disaster.coverage false .zogg⟩
def kincadeCompany : Article "CA:24309.6" := ⟨Disaster.coverage true .kincade⟩
def zoggCompany : Article "CA:24309.7" := ⟨Disaster.coverage true .zogg⟩

def pge (otherPath : Bool) : Disaster.Settlement :=
  let v := Disaster.wildfire false
  {v with statePayment := {v.statePayment with
    incident := .kincade2019, applicableCounty := "Sonoma", source := .pgeOrSubsidiary,
    inDamagedArea := otherPath}}

set_option maxRecDepth 100000
theorem only_once :
    let d := (pge true).statePayment
    Disaster.routes false d = [.kincade,.general] ∧
    Disaster.excludedCA false d = 30000 ∧ Disaster.routes true d = [] ∧
    (Disaster.includePayment (pge false)).toOption.map (·.owner.california.worldAGI) = some 100000 :=
    by decide +kernel

structure Chiquita where
  taxYear : Nat
  received : Date
  losAngeles20220501ElevatedTemperatureEvent : Bool
  authorizedCompensation : Bool
  government : Bool
  wasteConnectionsAffiliatedInsurerOrAgent : Bool
  amount : Nat

def canyon (x : Chiquita) :=
  x.taxYear ≥ 2024 && x.taxYear < 2029 && x.received.valid && x.received.stamp ≥ 20240301 &&
  x.losAngeles20220501ElevatedTemperatureEvent && x.authorizedCompensation &&
  (x.government || x.wasteConnectionsAffiliatedInsurerOrAgent)

def canyonRule := direct canyon
  (fun x => (x.amount, Disaster.Documentation.prescribedSettlementProofToFTBOnRequest,20291201))
def canyonPersonal : Article "CA:17157.5" := ⟨canyonRule⟩
def canyonFirm : Article "CA:24309.9" := ⟨canyonRule⟩

theorem canyon_dates :
    let p := Chiquita.mk 2024 ⟨2024,3,1⟩ true true false true 8700
    canyon p ∧ !canyon {p with received := ⟨2024,2,29⟩} ∧
    !canyon {p with taxYear := 2029} := by decide +kernel

inductive Purpose
  | shellRemedialAccommodation | optionalRealEstate20140919 | kastTankFarmSettlement | other
  deriving DecidableEq
structure Carousel where
  currentOrFormerOwner : Bool
  currentOrFormerResident : Bool
  orderR420110046 : Bool
  purpose : Purpose
  amount : Nat
  recoveryOfDeductedCosts : Nat

def inCarousel (company : Bool) (x : Carousel) :=
  x.orderR420110046 && (x.currentOrFormerOwner || (!company && x.currentOrFormerResident)) &&
    x.purpose != .other
def carousel (x : Carousel) := x.amount - x.recoveryOfDeductedCosts
def carouselRule (company : Bool) := direct (inCarousel company)
  (fun x => (carousel x,Disaster.Documentation.prescribedSettlementProofToFTBOnRequest,
    (1:Nat))) -- Special window in years for previously barred refund claims.
def shellPersonal : Article "CA:17138.4" := ⟨carouselRule false⟩
def shellBusiness : Article "CA:24308.8" := ⟨carouselRule true⟩

theorem recovery_bar (x : Carousel) (c : x.amount ≤ x.recoveryOfDeductedCosts) :
    carousel x = 0 := Nat.sub_eq_zero_of_le c

def sanBruno : Article "CA:17131.10" :=
  ⟨direct (fun p : Bool × Date => p.1 && p.2.stamp ≥ 20100909) (fun _ => (139:Nat))⟩
def eastPalestine : Article "CA:17131.11" :=
  ⟨direct (fun x : Nat × Nat => x.1 == 118148 && x.2 == 4) (fun _ => false)⟩
def coalPower : Article "CA:17158.4" :=
  ⟨direct (fun x : Nat × Nat => x.1 == 114113 && x.2 == 343) (fun _ => false)⟩

/-- Insurance for extra living expenses owing to damage or denial of
    access to the principal residence. Only expenses above normal. -/
structure Insurance where
  qualifiedUnder123a : Bool
  receipts : Nat
  actual : Nat
  absentLoss : Nat

def living (x : Insurance) := min x.receipts (x.actual-x.absentLoss)
def extraLiving : Article "US:123" := ⟨direct Insurance.qualifiedUnder123a living⟩

theorem no_extra_cost (x : Insurance) (h : x.actual ≤ x.absentLoss) :
    living x = 0 := by unfold living; omega

end TaxLaw.Recovery
