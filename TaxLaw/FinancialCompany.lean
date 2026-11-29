import TaxLaw.CompanyFloor

namespace TaxLaw.Franchise
open SourceReading Lean

inductive Industry where
  | operating | bank | financing
  deriving DecidableEq

structure Period where
  apparent : Industry
  primarilyLeasesTangibleItems : Bool
  doesBusiness : Bool
  exempt : Bool
  begins : Nat
  inTransition : Bool
  startsTrade : Bool
  endsTrade : Bool
  dissolvedOrWithdrew : Bool
  bankEndedPre1973 : Bool
  cessationAlreadyMeasured : Bool
  rateBps : Nat
  priorBase : Nat
  currentBase : Nat
  cessationBase : Nat
  minimumThen : Nat
  minimumNow : Nat

def industry (p : Period) :=
  if p.apparent == .financing && p.primarilyLeasesTangibleItems then Industry.operating else p.apparent

def taxable (k : Industry) (p : Period) := industry p == k && p.doesBusiness && !p.exempt
def rated (p : Period) (b : Nat) := (b*p.rateBps+5000)/10000

-- Rates under §§23151/23186 supplied for the period they
-- measure. For the transition year, test minimum twice.
def annual (p : Period) :=
  let before := rated p p.priorBase
  let now := rated p p.currentBase
  let minNow := p.minimumNow
  if p.begins ≥ 2000 then
    (if p.inTransition then max p.minimumThen before else 0)+max minNow now
  else if p.startsTrade && p.endsTrade then max minNow now
  else if industry p == .operating && p.startsTrade then minNow
  else max minNow (before+if p.endsTrade then now else 0)

def winding (k : Industry) (p : Period) :=
  industry p == k && p.dissolvedOrWithdrew && !p.exempt &&
    (k != .bank || (p.bankEndedPre1973 && p.begins ≥ 1973))

def dissolution (p : Period) :=
  let add := if p.cessationAlreadyMeasured then 0 else rated p p.cessationBase
  if industry p == .operating then max p.minimumNow add else add

def ordinaryPeriod : Article "CA:23151.1" := ⟨direct
  (fun p => taxable .operating p && !p.inTransition && (p.begins > 1972 || (p.begins == 1972 && p.startsTrade))) annual⟩
def ordinaryEnd : Article "CA:23151.2" := ⟨direct (winding .operating) dissolution⟩
def bank : Article "CA:23181" := ⟨direct
  (fun p => taxable .bank p || winding .bank p)
  (fun p => if winding .bank p then dissolution p else annual p)⟩
def finance : Article "CA:23183" := ⟨direct (taxable .financing) annual⟩
def financialPeriod : Article "CA:23183.1" := ⟨direct
  (fun p => taxable .financing p && !p.inTransition) annual⟩
def financialEnd : Article "CA:23183.2" := ⟨direct (winding .financing) dissolution⟩

theorem no_double_measure (p : Period) (h : p.cessationAlreadyMeasured = true) :
    dissolution p = (if industry p == .operating then p.minimumNow else 0) := by
  simp [dissolution,h]

theorem current_year (p : Period) (y : p.begins = 2025) (n : p.inTransition = false) :
    annual p = max p.minimumNow (rated p p.currentBase) := by simp [annual,y,n]

theorem leasing_exclusion (p : Period) (a : p.apparent = .financing)
    (l : p.primarilyLeasesTangibleItems = true) : industry p = .operating := by
  simp [industry,a,l]

inductive Charge where
  | generalFranchiseAdValorem | specialFranchiseRealty | realProperty
  | localUtilityUser | salesOrUse | stateEnergy | stateEmergencyPhone
  | vehicleRegistration | stateVehicleOrOperation | otherStateCountyOrMunicipal
  deriving DecidableEq

def remains : Charge → Bool
  | .generalFranchiseAdValorem | .otherStateCountyOrMunicipal => false
  | _ => true

def bankSubstitution : Article "CA:23182" := ⟨direct (fun x : Industry × Charge =>
  x.1 == .bank || x.1 == .financing) (fun x => remains x.2)⟩

theorem bank_still_pays : remains .salesOrUse = true ∧ remains .realProperty = true ∧
    remains .otherStateCountyOrMunicipal = false := by decide +kernel

structure Property where
  what : Charge
  otherwiseExempt : Bool
  actualExcludingValueOfIntangibles : Nat

def generalSubstitution : Article "CA:23154" := ⟨direct (fun _ : Property => true)
  (fun x => (x.what == .generalFranchiseAdValorem,
    if x.what == .specialFranchiseRealty && !x.otherwiseExempt then some x.actualExcludingValueOfIntangibles else none,
    "Annual Board assessment under Article XIII §19 may assume necessary intangibles present."))⟩

structure Payment where
  actualClause : String
  properClause : String
  taxInterestPenalty : Nat
  date : Nat

def reassign (p : Payment) := {p with actualClause := p.properClause}

def different (p : Payment) := p.actualClause != p.properClause
def ordinaryFix : Article "CA:23155" := ⟨direct different reassign⟩
def financialFix : Article "CA:23188" := ⟨direct different reassign⟩

theorem keeps_date (p : Payment) : (reassign p).date = p.date ∧
    (reassign p).taxInterestPenalty = p.taxInterestPenalty := ⟨rfl,rfl⟩

def officialReceipt : Article "CA:23187" := ⟨direct (fun requested : Bool => requested) (fun _ =>
  ["County, city or local collector must issue receipt for property tax paid.",
   "Description","valuation","rate","amount","period start","period end"])⟩

end TaxLaw.Franchise
