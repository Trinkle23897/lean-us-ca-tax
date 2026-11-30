import TaxLaw.AssistanceProcess

namespace TaxLaw.Postponement
open SourceReading Lean
open California (Date)

def equity40 (value allDebt : Nat) := 0 < value && 5*allDebt ≤ 3*value

theorem forty_percent (v d : Nat) (positive : 0 < v) :
    equity40 v d = true ↔ 5*(v-d) ≥ 2*v := by simp [equity40,positive]; omega

structure Equity where
  fullAssessmentValue : Nat
  valueByController : Option Nat
  allEncumbrances : Nat
  interestAdequatelyProtected : Option Bool
  noReverseMortgage : Bool
  retestedAtApplication : Bool
  deriving Repr, ToJson, FromJson

def sufficient (q : Equity) :=
  q.retestedAtApplication && (equity40 q.fullAssessmentValue q.allEncumbrances ||
    (q.interestAdequatelyProtected == some true &&
     q.valueByController.any (fun n => equity40 n q.allEncumbrances)))

structure Realty where
  ownership : Ownership
  recordedLocallyByTestDate : Bool
  vendorOrReversionWrittenConsentToLienAndDelay : Bool
  controllerProtectsTrust : Bool
  securedBill : Bool
  coowners : List Coowner
  deriving Repr, FromJson, ToJson

def recordTitle (x : Realty) := match x.ownership with
  | .soleOrShared => x.recordedLocallyByTestDate
  | .buyerInPossession | .lifeEstate => x.recordedLocallyByTestDate && x.vendorOrReversionWrittenConsentToLienAndDelay
  | .trust62d => x.recordedLocallyByTestDate && x.controllerProtectsTrust
  | .registeredManufactured => true
  | _ => false

def permittedCoowners (xs : List Coowner) :=
  xs.all (fun c => c.eligibleToPostpone || family c.relationship)

def eligibleRealty (caPrincipal : Bool) (r : Realty) (q : Equity) :=
  caPrincipal && r.securedBill && permittedCoowners r.coowners && recordTitle r && sufficient q

def ordinaryPlace : Article "CA:20583" := ⟨applyAll (fun a : Bool × Realty × Equity =>
  eligibleRealty a.1 a.2.1 a.2.2)⟩

structure Bill where
  countyCurrentIncludingAssessmentsUsers : Nat
  ownCharteredCityCurrent : Nat
  pastDelinquency : Nat
  unitValue : Nat
  combinedValue : Nat
  deriving Repr, FromJson, ToJson

def attributable (t : Bill) :=
  ratio (t.countyCurrentIncludingAssessmentsUsers+t.ownCharteredCityCurrent) t.unitValue t.combinedValue

def currentTax : Article "CA:20584" :=
  ⟨direct (fun t : Bill => t.combinedValue > 0 && t.unitValue ≤ t.combinedValue) attributable⟩

/-- For an indexed year use the certified amount. Keep the
    calculation from both December CPI changes separately. -/
def latestFactor (urban wage : Int) := 10000 + max urban wage

/-- Indexed dollar amounts from the SCO fiscal 2025–26 and 2026–27 PTP packages.
https://sco.ca.gov/ardtax_prop_tax_postponement.html -/
def ceilingDollars (start : Nat) (controllerIndexed : Option Nat) : Option Nat :=
  if start < 2016 then none else if start < 2020 then some 35500
  else if start = 2020 then some 45000 else if start = 2025 then some 55181
  else if start = 2026 then some 57002 else controllerIndexed

def limitTest (start : Nat) (controllerIndexed : Option Nat) (money : Int) :=
  (ceilingDollars start controllerIndexed).map (fun n => decide (money ≤ 100*(n:Int)))

def postponedIncome : Article "CA:20585" :=
  ⟨applyAll (fun a : Nat × Option Nat × Int => limitTest a.1 a.2.1 a.2.2)⟩

theorem fiscal_limit (indexed : Option Nat) (cents : Int) :
    limitTest 2025 indexed cents = some true ↔ cents ≤ 5518100 := by
  simp [limitTest,ceilingDollars]

/-- Pseudonymous indices within one household and fiscal year.
    An irrevocable final designation cannot be replaced. -/
def choose (qualified : List Nat) (previous agreed controller : Option Nat) :=
  let proposed := previous.orElse fun _ =>
    if qualified.eraseDups.length == 1 then qualified.head? else agreed.orElse (fun _ => controller)
  proposed.filter (fun i => qualified.contains i)

theorem irrevocable (ids : List Nat) (prior : Nat) (a b : Option Nat)
    (q : prior ∈ ids) : choose ids (some prior) a b = some prior := by simp [choose,Option.filter,q]

def selectOne : Article "CA:20586" := ⟨applyAll (fun z : List Nat × Option Nat × Option Nat × Option Nat =>
  choose z.1 z.2.1 z.2.2.1 z.2.2.2)⟩

structure Shares where
  building : Dwelling.Cooperative
  paidUpApproved : Bool
  apartmentOrSimilarInCA : Bool
  owned : Nat
  allIncludingTreasury : Nat
  totalYearTax : Nat
  costElectionInForce : Bool
  costReflectingAllocation : Option Nat
  deriving Repr, FromJson, ToJson

def entitled (s : Shares) := Dwelling.tenant s.building s.paidUpApproved &&
  s.owned > 0 && s.owned ≤ s.allIncludingTreasury
def apartment (s : Shares) := s.apartmentOrSimilarInCA && Dwelling.tenantCorporation s.building
def prescribedTax (s : Shares) :=
  Dwelling.shareOf s.owned s.allIncludingTreasury s.totalYearTax s.costElectionInForce s.costReflectingAllocation

def cooperativeOwner : Article "CA:20627" :=
  ⟨applyAll (fun z : Person × Shares => owner .cooperative z.1 && entitled z.2)⟩
def cooperativeUnit : Article "CA:20628" := ⟨applyAll apartment⟩
def cooperativeTax : Article "CA:20629" := ⟨direct entitled prescribedTax⟩

def manufactured (hsc18007 : Bool) (built : Date) :=
  hsc18007 && built.valid && built.stamp ≥ 19760615

def mobileDefinition : Article "CA:20639.2" := ⟨applyAll (fun z : Bool × Date => manufactured z.1 z.2)⟩
def mobileOperation : Article "CA:20639.13" :=
  ⟨direct Date.valid (fun d => decide (d.stamp ≥ 20190701))⟩

structure OccupancyRight where
  possessionOrLandRightCA : Bool
  rightOnExemptLand : Bool
  principalDwellingAffixed : Bool
  directlyLiableOrRequiredDirectPayment : Bool
  validlyRecorded : Bool
  firstStart : Nat
  expiration : Date
  leaseholdCapitalizationNotAlreadyOnBill : Nat
  deriving Repr, ToJson, FromJson

def right (q : OccupancyRight) := q.possessionOrLandRightCA || q.rightOnExemptLand
def validTerm (q : OccupancyRight) :=
  q.validlyRecorded && q.firstStart > 0 && q.expiration.valid &&
    q.expiration.stamp ≥ (Date.mk (q.firstStart-1+45) 12 31).stamp
def liable (q : OccupancyRight) (t : Bill) :=
  if q.directlyLiableOrRequiredDirectPayment then attributable t+q.leaseholdCapitalizationNotAlreadyOnBill else 0

def possessionDefinition : Article "CA:20640.2" := ⟨applyAll (fun z : OccupancyRight × Bill =>
  (right z.1,right z.1 && z.1.principalDwellingAffixed,liable z.1 z.2))⟩
def possessionClaimant : Article "CA:20640.3" := ⟨applyAll (fun z : Person × OccupancyRight =>
  owner .possessory z.1 && right z.2 && validTerm z.2 && z.2.principalDwellingAffixed)⟩

end TaxLaw.Postponement
