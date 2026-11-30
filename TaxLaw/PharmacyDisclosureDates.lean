import TaxLaw.MarketEntries
import TaxLaw.GroupBenefits

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive ManagerEntity where
  | purchaseGroup | manufacturer | distributor | wholesaler | related | direct | prescribed | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BrokerPayment where
  | referral | consideration | continued | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure FormularyAggregate where
  nativeRankingId : Nat
  brand : Bool
  claims : Nat
  planGross : Nat
  planPrevious : Nat
  patientPaid : Nat
  planRebates : Nat
  managerReceipts : Nat
  contractedPlan : Nat
  pharmacyCompensation : Nat
  deriving Repr, ToJson, FromJson

structure PharmacyCycle where
  scope : HealthPlans.Scope
  first : California.Date
  contractOrRenewal : California.Date
  referenceYear : Nat
  drugs : List FormularyAggregate
  hospitalSpending : Nat := 0
  clinicalSpending : Nat := 0
  otherSpending : Nat := 0
  employerMonthly : Nat := 0
  participantMonthly : Nat := 0
  premiumReduction : Nat := 0
  assignment : ManagerEntity := .direct
  intermediaryPurpose : BrokerPayment := .other
  feesToIntermediary : Nat := 0
  annualEmployees : Nat := 0
  employeesFirstDay : Nat := 0
  annualParticipants : Nat := 0
  affiliatedPharmacyFills : Nat := 0
  singleEmployer : Bool := true
  eligibleOtherSponsor : Bool := false
  noDelayAgreed : Bool := true
  neededDataAgreed : Bool := true
  managerContract : Bool := true
  insured : Bool := false
  annualElection : Bool := false
  quarterlyRequested : Bool := false
  supplierSponsor : Bool := false
  affiliatedPharmacy : Bool := false
  summaryOnlyAndPrivacy : Bool := true
  disclosureRestrictionImpairsStatutoryAccess : Bool := false
  participantRequest : Bool := false
  ownClaim : Bool := false
  deriving Repr, ToJson, FromJson

def qualifyingFirm (x : PharmacyCycle) :=
  x.singleEmployer && x.annualEmployees ≥ 100 && x.employeesFirstDay ≥ 1
def qualifyingGroup (x : PharmacyCycle) :=
  x.eligibleOtherSponsor && x.annualParticipants ≥ 100

def rankedAmounts (xs : List FormularyAggregate) (measure : FormularyAggregate → Int) (limit : Nat) :=
  ((xs.mergeSort (fun a b => measure a ≥ measure b)).take limit).map (·.nativeRankingId)

def expandedDrugs (xs : List FormularyAggregate) : List Nat :=
  let costly := xs.filter (fun d => d.planGross > 10000)
  if costly.length ≥ 50 then costly.map (·.nativeRankingId)
  else rankedAmounts xs (fun d => d.planGross) 50

structure PharmacyStatement where
  disclosureDate9825 : Option California.Date
  brandFrequency : List Nat
  costRank : List Nat
  growthRank : List Nat
  rebateRank : List Nat
  managementInForce : Bool
  prohibitedContract : Bool
  monthsBetweenReports : Option Nat
  expanded : Bool
  restrictedFormat : Bool
  comparativeDrugs : List Nat
  affiliatedDisclosure : Bool
  gross : Nat
  rebate : Nat
  net : Int
  patientBills : Nat
  benefitManagerReceipts : Nat
  aggregateSpread : Int
  deriving Repr, DecidableEq, ToJson

def pharmacyReports (x : PharmacyCycle) : PharmacyStatement :=
  let trigger := HealthPlans.pbm x.scope x.first x.contractOrRenewal
  let liable := trigger && x.managerContract
  let prohibited := trigger && x.assignment != .other && (!x.noDelayAgreed || !x.neededDataAgreed)
  let expanded := liable && (qualifyingFirm x || qualifyingGroup x) && (!x.insured || x.annualElection)
  let rx := HealthPlans.applies 9825 x.scope && x.referenceYear ≥ 2021
  let gross := (x.drugs.map (·.planGross)).sum
  let rebates := (x.drugs.map (·.planRebates)).sum
  let spending := (x.drugs.map (·.patientPaid)).sum
  let spread := (x.drugs.map (fun d => (d.contractedPlan : Int)-d.pharmacyCompensation)).sum
  ⟨if rx then some ⟨x.referenceYear+1,6,1⟩ else none,
    if rx then rankedAmounts (x.drugs.filter (·.brand)) (fun d => d.claims) 50 else [],
    if rx then rankedAmounts x.drugs (fun d => d.planGross+d.patientPaid) 50 else [],
    if rx then rankedAmounts x.drugs (fun d => (d.planGross : Int)-d.planPrevious) 50 else [],
    if rx then rankedAmounts x.drugs (fun d => d.planRebates) 25 else [],
    liable,prohibited,if liable then some (if x.quarterlyRequested then 3 else 6) else none,
    expanded,liable && x.supplierSponsor,if expanded then expandedDrugs x.drugs else [],
    expanded && x.affiliatedPharmacy,gross,rebates,(gross : Int)-rebates,spending,
    (x.drugs.map (·.managerReceipts)).sum,spread⟩

def pharmacyObligation (x : PharmacyCycle) : Option PharmacyStatement := do
  let ids := x.drugs.map (·.nativeRankingId)
  guard (ids.eraseDups.length == ids.length && x.first.valid && x.contractOrRenewal.valid)
  return pharmacyReports x

def benefitReport (day : Nat) : PharmacyCycle :=
  {scope := HealthPlans.ordinary 1, first := ⟨2028,8,3⟩,contractOrRenewal := ⟨2028,8,day⟩,
    referenceYear := 2028, drugs := [], annualEmployees := 100, employeesFirstDay := 1}
def spendingReference : PharmacyCycle :=
  {scope := HealthPlans.ordinary 50, first := ⟨2025,1,1⟩,contractOrRenewal := ⟨2025,1,1⟩,
    referenceYear := 2025, drugs := [⟨1,true,300,13000,12000,450,800,200,13450,12800⟩]}

theorem extended_pbm_coverage :
    !(pharmacyReports (benefitReport 2)).expanded ∧
    (pharmacyReports (benefitReport 3)).expanded ∧
    !(pharmacyReports {benefitReport 3 with insured := true}).expanded := by decide +kernel

def annualCostSurveyRows (x : PharmacyCycle) : TradeRows :=
  let v := pharmacyReports x
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let rx := v.disclosureDate9825.isSome
  let members := x.annualParticipants

  [[day v.disclosureDate9825],
   [dateIf rx x.first],
   [countIf rx members],
   [checkIf rx "List states"],
   [countIf rx v.brandFrequency.length],
   [countIf rx v.costRank.length],
   [countIf rx v.growthRank.length],
   [val rx (v.gross+v.patientBills+x.hospitalSpending+x.clinicalSpending+x.otherSpending)],
   [val rx (v.gross+v.patientBills+x.hospitalSpending+x.clinicalSpending+x.otherSpending)],
   [val rx x.hospitalSpending],
   [val rx x.clinicalSpending],
   [val rx (v.gross+v.patientBills)],
   [val rx x.otherSpending],
   [val rx (v.gross+v.patientBills)],
   [val rx v.gross],
   [val rx v.patientBills],
   [val rx (x.employerMonthly+x.participantMonthly)],
   [val rx x.employerMonthly],
   [val rx x.participantMonthly],
   [val rx v.rebate],
   [val rx v.rebate],
   [countIf rx v.rebateRank.length],
   [val rx x.premiumReduction],
   [traceIf rx "Public aggregates without protected details"],
   [traceIf rx "Public aggregates without protected details"]]

def managerDisclosureRows (x : PharmacyCycle) : TradeRows :=
  let v := pharmacyReports x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let a := v.managementInForce
  let detailed := v.expanded
  let affiliated := v.affiliatedDisclosure
  let triggered := HealthPlans.pbm x.scope x.first x.contractOrRenewal
  let heavy := !v.comparativeDrugs.isEmpty
  let totalClaims := (x.drugs.map (·.claims)).sum
  let fees (c : BrokerPayment) := val (a && x.intermediaryPurpose == c) x.feesToIntermediary

  List.flatten
    [[[dateIf true HealthPlans.pbmStart, ok v.prohibitedContract],
      [ok (triggered && x.noDelayAgreed)],
      [ok (triggered && x.neededDataAgreed)],
      [num v.monthsBetweenReports],
      [ok a],
      [ok detailed],
      [countIf detailed x.drugs.length],
      [val detailed (x.drugs.map (·.contractedPlan)).sum],
      [val detailed (x.drugs.map (·.pharmacyCompensation)).sum],
      [valueIf detailed v.aggregateSpread]],
     List.replicate 4 [countIf detailed x.drugs.length],
     [[countIf detailed (x.drugs.filter (·.brand)).length],
      [countIf detailed (x.drugs.length-(x.drugs.filter (·.brand)).length)],
      [countIf detailed totalClaims],
      [countIf detailed totalClaims]],
     List.replicate 4 [checkIf detailed "Per-drug population and quantities"],
     [[val detailed v.patientBills],
      [valueIf detailed v.net],
      [val detailed v.rebate]],
     List.replicate 4 [val detailed v.benefitManagerReceipts],
     [[checkIf detailed "Class spending, supplies, patients and formulary controls"],
      [val detailed v.gross],
      [valueIf detailed v.net]],
     List.replicate 3 [val detailed v.benefitManagerReceipts],
     List.replicate 3 [checkIf detailed "Class spending, supplies, patients and formulary controls"],
     [[val detailed v.patientBills],
      [countIf detailed v.comparativeDrugs.length]],
     List.replicate 3 [checkIf heavy "Class alternatives and formulary change"],
     [[checkIf affiliated "Affiliated pharmacy utilization, prices and comparison"],
      [checkIf affiliated "Affiliated pharmacy utilization, prices and comparison"],
      [ratioIf affiliated x.affiliatedPharmacyFills totalClaims]],
     List.replicate 5 [checkIf affiliated "Affiliated pharmacy utilization, prices and comparison"],
     List.replicate 7 [traceIf a "Summary documents and access rights"],
     [[valueIf a v.net],
      [val a v.rebate],
      [val a v.benefitManagerReceipts],
      [val a x.feesToIntermediary],
      [fees .referral],
      [fees .consideration],
      [fees .continued],
      [ok (a && x.affiliatedPharmacy)],
      [val a v.gross],
      [ok (detailed && x.insured && x.annualElection)]],
     List.replicate 5 [ok (a && x.summaryOnlyAndPrivacy)],
     [[traceIf a "Annual participant notice"],
      [ok (a && x.summaryOnlyAndPrivacy)]],
     List.replicate 3 [ok (a && x.disclosureRestrictionImpairsStatutoryAccess)],
     [[ok v.restrictedFormat],
      [dateIf true ⟨2027,8,3⟩],
      [dateIf true ⟨2027,8,3⟩],
      [ok (a && x.participantRequest)],
      [ok (a && x.participantRequest)],
      [ok (a && x.participantRequest && x.ownClaim)],
      [ok (a && x.disclosureRestrictionImpairsStatutoryAccess)],
      [ok (x.assignment != .other)],
      [ok (x.assignment != .other)],
      [ok ([.purchaseGroup,.manufacturer,.distributor,.wholesaler,.direct].contains x.assignment)],
      [ok (x.assignment == .related)],
      [ok (x.assignment == .prescribed)],
      [ok (x.assignment == .purchaseGroup)],
      [val a (x.drugs.map (·.contractedPlan)).sum],
      [val a v.gross],
      [valueIf a v.net],
      [ok (x.singleEmployer || x.eligibleOtherSponsor)],
      [checkIf a "Regulatory remuneration definition"],
      [ok (qualifyingFirm x)],
      [ok (qualifyingGroup x)],
      [checkIf detailed "Wholesale acquisition cost"]]]

def pharmacyManagementCalcRule (k : String) (x : PharmacyCycle) : Option (Resolution PharmacyStatement) := do
  guard (["US:9825","US:9826"].contains k)
  let r ← pharmacyObligation x
  return .onlyWhen true r r

theorem pharmacyManagementCalc_exact (k : String) (x : PharmacyCycle) (r : PharmacyStatement) :
    resolve (pharmacyManagementCalcRule k) x = some r ↔ permits (pharmacyManagementCalcRule k) x r :=
  prescribed_effect _ _ _

inductive PharmacyManagementQuestion where
  | annualCostSurvey (facts : PharmacyCycle)
  | managerDisclosure (facts : PharmacyCycle)
  deriving Repr, ToJson, FromJson

def pharmacyManagementPlan : PharmacyManagementQuestion → Plan TradeEffect
  | .annualCostSurvey x => ⟨"US:9825",annualCostSurveyRows x⟩
  | .managerDisclosure x => ⟨"US:9826",managerDisclosureRows x⟩

abbrev pharmacyManagementRule := readPlan pharmacyManagementPlan
theorem pharmacyManagement_cases (k : String) (x : PharmacyManagementQuestion) (v : Judgments TradeEffect) :
    resolve (pharmacyManagementRule k) x = some v ↔ permits (pharmacyManagementRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
