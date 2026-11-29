import TaxLaw.EligibleZone
namespace TaxLaw.Conditional
open Lean
open Elections Markets

inductive OwnerKind where
  | corporation | partnership | proprietor (resident : Bool)
  deriving Repr, ToJson, FromJson

structure SiteFacts where
  everyTradeActiveInZone : Bool
  activeGrossInZone : Nat
  useOfTangibleInZoneSubstantial : Bool
  intangiblesUsedInEligibleActiveTradeSubstantial : Bool
  servicesPerformedInZoneSubstantial : Bool
  deriving Repr, ToJson, FromJson

structure Tenant where
  kind : OwnerKind
  land : LandUse
  basic : SiteFacts
  treatingBothParcelsAsInside : Option SiteFacts
  gross : Nat
  sectors : List Sector
  otherWorkers : Nat
  residentOtherWorkers : Nat
  averageAggregateUnadjustedBasis : Nat
  valuables408m2 : Nat
  ofWhichInventory : Nat
  financialBasis : List (Financial × Nat)
  singleYearZonePerEmployeeMethodAndAllInputsReviewed : Bool
  deriving Repr, ToJson, FromJson

def numbers (k : OwnerKind) (live all : Nat) : Fraction :=
  match k with
  | .proprietor r => ⟨if r then live+1 else live,all+1⟩
  | _ => ⟨live,all⟩

def financeOutside (z : Tenant) :=
  (z.financialBasis.map (fun (k,b) => if nonqualified k then b else 0)).sum

def prepare (z : Tenant) (t : SiteFacts) : Enterprise :=
  let trades := match z.kind with
    | .proprietor _ => z.sectors.length == 1
    | _ => !z.sectors.isEmpty && t.everyTradeActiveInZone
  ⟨trades && z.sectors.all eligibleTrade, ⟨t.activeGrossInZone,z.gross⟩,
    t.useOfTangibleInZoneSubstantial && t.intangiblesUsedInEligibleActiveTradeSubstantial &&
    t.servicesPerformedInZoneSubstantial, numbers z.kind z.residentOtherWorkers z.otherWorkers,
    z.averageAggregateUnadjustedBasis,z.valuables408m2-z.ofWhichInventory,financeOutside z⟩

theorem owner_counted (r : Bool) (z : Tenant) (t : SiteFacts) (h : z.kind = .proprietor r) :
    let e := prepare z t
    e.zoneEmployees.total = z.otherWorkers+1 ∧
    e.zoneEmployees.owned = (if r then z.residentOtherWorkers+1 else z.residentOtherWorkers) ∧
    (qualifyingEnterprise e → z.sectors.length = 1) := by
  simp [prepare,qualifyingEnterprise,h,numbers]; grind

theorem zone_requirements (e : Enterprise) :
    qualifyingEnterprise e ↔
      e.corporationOrPartnershipActiveEligibleTradesInZone ∧
      e.activeGross.valid ∧ 2*e.activeGross.owned ≥ e.activeGross.total ∧
      e.substantialPropertyServicesIntangibles ∧ e.zoneEmployees.valid ∧
      100*e.zoneEmployees.owned ≥ 35*e.zoneEmployees.total ∧
      20*e.collectiblesNotInventory < e.averageBasis ∧ 20*e.disqualifiedFinancial < e.averageBasis := by
  simp [qualifyingEnterprise,and_assoc]

theorem site_consequences (z : Tenant) (t : SiteFacts) (ok : qualifyingEnterprise (prepare z t)) :
    (∀ a ∈ z.sectors, eligibleTrade a) ∧
    (z.kind = .corporation ∨ z.kind = .partnership → t.everyTradeActiveInZone) ∧
    t.useOfTangibleInZoneSubstantial ∧ t.intangiblesUsedInEligibleActiveTradeSubstantial ∧
    t.servicesPerformedInZoneSubstantial ∧
    20*(z.valuables408m2-z.ofWhichInventory) < z.averageAggregateUnadjustedBasis := by
  have h := (zone_requirements _).mp ok
  cases f : z.kind <;> simp [prepare,f] at h ⊢ <;> grind

structure TenantResult where
  adjoiningTreatedAsInZone : Bool
  activeGross : Nat
  residentWorkerShare : Fraction
  nonqualifiedFinancialBasis : Nat
  tradeTests : List Bool
  zoneBusiness1397C : Bool
  deriving Repr, ToJson

def measured (s : Sector) : Bool :=
  match s.kind with
  | .ordinary => true
  | .building _ a b c | .equipment a b c => a+b+c > 0

def oneOwnerTrade (z : Tenant) :=
  match z.kind with
  | .proprietor _ => z.sectors.length == 1
  | _ => true

def tenantTest (z : Tenant) : Except String TenantResult := do
  let ext := extendedSite z.land
  let t ← if ext then match z.treatingBothParcelsAsInside with
                       | some t => .ok t
                       | none => .error "Supply the activities, uses and services including the adjoining site"
          else .ok z.basic
  let e := prepare z t
  if !z.singleYearZonePerEmployeeMethodAndAllInputsReviewed || !e.activeGross.valid ||
    !e.zoneEmployees.valid || !oneOwnerTrade z || z.sectors.isEmpty || !z.sectors.all measured || z.otherWorkers < z.residentOtherWorkers ||
    z.valuables408m2 < z.ofWhichInventory || e.averageBasis == 0 ||
    z.valuables408m2+(z.financialBasis.map Prod.snd).sum > e.averageBasis then
    throw "Review designation, rental and residence measures, attribution, certificates, land and disjoint average bases"
  return ⟨ext,t.activeGrossInZone,e.zoneEmployees,e.disqualifiedFinancial,
    z.sectors.map eligibleTrade,qualifyingEnterprise e⟩

theorem no_imputed_site (z : Tenant) (h : extendedSite z.land) (k : z.treatingBothParcelsAsInside = none) :
    (tenantTest z).toOption = none := by simp [tenantTest,h,k]; rfl

def rentedTools (extra : Nat) : Tenant :=
  ⟨.proprietor true,⟨true,false,false,false⟩,⟨true,25000,true,true,true⟩,none,50000,
   [⟨.equipment 35 15 (50+extra),false,false,none⟩],19,6,100000,5000,1,
   [(.debt 18 true false,5000)],true⟩
def leasedBuilding (residential : Bool) : Tenant :=
  let z := rentedTools 0
  { z with kind := .corporation,otherWorkers := 20,residentOtherWorkers := 7,
           sectors := [⟨.building residential 18000 7000 25000,false,false,none⟩] }
end TaxLaw.Conditional
