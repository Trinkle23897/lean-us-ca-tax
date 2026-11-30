import TaxLaw.LeasePossession
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Parcel (Contract Notice LeaseBack Occupancy)
inductive HousingCriterion where
  | restrictedAccessMilitaryBaseAndConstructionUnderMilitaryGuidelines
  | municipalServicesFromBaseOrDesignatedProvider
  | noSeparateSignificantContractorAuthority
  | militaryFixesUnitsBedroomsAndMixAndApprovesChanges
  | agencyAssignsTenants
  | militarySoleFinancingApproval
  | militarySetsRent
  | militaryControlsRevenueAndPredeterminedFee
  | militaryEvictionJurisdiction
  | militaryPrescribesUseRules
  | militaryMayRemoveOrBar
  | accessRestrictionsAuthorized
  | taxSavingsGoSolelyToResidentsThroughImprovements
  | privatizationInitiativeOrSuccessor
  deriving Repr, ToJson, FromJson, DecidableEq

def requirements : List HousingCriterion := [
   .restrictedAccessMilitaryBaseAndConstructionUnderMilitaryGuidelines,
   .municipalServicesFromBaseOrDesignatedProvider,.noSeparateSignificantContractorAuthority,
   .militaryFixesUnitsBedroomsAndMixAndApprovesChanges,.agencyAssignsTenants,
   .militarySoleFinancingApproval,.militarySetsRent,.militaryControlsRevenueAndPredeterminedFee,
   .militaryEvictionJurisdiction,.militaryPrescribesUseRules,.militaryMayRemoveOrBar,
   .accessRestrictionsAuthorized,.taxSavingsGoSolelyToResidentsThroughImprovements,
   .privatizationInitiativeOrSuccessor]

theorem every_criterion_listed (c : HousingCriterion) : c ∈ requirements := by
  cases c <;> decide

structure ManagedUnit where
  contractedForActiveDutyOrDependents : Bool
  criteria : List HousingCriterion
  rentedToCivilian : Bool
  rentedToOrOccupiedByPropertyManagerOrMaintenanceWorker : Bool
  unaffiliatedOnPrecedingLienDate : Bool
  deriving Repr, ToJson, FromJson

def publicRental (u : ManagedUnit) :=
  u.rentedToCivilian && !u.rentedToOrOccupiedByPropertyManagerOrMaintenanceWorker

def barredByHousing (u : ManagedUnit) :=
  u.contractedForActiveDutyOrDependents && requirements.all u.criteria.contains && !publicRental u

theorem every_military_requirement (u : ManagedUnit) :
    barredByHousing u ↔ u.contractedForActiveDutyOrDependents ∧
      (∀ c : HousingCriterion, c ∈ u.criteria) ∧ publicRental u=false := by
  simp [barredByHousing,List.all_eq_true,every_criterion_listed,and_assoc]

inductive PossessionRequest where
 | stateContract (x : Contract)
 | managed (ordinary : Occupancy) (q : ManagedUnit)
 | affordability (tenancyInPublicResidentialProject lowIncome500795 affordable50053 : Bool)
 | leaseBack (q : LeaseBack)
 | taxSecurity (otherwisePossessory productionLease otherCoveredHydrocarbonProfit : Bool)
               (countyElectsSecured unpaidWhenSecuredLate stillUnpaidAtDefault : Bool)
 deriving Repr, ToJson, FromJson

inductive InterestFinding where
 | unrelated
 | legalStatus (warningAndKnowledge : Notice) (noNeedToShowWouldHaveRefused : Bool)
 | notIndependentHere (yes : Bool)
 | military (barsIndependentUse createsPossessoryInterest contractorResponsibleForAnyUnitTaxes : Bool)
            (reportRentalBy : Option Date)
 | secured (possessory onSecuredRoll mayPursueUnsecured mustTransferWithCosts : Bool)
 deriving Repr, ToJson, DecidableEq

def possessionRule : String → PossessionRequest → Option (Resolution InterestFinding)
 | k,.stateContract c => do
    guard (k=="107" || k=="107.6")
    let y ← (Parcel.missing c).toOption
    return .onlyWhen true .unrelated (.legalStatus y y.noticeRequired)
 | k,.managed x u => do
    guard ((k=="107" || k=="107.4") && !x.housing107_4Or107_10)
    let excluded := barredByHousing u
    let land := {x with housing107_4Or107_10 := excluded}
    let report := if u.unaffiliatedOnPrecedingLienDate then some (Date.mk 2025 2 15) else none
    return .onlyWhen u.contractedForActiveDutyOrDependents .unrelated
         (.military excluded (Parcel.interest land) (publicRental u) report)
 | "107.10",.affordability project low rent =>
    some (.onlyWhen (project && low && rent) (.notIndependentHere false) (.notIndependentHere true))
 | "107.8",.leaseBack q => do
    guard (q.totalMonths>0 && q.monthsObligated≤q.totalMonths)
    return .onlyWhen true .unrelated (.notIndependentHere (Parcel.nonIndependent q))
 | "107",.taxSecurity basic production profit elected late unpaid => do
    guard (!unpaid || late)
    let rights := production || profit
    let ordinary := basic && !rights
    let secured := rights || (ordinary && elected)
    let special := ordinary || production
    return .onlyWhen (basic || rights) .unrelated
      (.secured ordinary secured (special && late) (special && secured && unpaid))
 | _,_ => none

theorem known_even_without_warning (c : Contract) (h : c.actualKnowledgeEstablished) :
    (Parcel.knowledge c).potentialTermRecoveryDollars=0 ∧
       (Parcel.knowledge c).invalidFromMissingNotice=false :=
  Parcel.informed c h

theorem leaseback_criteria (q : LeaseBack) :
    Parcel.nonIndependent q ↔ q.publiclyOwnedSimultaneousLeaseDuty ∧ 0<q.totalMonths ∧
      85*q.totalMonths ≤ 100*q.monthsObligated ∧ q.separateControlBarred ∧
      q.repurchaseEntireRights ∧ q.maxPVReceivableIncludingRepurchase≤q.pvPayable := by
  simp [Parcel.nonIndependent,and_assoc]

def onBase (manager complete : Bool) : PossessionRequest :=
  .managed (Parcel.rent false).occupancy
    ⟨true,if complete then requirements else requirements.tail,true,manager,!manager⟩

theorem civilian_unit :
    resolve (possessionRule "107.4") (onBase false true)=some (.military false true true (some ⟨2025,2,15⟩)) ∧
    resolve (possessionRule "107.4") (onBase true true)=some (.military true false false none) ∧
    resolve (possessionRule "107.4") (onBase true false)=some (.military false true false none) :=
    by decide +kernel

theorem special_occupancy (k : String) (x : PossessionRequest) (v : InterestFinding) :
    resolve (possessionRule k) x=some v ↔ permits (possessionRule k) x v :=
  prescribed_effect (possessionRule k) x v
end TaxLaw.RealEstateLaw
