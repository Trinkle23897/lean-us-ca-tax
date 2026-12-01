import TaxLaw.CheckCorporatePartDefinitions
import TaxLaw.RailroadReturns

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Railroad
open California (Date)
open CompanyLife (Subsidiary)

structure Stock where
  total : Nat
  parentDirect : Nat
  otherMembersDirect : Nat
  nonvoting : Bool
  limitedDividends : Bool
  preferredDividends : Bool
  deriving Repr, ToJson, FromJson

def includible (s : Stock) := !(s.nonvoting && s.limitedDividends && s.preferredDividends)

structure Firm where
  companyId : Nat
  capitalization : List Stock
  principalBusinessRailCommonCarrier : Bool
  carrierPrincipallyLeasesRailPropertiesOperatedAsRailByAnotherCommonCarrier : Bool
  assetsPrincipallyStockOfSuchCarriersIncludingAnyPreferred : Bool
  carriesOnBusinessOtherThanRailCommonCarrier : Bool
  deriving Repr, ToJson, FromJson

def member (f : Firm) : Subsidiary :=
  let voting := f.capitalization.filter includible
  let parent := (voting.map Stock.parentDirect).sum
  ⟨(voting.map Stock.total).sum, parent + (voting.map Stock.otherMembersDirect).sum,parent,
    f.principalBusinessRailCommonCarrier ||
      f.carrierPrincipallyLeasesRailPropertiesOperatedAsRailByAnotherCommonCarrier,
    f.assetsPrincipallyStockOfSuchCarriersIncludingAnyPreferred && !f.carriesOnBusinessOtherThanRailCommonCarrier⟩

theorem dividend_stock_exception (s : Stock) (f : Firm)
    (n : s.nonvoting) (l : s.limitedDividends) (p : s.preferredDividends) :
    member {f with capitalization := s::f.capitalization} = member f := by
  simp [member,includible,n,l,p]

def supportedGroup (fs : List Firm) :=
  decide (fs.map Firm.companyId).Nodup &&
  fs.all (fun f => f.capitalization.all (fun s => s.parentDirect + s.otherMembersDirect ≤ s.total))

def sixteenth (close : Date) : Date :=
  if close.month == 12 then ⟨close.year+1,1,16⟩ else ⟨close.year,close.month+1,16⟩

structure IncomeRecord where
  period : Nat
  companyId : Nat
  netCents : Int
  deriving Repr, ToJson, FromJson

structure Chains where
  taxYearEnd : Date
  certifiedDayAfterClose : Date
  afterClose : List Firm
  eachPeriodOfAccrualOrRealization : List (List Firm)
  stockChainsConnectToSameParent : Bool
  consolidatedReturnFiled : Bool
  parentIsCommonCarrierByRail : Bool
  incomeFromAffiliateCarriersToParent : Int
  otherParentNetIncome : Int
  subsidiaryIncome : List IncomeRecord
  ftbDeemsRulesNecessaryToReflectProperIncome : Bool
  deriving Repr, ToJson, FromJson

def evidence (c : Chains) :=
  c.taxYearEnd.valid && c.certifiedDayAfterClose == sixteenth c.taxYearEnd &&
  !c.eachPeriodOfAccrualOrRealization.isEmpty &&
  (c.afterClose::c.eachPeriodOfAccrualOrRealization).all supportedGroup &&
  c.subsidiaryIncome.all (fun e => e.period < c.eachPeriodOfAccrualOrRealization.length)

def sameCompanies (c : Chains) :=
  let during := c.eachPeriodOfAccrualOrRealization.flatten.map Firm.companyId
  let after := c.afterClose.map Firm.companyId
  during.all after.contains && after.all during.contains

def SameMembership (c : Chains) :=
  ∀ id : Nat, id ∈ c.afterClose.map Firm.companyId ↔
              id ∈ c.eachPeriodOfAccrualOrRealization.flatten.map Firm.companyId

theorem common_companies (c : Chains) : sameCompanies c ↔ SameMembership c := by
  simp only [sameCompanies,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,SameMembership]
  grind

def earnedDuringMembership (c : Chains) (e : IncomeRecord) :=
  c.eachPeriodOfAccrualOrRealization[e.period]?.any fun fs => fs.any (·.companyId == e.companyId)

theorem fractional_membership (c : Chains) (e : IncomeRecord) :
    earnedDuringMembership c e ↔ ∃ fs f, c.eachPeriodOfAccrualOrRealization[e.period]? = some fs ∧
        f ∈ fs ∧ f.companyId = e.companyId := by
  cases h : c.eachPeriodOfAccrualOrRealization[e.period]? <;>
    simp [earnedDuringMembership,h,List.any_eq_true]

def incomeOfMembers (c : Chains) :=
  (c.subsidiaryIncome.filter (earnedDuringMembership c)).map IncomeRecord.netCents

def arrangement (c : Chains) : CompanyLife.Railroad :=
  ⟨c.stockChainsConnectToSameParent && sameCompanies c,c.eachPeriodOfAccrualOrRealization.map (List.map member),
    c.afterClose.map member,c.consolidatedReturnFiled,c.parentIsCommonCarrierByRail,
    c.incomeFromAffiliateCarriersToParent,c.otherParentNetIncome,incomeOfMembers c⟩

def Affiliation (c : Chains) :=
  c.stockChainsConnectToSameParent ∧ SameMembership c ∧ c.eachPeriodOfAccrualOrRealization ≠ [] ∧
  ∀ window ∈ c.afterClose::c.eachPeriodOfAccrualOrRealization,
    CompanyGroupLaw.railCompanies (window.map member)

theorem both_records (c : Chains) : CompanyLife.affiliated (arrangement c) ↔ Affiliation c := by
  simp [CompanyLife.affiliated,arrangement,Affiliation,common_companies,CompanyGroupLaw.two_direct_tests,and_assoc]
  grind

def consolidates (c : Chains) := CompanyLife.affiliated (arrangement c) && c.consolidatedReturnFiled

def taxableIncome (c : Chains) :=
  (c.incomeFromAffiliateCarriersToParent::incomeOfMembers c).sum +
    (if c.parentIsCommonCarrierByRail then c.otherParentNetIncome else 0)

theorem parent_and_subsidiaries (c : Chains) :
    CompanyLife.consolidated (arrangement c) = taxableIncome c := by
  cases h:c.parentIsCommonCarrierByRail <;> simp [arrangement,CompanyLife.consolidated,taxableIncome,h]
  omega

structure Privilege where
  chapter17StillAvailable : Bool
  affiliatedMayElect : Bool
  allMembersEvenFractionalConsentToThenExistingRegulations : Bool
  consolidatedNetIncomeCents : Option Int
  ftbMustRegulateLiabilityOfGroupAndMembersDuringAndAfter : Bool
  deriving Repr, ToJson, DecidableEq

def privilege (x : Chains) : Option Privilege :=
  if !evidence x then none else
    let filed := consolidates x
    some ⟨true,CompanyLife.affiliated (arrangement x),filed,
        if filed then some (CompanyLife.consolidated (arrangement x)) else none,
        filed && x.ftbDeemsRulesNecessaryToReflectProperIncome⟩

def GroupTerms (x : Chains) (v : Privilege) :=
  evidence x ∧ v.chapter17StillAvailable ∧ (v.affiliatedMayElect = true ↔ Affiliation x) ∧
   (v.allMembersEvenFractionalConsentToThenExistingRegulations = true ↔
      x.consolidatedReturnFiled ∧ Affiliation x) ∧
   (v.consolidatedNetIncomeCents = if v.allMembersEvenFractionalConsentToThenExistingRegulations
        then some (taxableIncome x) else none) ∧
   (v.ftbMustRegulateLiabilityOfGroupAndMembersDuringAndAfter = true ↔
        v.consolidatedNetIncomeCents.isSome ∧ x.ftbDeemsRulesNecessaryToReflectProperIncome)

theorem election_and_income (x : Chains) (v : Privilege) :
    privilege x = some v ↔ GroupTerms x v := by
  cases v
  simp [privilege,GroupTerms,consolidates,←both_records,parent_and_subsidiaries]
  grind

def oneLine (pct : Nat) : List Firm :=
  [⟨1,[⟨100,pct,0,false,false,false⟩,⟨1500,0,0,true,true,true⟩],false,true,false,false⟩]
def testGroup (pct : Nat) : Chains :=
  ⟨⟨2025,12,31⟩,⟨2026,1,16⟩,oneLine pct,[oneLine 80],true,true,false,300000,90000000,[⟨0,1,700000⟩],true⟩
def booksGap := "核实全部实现期间和结账次月16日的完整股权组成及控股链"
def consolidated := established booksGap election_and_income (testGroup 80)

theorem rail_threshold_and_date :
    privilege (testGroup 79) = some ⟨true,false,false,none,false⟩ ∧
    privilege (testGroup 80) = some ⟨true,true,true,some 1000000,true⟩ ∧
    privilege {(testGroup 80) with certifiedDayAfterClose := ⟨2026,1,15⟩} = none :=
    by decide +kernel

theorem different_companies_fail_and_fractions_count :
    let b := (oneLine 100).map fun f => {f with companyId := 2}
    privilege {(testGroup 100) with afterClose := b} = some ⟨true,false,false,none,false⟩ ∧
    privilege {(testGroup 100) with
      afterClose := oneLine 100 ++ b,eachPeriodOfAccrualOrRealization := [oneLine 100,oneLine 100 ++ b],
      subsidiaryIncome := [⟨0,1,200⟩,⟨0,2,800⟩,⟨1,2,100⟩]} =
      some ⟨true,true,true,some 300300,true⟩ := by decide +kernel

end Railroad
end TaxLaw.CheckCorporate
