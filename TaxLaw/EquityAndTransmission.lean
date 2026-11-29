import TaxLaw.WorkforceAgreements
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Allowed grant Transmission transmission)

inductive Waiver26249 where
  | pending | denied | approved | fundsContingent
  deriving DecidableEq,Repr,ToJson,FromJson

structure LicenseYear where
  yearBeginning : Nat
  equityLicense : Bool
  approval : Waiver26249
  capacity : Nat
  databaseAvailableToFTB : Bool
  deriving Repr,ToJson,FromJson

structure FeeOffset where
  taxCredit : Allowed
  current : Posting
  includeInJanuaryAndJulyLists : Bool
  useDatabase : Bool
  ftbMayPrescribeOutsideAPA : Bool
  repealDate : Nat
  deriving Repr,ToJson,DecidableEq

def waiverQualified (x : LicenseYear) :=
   x.equityLicense && (x.approval==.approved || x.approval==.fundsContingent)

def licenseOffset (x : LicenseYear) : FeeOffset :=
   let n := if waiverQualified x && x.yearBeginning≥2023 && x.yearBeginning<2028 then 10000 else 0
   let list := waiverQualified x && x.yearBeginning≥2024 && x.yearBeginning≤2028
   let a := grant n (some 8)
   ⟨a,post a x.capacity 0,list && !x.databaseAvailableToFTB,list && x.databaseAvailableToFTB,true,20281201⟩

theorem contingent_approval (x : LicenseYear) (v : FeeOffset) :
    some (licenseOffset x)=some v ↔
      let approved := x.equityLicense ∧ (x.approval=.approved ∨ x.approval=.fundsContingent)
      let n := if approved ∧ 2023≤x.yearBeginning ∧ x.yearBeginning<2028 then 10000 else 0
      let scheduled := approved ∧ 2024≤x.yearBeginning ∧ x.yearBeginning≤2028
      v.taxCredit=grant n (some 8) ∧
      v.current=⟨min x.capacity n,n-x.capacity,0⟩ ∧
      (v.includeInJanuaryAndJulyLists ↔ scheduled ∧ ¬x.databaseAvailableToFTB) ∧
      (v.useDatabase ↔ scheduled ∧ x.databaseAvailableToFTB) ∧
      v.ftbMayPrescribeOutsideAPA ∧ v.repealDate=20281201 := by
  cases v; simp [licenseOffset,waiverQualified,post,grant,and_assoc]; grind

inductive LineCost where
  | planning | design | engineering | permitting | construction | equipment | withheldWage | other
  deriving DecidableEq,Repr,ToJson,FromJson

structure Project where
  defined63049_71 : Bool
  meets12100_111and111_5 : Bool
  bankApprovedFinancialAssistance : Bool
  directOwnCostsPaidThisYear : List (LineCost × Nat)
  deriving Repr,ToJson,FromJson

def eligibleProject (p : Project) := p.defined63049_71 && p.meets12100_111and111_5
def ownCost (p : Project) :=
  if eligibleProject p then (p.directOwnCostsPaidThisYear.map (fun c => if c.1==.other then 0 else c.2)).sum else 0

structure Lines where
  yearBeginning : Nat
  participatingParty : Bool
  projects : List Project
  claims : Bool
  capacity : Nat
  deriving Repr,ToJson,FromJson

structure LineOffset where
  proposed : Nat
  current : Posting
  noDeductionOrEquityReturnOnPortion : Nat
  bankReportsAndSuppliesDetails : List Bool
  ftbMayRegulate : Bool
  subjectTo41 : Bool
  repealDate : Nat
  deriving Repr,ToJson,DecidableEq

def lineCredit (x : Lines) : LineOffset :=
  let total := if x.participatingParty && 2026≤x.yearBeginning && x.yearBeginning<2036
    then (x.projects.map ownCost).sum else 0
  let a := (transmission ⟨x.yearBeginning,x.participatingParty,total,0⟩).1
  let claimed := if x.claims then a else grant 0 (some 8)
  let assist := x.projects.map (fun p => eligibleProject p && p.bankApprovedFinancialAssistance)
  ⟨a.earned,post claimed x.capacity 0,claimed.reductionOfDeductibleCosts,assist,true,false,20361201⟩

theorem once_per_participant (x : Lines) (v : LineOffset) :
    some (lineCredit x)=some v ↔
      let total := if 2026≤x.yearBeginning ∧ x.yearBeginning<2036 ∧ x.participatingParty
          then (x.projects.map ownCost).sum else 0
      let n := min 20000000 ((total+2)/5)
      let taken := if x.claims then n else 0
      v=⟨n,⟨min x.capacity taken,taken-x.capacity,0⟩,if x.claims then min 100000000 total else 0,
        x.projects.map (fun p => eligibleProject p && p.bankApprovedFinancialAssistance),
        true,false,20361201⟩ := by
  have limit (n : Nat) : (min 100000000 n+2)/5=min 20000000 ((n+2)/5) := by omega
  cases h : x.claims <;> simp [h,lineCredit,transmission,DRD.ratio,post,grant,limit] <;> grind

def powerGrid (year : Nat) : Lines :=
  ⟨year,true,[⟨true,true,true,[(.design,80000000),(.other,200)]⟩,
    ⟨true,true,false,[(.equipment,40000000)]⟩],true,5000000⟩
end TaxLaw.StateCreditLaw
