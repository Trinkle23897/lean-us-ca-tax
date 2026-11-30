import TaxLaw.PersonsFilingInCalifornia
import TaxLaw.RegisteredPartnershipReturns
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open TaxCode.Individual (Household)

-- A cohabiting, nondependent, married, full-year CA couple. Only
-- covered wages, no dependents or other filing grounds. On a joint
-- return prior community allocation leaves the combined amounts intact.
structure WageJoint where
  first : Nat
  second : Nat
  deriving Repr, ToJson, FromJson

def wageHousehold (s : WageJoint) : Household :=
  {filing:=.mfj,head:={age:=36},spouse:=some {age:=34},wages:=s.first+s.second,wagesSpouse:=s.second}

def jointWages (s : WageJoint) : Personal.Input :=
   let employer := fun v => (⟨min 176100 v,v⟩ : Wages.W2)
   {base:=⟨2025,[],wageHousehold s,Community.resident,some false,some false⟩,
    wageBases:=some ⟨employer s.first,employer s.second⟩}

def bySpouse (s : WageJoint) (second : Bool) : Returns.IndividualTest :=
  let both := (TaxCode.Individual.B.standardDeduction (wageHousehold s)).toNat
  ⟨20250101,(if second then s.second else s.first),(if second then s.first else s.second),
     true,15750,both,jointMade false (regularFile false),true,false,false⟩

def bothFederal (q : WageJoint) :=
   Returns.incomeDuty (bySpouse q true) || Returns.incomeDuty (bySpouse q false)

def asCouple (x : WageJoint) : HouseholdThreshold :=
  ⟨true,jointMade true (regularFile false),false,false,0,x.first,x.first,x.second,x.second,none⟩

structure JointWageBill where
  federalIncomeRequired6012 : Bool
  federalFormChartA : Bool
  californiaIncomeRequired18501 : Bool
  federalNet : Int
  stateNet : Int
  combined : Int
  deriving Repr, DecidableEq, ToJson

def wageDutyBill (x : WageJoint) : Option JointWageBill := do
  let v ← (Personal.calculate (jointWages x)).toOption
  return ⟨bothFederal x,Returns.chartA (x.first+x.second) (Returns.adultThreshold .mfj 0 false),
     duty18501 (asCouple x),v.federal.line.netTax,v.california.netTax,v.netTax⟩

def jointDutyRule (k : String) (x : WageJoint) : Option (Resolution JointWageBill) :=
  if k=="18501" || k=="US:6012" then (wageDutyBill x).map (fun v => .onlyWhen true v v)
  else none

theorem federal_joint_cutoff (s : WageJoint) :
   bothFederal s ↔ s.first+s.second>31500 := by
  have detail (b : Bool) : bySpouse s b =
      ⟨20250101,(if b then s.second else s.first),(if b then s.first else s.second),
       true,15750,31500,true,true,false,false⟩ := rfl
  simp [bothFederal,detail,Returns.incomeDuty,Returns.excused]
  omega

theorem state_wage_cutoff (s : WageJoint) :
   duty18501 (asCouple s) ↔ s.first+s.second>36711 := by
  have applicable : jointMade true (regularFile false)=true := rfl
  simp [duty18501,asCouple,applicable,combineReturns,Returns.overState,Returns.limits,Returns.adjustment]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem one_dollar_changed_duty :
    resolve (jointDutyRule "US:6012") ⟨18000,13500⟩ = some ⟨false,true,false,0,0,0⟩ ∧
    resolve (jointDutyRule "18501") ⟨18000,18711⟩ = some ⟨true,true,false,523,0,523⟩ ∧
    resolve (jointDutyRule "18501") ⟨18000,18712⟩ = some ⟨true,true,true,523,0,523⟩ :=
    by decide +kernel

theorem joint_wage_exact (k : String) (x : WageJoint) (v : JointWageBill) :
    resolve (jointDutyRule k) x=some v ↔ permits (jointDutyRule k) x v :=
  prescribed_effect (jointDutyRule k) x v
end TaxLaw.CodeConstructionLaw
