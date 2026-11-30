import TaxLaw.CourtCompensation
import TaxLaw.AgencyCosts
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights Procedure
deriving instance Repr, ToJson, FromJson for FeeItem,StaffFees

inductive ProceedingCost where
 | court (x : TraderRights.Party)
 | agency (supportedProceeding : Bool) (x : StaffFees)
 deriving Repr, ToJson, FromJson

inductive CostAward where
 | outside
 | awardInCourt (limit : Costs)
 | admin (rebuttablePresumption entitled : Bool) (eligibleCents : Nat) (awardedCents : Option Nat)
     (proposalPublicDaysBeforeEffective : Nat)
 deriving Repr, DecidableEq, ToJson

def whereCosts : TaxCase → String
 | .irs => "US:7430"
 | .sales => "7156"
 | .ftb _ => "19717"

-- 2025 fees. The IRS baseline is from Rev. Proc. 2024-40 §2.61.
-- For income-tax suits in California the caller supplies the annual
-- recomputation by the FTB. §7156 permits a higher judicial rate.
def costRule (k : String) : ProcedureRule ProceedingCost CostAward
 | .court q => do
   guard (whereCosts q.jurisdiction == k)
   let v ← (litigation q).toOption
   return .onlyWhen true .outside (.awardInCourt v)
 | .agency connected q => do
   guard ((k=="7091" || k=="21013") && q.filed.valid && q.final.valid &&
     q.filed.year≥2025)
   let income := k=="21013"
   let (presumed,entitled,limit,n,_) := awarded income q
   return .onlyWhen connected .outside (.admin presumed entitled limit n 10)

def advocateCosts (endedEarly : Bool) : ProceedingCost :=
 .agency true ⟨⟨2025,6,5⟩,⟨2026,6,5⟩,true,endedEarly,true,some 180000,
   [⟨true,true,120000,0,true⟩,⟨true,false,80000,80000,false⟩,⟨true,true,30000,28000,false⟩]⟩

theorem free_representative_and_early_resolution :
  resolve (costRule "7091") (advocateCosts false)=some (.admin false true 28000 (some 28000) 10) ∧
  resolve (costRule "21013") (advocateCosts false)=some (.admin true true 148000 (some 148000) 10) ∧
  resolve (costRule "21013") (advocateCosts true)=some (.admin true false 148000 none 10) := by decide +kernel

def offeredCosts (judgmentCents : Nat) := ProceedingCost.court (negotiation judgmentCents)
def onMerits (sales carried : Bool) := ProceedingCost.court (merits sales carried)
def ftbCosts (assumedCapCents : Nat) :=
  ProceedingCost.court {merits false false with jurisdiction:=.ftb assumedCapCents}

theorem most_recent_qualified_offer :
  resolve (costRule "US:7430") (offeredCosts 1400000)=some (.awardInCourt ⟨some 135,25000,250000⟩) ∧
  resolve (costRule "US:7430") (offeredCosts 1400001)=some (.awardInCourt ⟨none,25000,0⟩) := by decide +kernel

theorem burden_changes_entitlement :
  resolve (costRule "7156") (onMerits true false)=some (.awardInCourt ⟨none,7500,0⟩) ∧
  resolve (costRule "7156") (onMerits true true)=some (.awardInCourt ⟨some 0,7500,205000⟩) ∧
  resolve (costRule "US:7430") (onMerits false false)=some (.awardInCourt ⟨some 0,25000,520000⟩) ∧
  resolve (costRule "19717") (ftbCosts 20000)=some (.awardInCourt ⟨some 0,20000,430000⟩) := by decide +kernel

theorem permitted_fees (k : String) (x : ProceedingCost) (v : CostAward) :
    resolve (costRule k) x=some v ↔ permits (costRule k) x v :=
  prescribed_effect (costRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
