import TaxLaw.PersonalChecks
import TaxLaw.Community

namespace TaxLaw.Cases
open Personal
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def wagesPair : Community.Pair :=
  ⟨.marriedSeparate,true,⟨36,0,180000,⟨176100,180000⟩⟩,⟨34,0,60000,⟨60000,60000⟩⟩⟩

def partners := {wagesPair with relationship := .registeredJointCA}

def donated : Giving.Shares :=
  ⟨⟨2022,3,1⟩,⟨2025,12,10⟩,55000,40000,true,.donorFund true true,
   some ⟨2026,1,8⟩,⟨2026,3,22⟩,⟨2026,4,15⟩,true,false⟩

def daf (basis : Bool) := {baseline with stockGift := some {donated with electBasis := basis}}

def saverAccount : HSA.Account :=
  ⟨List.replicate 12 .individual,3000,1300,100,1800,500,500,0⟩

def account := {baseline with hsa := some saverAccount}
def decemberTest : HSA.Account :=
  ⟨List.replicate 11 .ineligible ++ [.family],8550,0,0,0,0,0,0⟩
def hsaTest := {baseline with
  base := {baseline.base with household := {baseline.base.household with head := {age := 53}}},
  hsa := some decemberTest}

def additionalReturns : List (String × Input) :=
  [("daf-market", daf false), ("daf-basis", daf true), ("hsa",account), ("hsa-december",hsaTest)]

theorem split_personal_medicare :
    (Community.calculate wagesPair).toOption.map (fun r =>
      (r.firstUS.line.agi,r.secondUS.line.agi,r.firstUS.line.additionalMedicare,r.secondUS.line.additionalMedicare)) =
        some (120000,120000,495,0) ∧
    (Community.calculate partners).toOption.map (fun r =>
      (r.firstUS.line.additionalMedicare,(r.california.map California.StateLine.worldAGI))) =
        some (0,[240000]) := by decide +kernel

theorem gift_elections :
    (result (daf false)).map (fun r =>
      (r.federal.line.deduction,r.california.deduction,
       r.events.gift.map (·.federal.propertyOverLimit))) = some (30000,30000,some 25000) ∧
    (result (daf true)).map (fun r =>
      (r.federal.line.deduction,r.california.deduction,
       r.events.gift.map (·.federal.propertyOverLimit))) = some (40000,40000,some 0) ∧
    (result {baseline with stockGift := some {donated with recipient := .donorFund true false}}).isNone :=
    by decide +kernel

theorem account_adjustments :
    (result account).map (fun r =>
      (r.federal.line.agi,r.california.worldAGI,r.events.hsa.map HSA.Effects.additionalTax)) =
        some (98300,101400,some 260) ∧
    (result {baseline with hsa := some {saverAccount with codeW := 1301}}).isNone :=
      by decide +kernel

/-- Pub. 969 (2025), Testing Period Example 1. Basis of later recapture
    is $7,837.50, before whole-dollar rounding on the later return. -/
theorem irs_hsa_december :
    (result hsaTest).bind (fun r => r.events.hsa.map (·.subjectToNextYearTestTwelfths)) = some 94050 ∧
      HSA.recapture 94050 true false = (7838,784) ∧ HSA.recapture 94050 true true = (0,0) :=
  by decide +kernel
end TaxLaw.Cases
