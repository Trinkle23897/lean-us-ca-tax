import TaxLaw.EmployerLifePayment
import TaxLaw.JoinedIssuerRules
import TaxLaw.ExamplesOfCompanies
import TaxLaw.MinimumCorpCA
namespace TaxLaw.ProtectedLaw
open Lean
open Proceeds California.Enterprise
-- RTC §§23400, 23455.5, 23456. 2015 snapshot, without
-- the small-corporation exception. Use actual ACE basis.
-- Reg. 1.56(g)-1(c)(5) and Schedule P (100), worksheet 3b.
def scheduleBasis (x : Alt.CATax × Bool) := (Alt.vintage x.1).map California.Date.stamp
theorem regardless_of_size (x : Alt.CATax × Bool) (v : Nat) :
 scheduleBasis x=some v ↔ x.1≠.electingS ∧ v=20150101 := by
 cases h:x.1 <;> simp [scheduleBasis,Alt.vintage,Alt.subjectToP,California.Date.stamp,h] <;> omega

structure InsuredEarnings where
 excludedFromBase : Nat
 acePolicyBasisAtDeath : Nat
 otherACEMinusAMTI : Int
 priorNetPositive : Nat
 deriving Repr,ToJson,FromJson
def beforeACE (x : InsuredEarnings) :=
 (x.excludedFromBase:Int)-x.acePolicyBasisAtDeath+x.otherACEMinusAMTI
def plusACE (x : InsuredEarnings) :=
 (beforeACE x,aceAdjustment 0 (beforeACE x) x.priorNetPositive)
def IncreaseACE (x : InsuredEarnings) (v : Int × Int) : Prop :=
 v.1+x.acePolicyBasisAtDeath=x.otherACEMinusAMTI+x.excludedFromBase ∧
 if v.1≥0 then v.2=California.percent v.1 75
 else v.2= -min (California.percent (-v.1) 75) x.priorNetPositive
theorem income_and_limit (x : InsuredEarnings) (v : Int × Int) :
 some (plusACE x)=some v ↔ IncreaseACE x v := by
 rcases v with ⟨a,b⟩
 simp [IncreaseACE,plusACE,beforeACE,aceAdjustment];grind
theorem earnings_delta (x : InsuredEarnings) (profit : Int) :
 aceAdjustment profit (profit+beforeACE x) x.priorNetPositive=(plusACE x).2 := by
 simp [aceAdjustment,plusACE];grind

open EnterpriseLaw
-- Restricted illustration for an ordinary local operating C
-- corporation as in stable. The whole policy is California
-- business property. No other adjustments. The policyholder
-- has verified timing of the actual §164 deduction.
structure InsuredFirm where
 policy : Death
 verifiedSingleLocalOrdinaryFirmAsInExample : Bool
 separateACEBasis : Nat
 priorPositiveACE : Nat
 deriving Repr,ToJson,FromJson
def taxesOnLife (x : InsuredFirm) (ca : Amount) : InsuredEarnings :=
 ⟨ca.excluded,x.separateACEBasis,0,x.priorPositiveACE⟩
def afterPayment (x : InsuredFirm) (us ca : Amount) : Firm :=
 let f:=stable ⟨.operating,false⟩
 let c:=f.company
 {f with company:={c with
   federalAdjustment:=us.notExcluded+us.interestIncome,
   stateAdjustmentBeforeSourcing:=ca.notExcluded+ca.interestIncome,
   state:={c.state with
    priorACEIncrease:=x.priorPositiveACE,
    aceDifferenceAfterSourcing:=beforeACE (taxesOnLife x ca)}}}
structure InsurerPaid where
 usReceipt : Amount
 caReceipt : Amount
 aceAddBack : Int × Int
 result : CompanyResult
 deriving Repr,ToJson
def deathReturn (x : InsuredFirm) : Except String InsurerPaid := do
 let a:=x.policy
 if !x.verifiedSingleLocalOrdinaryFirmAsInExample || !complete a || !test a || a.died.year != 2025 ||
    !a.owner.ownerBusinessOrRelatedIsBeneficiary || a.lifeProceeds≥10000000 then
   throw "Check both issue dates, contract status, ACE basis, California allocation and all company facts"
 let us:=proceeds .federal a
 let ca:=proceeds .corporateCA a
 let ace:=plusACE (taxesOnLife x ca)
 let r ← corporation (afterPayment x us ca)
 if r.tax.caBeforeLoss≠100000+ca.notExcluded+ca.interestIncome ||
    r.tax.california.amti≠r.tax.caBeforeLoss+ace.2 then
    throw "Check Schedule P and ACE, including any other policy adjustments"
 return ⟨us,ca,ace,r⟩

def groupBenefit (day : Nat) (consent : Bool) : InsuredFirm := ⟨employer day consent,true,80000,0⟩
def lifeAmounts (day : Nat) (consent : Bool) := (deathReturn (groupBenefit day consent)).toOption.map fun p =>
 let r:=p.result.tax
 (p.usReceipt.excluded,p.caReceipt.excluded,p.aceAddBack,r.california.regular,
    r.california.amt,r.federal.netTax,r.california.tax,r.netTax)
end TaxLaw.ProtectedLaw
