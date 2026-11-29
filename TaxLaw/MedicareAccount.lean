import TaxLaw.PreviousMedicalYear
namespace TaxLaw.ProtectedLaw
open Lean
open HealthPay
deriving instance Repr,ToJson,FromJson for Advantage
deriving instance Repr,ToJson for MSA
structure AdvantageTerms where
 archer220d : Bool
 designated : Bool
 restrictedToHHSAndOwnTrusteeTransfers : Bool
 instrumentAllowsSuchTransfersInAndOut : Bool
 plan1859b3 : Bool
 reportYear : Nat
 closeYearFMV : Nat
 deriving Repr,ToJson,FromJson
inductive ReportAndTerms
 | reportAsPrescribedHolderFMVAndLatestDayIgnore220d2CAndIJ (fmv latest : Nat)
 deriving Repr,ToJson,DecidableEq
def terms138 (x : AdvantageTerms) : Option ReportAndTerms :=
 if x.archer220d && x.designated && x.restrictedToHHSAndOwnTrusteeTransfers &&
     x.instrumentAllowsSuchTransfersInAndOut && x.plan1859b3 then
    some (.reportAsPrescribedHolderFMVAndLatestDayIgnore220d2CAndIJ x.closeYearFMV ((x.reportYear+1)*10000+131)) else none
theorem qualifying_account (x : AdvantageTerms) (v : ReportAndTerms) :
 terms138 x=some v ↔
 x.designated ∧ x.archer220d ∧ x.instrumentAllowsSuchTransfersInAndOut ∧
 x.plan1859b3 ∧ x.restrictedToHHSAndOwnTrusteeTransfers ∧
 v=.reportAsPrescribedHolderFMVAndLatestDayIgnore220d2CAndIJ x.closeYearFMV ((x.reportYear+1)*10000+131) := by
 simp [terms138];grind
inductive UseOfPayment
 | care (qualified220 : Bool) (ofHolder : Bool)
 | errorToHHSPremiumAndItsNetIncome
 | trustee (anotherAdvantageOfSameHolder : Bool)
 | other
 deriving Repr,ToJson,FromJson
structure PaidMSA where
 useFor : UseOfPayment
 cash : Nat
 distributedPropertyAtCurrentValue : Nat
 onOrAfterDisabled72m7OrDied : Bool
 deriving Repr,ToJson,FromJson
def exception138 : UseOfPayment → Bool
 | .care q o => q && o
 | .errorToHHSPremiumAndItsNetIncome => true
 | .trustee t => t
 | .other => false
def countedMSA (x : PaidMSA) : Nat × Nat :=
 let amount:=x.cash+x.distributedPropertyAtCurrentValue
 if exception138 x.useFor then (0,0)
 else if x.onOrAfterDisabled72m7OrDied then (0,amount) else (amount,0)
theorem which_payment (x : PaidMSA) (v : Nat × Nat) :
 some (countedMSA x)=some v ↔
 (v.1+v.2 = if x.useFor matches .care true true | .errorToHHSPremiumAndItsNetIncome | .trustee true
             then 0 else x.cash+x.distributedPropertyAtCurrentValue) ∧
 (if x.onOrAfterDisabled72m7OrDied then v.1=0 else v.2=0) := by
 rcases v with ⟨a,b⟩
 cases h : x.useFor <;> simp [countedMSA,exception138,h] <;> grind
-- Disjoint payment portions for one holder and tax year.
structure YearMSA where
 qualified : Bool
 priorDecemberBalances : List Nat
 deductibleJanuary1 : Nat
 hhsEligible : Nat
 spouse220f8A : Bool
 receipts : List PaidMSA
 deriving Repr,ToJson,FromJson
def priorPart (x : YearMSA) := (x.receipts.map (fun r => (countedMSA r).1)).sum
def exemptPart (x : YearMSA) := (x.receipts.map (fun r => (countedMSA r).2)).sum
def assembledMSA (x : YearMSA) : Advantage :=
 ⟨x.qualified,x.priorDecemberBalances.sum,x.deductibleJanuary1,x.hhsEligible,
      priorPart x,exemptPart x,x.spouse220f8A⟩
def annualMSA (x : YearMSA) := if x.qualified then some (statement (assembledMSA x)) else none
theorem single_deductible (x : YearMSA) (v : MSA) :
 annualMSA x=some v ↔ x.qualified ∧
 match v with
 | .spouseUnder220 => x.spouse220f8A=true
 | .reportByJan31 subsidy inclusion tenths =>
   x.spouse220f8A=false ∧ subsidy=x.hhsEligible ∧ inclusion=priorPart x+exemptPart x ∧
   tenths + min (5*priorPart x) (5*x.priorDecemberBalances.sum-3*x.deductibleJanuary1)=5*priorPart x := by
 cases v <;> simp [annualMSA,assembledMSA,statement,extraTax] <;> grind
def memberOfPlan (holder : Bool) : YearMSA :=
 ⟨true,[1200,1100],3000,1050,false,[⟨.care true holder,600,400,false⟩,
   ⟨.trustee true,350,0,false⟩,⟨.other,65,0,true⟩]⟩
end TaxLaw.ProtectedLaw
