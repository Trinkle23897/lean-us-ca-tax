import TaxLaw.PoliciesAcrossStates
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Repossession SellerResult)
deriving instance Repr,ToJson,FromJson for Repossession
deriving instance Repr,ToJson for SellerResult
/-- No new loss or bad-debt deduction from the reacquisition
    itself. Give net selling price, debt basis after any previous
    write-down and before restoring bad debt under (d). -/
def repossess (caCorp : Bool) (x : Repossession) :=
 if x.sellerSecuredBySameRealAndReacquiredInSatisfaction || (!caCorp && x.recognizedSellerUnder691Regulation)
 then some (Disposition.repossessionTerms caCorp x) else none
def controlledGain (c : Bool) (p : Repossession) :=
 let received:=p.receiptsOtherThanBuyerDebt-p.alreadyIncludedGain
 if p.yearStart>(if c then 19641231 else 19640902) then
    min received (p.originalNetSellingPrice-(p.originalBasis+p.alreadyIncludedGain+p.reacquiringCost))
 else received
def EquityReturn (c : Bool) (p : Repossession) (v : Option SellerResult) :=
 let heir:=!c && p.recognizedSellerUnder691Regulation
 let ok:=p.sellerSecuredBySameRealAndReacquiredInSatisfaction || heir
 let house:=!c && p.original121ExclusionAndResoldWithinYear
 match v with
 | none=>¬ok
 | some .combineOriginal121Sale=>ok ∧ house
 | some (.reacquired g w b d)=>ok ∧ ¬house ∧ g=controlledGain c p ∧
     w=p.priorBadDebt ∧ d=0 ∧ b=p.residualDebtBasis+g+w+p.reacquiringCost+
        (if heir then p.deduction691cButForThisRule else 0)
theorem debt_basis_to_land (ca : Bool) (p : Repossession) (v : Option SellerResult) :
 some (repossess ca p)=some v ↔ EquityReturn ca p v := by
 have e:Disposition.regained ca p=controlledGain ca p:=by
   simp only [controlledGain,Disposition.regained];grind
 cases v with
 | none=>simp [EquityReturn,repossess]
 | some b=>cases b <;> simp [EquityReturn,repossess,Disposition.repossessionTerms,e] <;>grind
def debtRecovery : Repossession:=⟨true,false,20250101,80000,34000,7000,200000,131000,85000,8000,0,false⟩
theorem secured_resale :
 repossess false debtRecovery=some (.reacquired 28000 8000 128000 0) ∧
 repossess false {debtRecovery with original121ExclusionAndResoldWithinYear:=true}=some .combineOriginal121Sale ∧
 repossess false {debtRecovery with recognizedSellerUnder691Regulation:=true,deduction691cButForThisRule:=1000}=
   some (.reacquired 28000 8000 129000 0) := by decide +kernel
end TaxLaw.ExchangeGainLaw
