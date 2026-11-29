import TaxLaw.KindsOfLoss
namespace TaxLaw.DamageLaw
open Lean
open Disaster
-- Within §165(g). Special issuer, holder and statutory overrides
-- (§271, §582 and §§1242-44) must be processed before deduction.
def isSecurity : Instrument → Prop
 | .other=>False
 | .debt a b=>a ∧ b
 | _=>True
theorem eligible_form (x : Instrument) : security x ↔ isSecurity x := by cases x <;>simp [security,isSecurity]
theorem active_sales (x : Receipts) (v : Bool) :
 some (substantial x)=some v ↔
 (v ↔ x.allOtherActive+x.ordinaryEmployeeRent+x.deferredOperatingAssetPriceInterest>
    9*(x.passiveRoyaltiesOtherRentsDividendsOtherInterestAnnuities+x.gainsOnStockAndSecurities)) := by
 simp [substantial,active,ExclusionLaw.sameAnswer v];omega
theorem final_day (x : Worthless) (v : Option California.Date) :
 some (deemedCapitalSale x)=some v ↔
 if x.capitalAndBecameWorthlessThisYear ∧ security x.instrument ∧
   (x.taxpayerDomesticCorporation → x.directOwnership1504a2 → ¬substantial x.allYears)
 then v=some x.taxYearLastDay else v=none := by
 simp [deemedCapitalSale];grind
theorem protection_required (x : RegistrationRule) (v : Bool × Bool × Bool) :
 some (registeredResult x)=some v ↔
 (v.1 ↔ x.guardsAgainstOtherUSDelivery ∧ (x.prescribedReports ∨ x.promptlySurrenderedForRegisteredReplacement ∨
    x.registeredBrokerDealerOrdinarySaleToCustomers ∨ x.foreignBusiness)) ∧
 (v.2.1 ↔ v.1 ∧ x.exemptingRegulationApplies) ∧
 (¬v.2.2 ↔ ¬x.required163f2 ∨ x.registeredUnder163f ∨ x.issuanceSubjectTo4701 ∨ v.2.1) := by
 rcases v with ⟨a,b,c⟩;simp [registeredResult,regulationPermitted];grind
def subsidiary (n : Nat) : Worthless := ⟨.share,true,true,true,⟨n,6000,2000,7000,3000⟩,⟨2025,12,31⟩⟩
structure Campaign where
 partyOrAnyLevelCommittee : Bool
 groupAttemptsToInfluenceElectionOfElectorsOrPublicCandidates : Bool
 receivedMoneyThingsOfValueOrPromisesIncludingUnenforceable : Bool
 spentMoneyThingsOfValueOrMadePromisesIncludingUnenforceable : Bool
 deriving Repr,FromJson,ToJson
def political (x : Campaign) :=
 x.partyOrAnyLevelCommittee || (x.groupAttemptsToInfluenceElectionOfElectorsOrPublicCandidates &&
 (x.receivedMoneyThingsOfValueOrPromisesIncludingUnenforceable || x.spentMoneyThingsOfValueOrMadePromisesIncludingUnenforceable))
theorem without_electoral_success (x : Campaign) (v : Bool) :
 some (political x)=some v ↔ (v ↔ ¬x.partyOrAnyLevelCommittee →
 x.groupAttemptsToInfluenceElectionOfElectorsOrPublicCandidates ∧
 (x.spentMoneyThingsOfValueOrMadePromisesIncludingUnenforceable ∨ x.receivedMoneyThingsOfValueOrPromisesIncludingUnenforceable)) := by
 simp [political,ExclusionLaw.sameAnswer v];grind
structure Receivable where
 payor : Campaign
 bank581 : Bool
 bank23039 : Bool
 accrualOrdinaryBonaFideSaleOfGoodsOrServices : Bool
 ordinaryAccrualsInAccrualYear : Nat
 ordinaryDueFromPartiesThatYear : Nat
 substantialContinuingCollection : Bool
 deriving Repr,FromJson,ToJson
def committeeDebt (ca : Bool) (x : Receivable) : DebtCost.Political :=
 ⟨political x.payor,if ca then x.bank23039 else x.bank581,
 x.accrualOrdinaryBonaFideSaleOfGoodsOrServices,x.ordinaryAccrualsInAccrualYear,
 x.ordinaryDueFromPartiesThatYear,x.substantialContinuingCollection⟩
def partyBlocks (ca : Bool) (x : Receivable) := DebtCost.partyBan (committeeDebt ca x)
theorem sustained_collection (ca : Bool) (x : Receivable) (v : Bool) :
 some (partyBlocks ca x)=some v ↔ (¬v ↔
 ¬political x.payor ∨ (if ca then x.bank23039=true else x.bank581=true) ∨
 (x.substantialContinuingCollection ∧ x.accrualOrdinaryBonaFideSaleOfGoodsOrServices ∧
 100*x.ordinaryDueFromPartiesThatYear>30*x.ordinaryAccrualsInAccrualYear)) := by
 cases ca <;>simp [partyBlocks,committeeDebt,DebtCost.partyBan,DebtCost.protectedParty,ExclusionLaw.sameAnswer v] <;>grind
def owed (amount : Nat) : Receivable := ⟨⟨false,true,false,true⟩,false,false,true,100000,amount,true⟩
end TaxLaw.DamageLaw
