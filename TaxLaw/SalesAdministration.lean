import TaxLaw.StoreRecords
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights Procedure
deriving instance Repr, ToJson, FromJson for TraderRights.Inspection

inductive SalesAgency where
  | administer (salesAndUsePart : Bool)
  | grocer (retail taxableGoods exemptFood : Bool)
  | officers (neededForEfficientAdministration delegationOfBoardDuty : Bool)
  | audit (q : TraderRights.Inspection) (returnFiled : Bool)
  | notice (requiredHere otherSpecificServiceRequired properBoardCertificateOfMailOrService : Bool)
  | tip (underpaymentIdentified employedOrContractedByTaxAgency : Bool) (taxCentsCollected : Nat)
  | program (effective commenced : Date)
  deriving Repr, FromJson, ToJson

inductive AdministrativeRule where
  | noPowerHere
  | mustEnforceMayRegulateAndLimitRetroactivity
  | prescribeSimplifiedMethodsAndApplyEqually
  | mayEmployOrDelegate (staff delegated : Bool)
  | keepRequiredPapers
  | mayExamineAndInvestigate (verifyFiledReturnElseDetermineTax : Bool)
  | mayRequirePurchaserAddressPriceDateAndOtherData (due : Option Date)
  | service (mailOrServeInPerson certificatePrimaFacieEvidence : Bool)
  | maximumFromAppropriation (cents : Nat)
  | reportToLegislature (trackContactsThrough reportContactsCollectionsRewardsAndCostsBy : Date)
  deriving Repr, DecidableEq, ToJson

def boardPowers (k : String) : ProcedureRule SalesAgency AdministrativeRule
  | .administer covered => do
    guard (k=="7051")
    return .onlyWhen covered .noPowerHere .mustEnforceMayRegulateAndLimitRetroactivity
  | .grocer retail taxable exempt => do
    guard (k=="7051.5")
    return .onlyWhen (retail && taxable && exempt) .noPowerHere .prescribeSimplifiedMethodsAndApplyEqually
  | .officers staff delegation => do
    guard (k=="7052")
    return .onlyWhen (staff || delegation) .noPowerHere (.mayEmployOrDelegate staff delegation)
  | .audit x filed => do
    if k=="7053" then
      return .onlyWhen (x.seller || x.retailer6015b || x.consumesInStateFromRetailer)
        .noPowerHere .keepRequiredPapers
    if k=="7054" then
      return ⟨x.seller || x.liableUse,!x.examinerBoardOrAuthorizedInWriting,.noPowerHere,
        .mayExamineAndInvestigate filed,.noPowerHere⟩
    guard (k=="7055" && !x.requiredOn.any (fun d => !d.valid))
    return .onlyWhen x.hasUseTaxSaleInformation .noPowerHere
      (.mayRequirePurchaserAddressPriceDateAndOtherData x.requiredOn)
  | .notice requiredHere special certificate => do
    guard (k=="7058")
    return .onlyWhen requiredHere .noPowerHere (.service (!special) certificate)
  | .tip identified worksForAgency collected => do
    guard (k=="7060")
    return ⟨identified,worksForAgency,.noPowerHere,.maximumFromAppropriation (collected/10),.noPowerHere⟩
  | .program effective commenced => do
    guard (k=="7060" && effective.valid && commenced.valid)
    let start := later effective (some commenced)
    return .onlyWhen true .noPowerHere (.reportToLegislature (months start 24) (months start 30))

def recordsForBuyer (authorized : Bool) : SalesAgency :=
  .audit ⟨false,false,true,true,authorized,true,some ⟨2025,8,18⟩⟩ false

theorem recordkeeping_does_not_confer_inspection_power :
  resolve (boardPowers "7053") (recordsForBuyer false)=some .keepRequiredPapers ∧
  resolve (boardPowers "7054") (recordsForBuyer false)=some .noPowerHere ∧
  resolve (boardPowers "7054") (recordsForBuyer true)=some (.mayExamineAndInvestigate false) :=
  by decide +kernel

theorem largest_whole_cent_reward (n : Nat) :
  10*(n/10)≤n ∧ n<10*(n/10+1) ∧
  resolve (boardPowers "7060") (.tip true true n)=some .noPowerHere := by
  exact ⟨by omega,by omega,rfl⟩

theorem administration_powers (k : String) (x : SalesAgency) (v : AdministrativeRule) :
    resolve (boardPowers k) x=some v ↔ permits (boardPowers k) x v :=
  prescribed_effect (boardPowers k) x v
end TaxLaw.ReturnsAndCollectionLaw
