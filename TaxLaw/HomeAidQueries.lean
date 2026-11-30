import TaxLaw.HousingAssistanceYear

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DwellingAidTest where
  | title20501 (facts : Postponement.Program)
  | cross20502 (facts : Bool)
  | claimant20503 (facts : HomePeople)
  | claimant20504 (facts : HomePeople)
  | claimant20505 (facts : HomePeople)
  | claimant20506 (facts : HomePeople)
  | claimant20507 (facts : HomePeople)
  | home20508 (facts : Postponement.DwellingPlace)
  | boat20508 (facts : Postponement.DwellingPlace)
  | occupy20509 (facts : Postponement.Let)
  | payment20510 (facts : RentClaim)
  | family20511 (facts : SharedBill)
  | accrued20512 (facts : Postponement.Accrual)
  | partial20513 (facts : RentClaim)
  | threshold20514 (facts : Postponement.Assistance)
  | both20541 (facts : AidChoice)
  | who20542 (facts : Postponement.HouseholdEntitlement)
  | owners20543 (facts : Postponement.Assistance)
  | tenants20544 (facts : Postponement.Assistance)
  | offset20561 (facts : Postponement.AssistanceMoney)
  | waiver20562 (facts : PaidOrWaived)
  | time20563 (facts : AidDates)
  | priority20564 (facts : Postponement.AssistanceMoney × Bool)
  deriving Repr, ToJson, FromJson

def aidByLine : DwellingAidTest → Plan Effect
  | .title20501 x => ⟨"20501",programNameRows .assistance x⟩
  | .cross20502 x => ⟨"20502",[citedPartsRows .assistance x]⟩
  | .claimant20503 x => ⟨"20503",homeIncomeRows x⟩
  | .claimant20504 x => ⟨"20504",dwellingIncomeRows x⟩
  | .claimant20505 x => ⟨"20505",seniorRows x⟩
  | .claimant20506 x => ⟨"20506",memberRows x⟩
  | .claimant20507 x => ⟨"20507",absenceRows x⟩
  | .home20508 x => ⟨"20508",houseRows x⟩
  | .boat20508 x => ⟨"20508.1",floatingRows x⟩
  | .occupy20509 x => ⟨"20509",renterRows x⟩
  | .payment20510 x => ⟨"20510",rentPaidRows x⟩
  | .family20511 x => ⟨"20511",ownersHelpRows x⟩
  | .accrued20512 x => ⟨"20512",billAccruedRows x⟩
  | .partial20513 x => ⟨"20513",partRentRows x⟩
  | .threshold20514 x => ⟨"20514",assistCapRows x⟩
  | .both20541 x => ⟨"20541",assistChoiceRows x⟩
  | .who20542 x => ⟨"20542",recipientRows x⟩
  | .owners20543 x => ⟨"20543",assistOwnerRows x⟩
  | .tenants20544 x => ⟨"20544",assistTenantRows x⟩
  | .offset20561 x => ⟨"20561",boardOffsetRows x⟩
  | .waiver20562 x => ⟨"20562",waiverRows x⟩
  | .time20563 x => ⟨"20563",assistDateRows x⟩
  | .priority20564 x => ⟨"20564",lienOffsetRows x⟩

def homeOwnerAidRule := readPlan aidByLine
theorem homeOwnerAid_cases (k : String) (x : DwellingAidTest) (v : Judgments Effect) :
    resolve (homeOwnerAidRule k) x = some v ↔ permits (homeOwnerAidRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
