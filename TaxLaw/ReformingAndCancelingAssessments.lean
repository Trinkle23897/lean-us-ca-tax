import TaxLaw.ReassigningParcelPayments
import TaxLaw.EscapePrincipalAndInterest
import TaxLaw.ParcelInAdministration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalRollChangesQuestion where
  | ca4804 (facts : RollDelegation)
  | ca4806 (facts : HistoricLevy)
  | ca4808 (facts : ParcelDeclaration)
  | ca4831 (facts : RollAdjustment)
  | ca4836 (facts : RollAdjustment)
  | ca4836x5 (facts : RollAdjustment)
  | ca4838 (facts : RollAdjustment)
  | ca4840 (facts : RollAdjustment)
  | ca4842 (facts : California.Date × California.Date × California.Date × Nat × Bool)
  | ca4833x1 (facts : AppealPenalty)
  | ca4985x3 (facts : AppealPenalty)
  | ca4985x5 (facts : AppealPenalty)
  | ca4837x5 (facts : EscapeTaxPlan)
  deriving Repr, ToJson, FromJson

def localRollChangesPlan : LocalRollChangesQuestion → Plan RegionalEffect
  | .ca4804 x => delegationOnRoll "4804" x
  | .ca4806 x => historicRefundBar "4806" x
  | .ca4808 x => declarationRows "4808" x
  | .ca4831 x => adjustmentRows "4831" x
  | .ca4836 x => adjustmentRows "4836" x
  | .ca4836x5 x => adjustmentRows "4836.5" x
  | .ca4838 x => adjustmentRows "4838" x
  | .ca4840 x => adjustmentRows "4840" x
  | .ca4842 x => republicationRows "4842" x
  | .ca4833x1 x => appealPenaltyRows "4833.1" x
  | .ca4985x3 x => appealPenaltyRows "4985.3" x
  | .ca4985x5 x => appealPenaltyRows "4985.5" x
  | .ca4837x5 x => escapePlanRows "4837.5" x

abbrev localRollChangesRule := readPlan localRollChangesPlan
theorem localRollChanges_cases (key : String) (x : LocalRollChangesQuestion) (v : Judgments RegionalEffect) :
    resolve (localRollChangesRule key) x = some v ↔ permits (localRollChangesRule key) x v :=
  prescribed_effect _ _ _

inductive WrongParcelRecoveryQuestion where
  | ca4911 (facts : MiscreditedPayment)
  | ca4911x1 (facts : MiscreditedPayment)
  | ca4913 (facts : MiscreditedPayment)
  | ca4920 (facts : MiscreditedPayment)
  | ca4922 (facts : MiscreditedPayment)
  | ca4947 (facts : CorrectedRelevy)
  | ca4948 (facts : CorrectedRelevy)
  deriving Repr, ToJson, FromJson

def wrongParcelRecoveryPlan : WrongParcelRecoveryQuestion → Plan RegionalEffect
  | .ca4911 x => miscreditRows "4911" x
  | .ca4911x1 x => miscreditRows "4911.1" x
  | .ca4913 x => miscreditRows "4913" x
  | .ca4920 x => miscreditRows "4920" x
  | .ca4922 x => miscreditRows "4922" x
  | .ca4947 x => relevyRows "4947" x
  | .ca4948 x => relevyRows "4948" x

abbrev wrongParcelRecoveryRule := readPlan wrongParcelRecoveryPlan
theorem wrongParcelRecovery_cases (key : String) (x : WrongParcelRecoveryQuestion) (v : Judgments RegionalEffect) :
    resolve (wrongParcelRecoveryRule key) x = some v ↔ permits (wrongParcelRecoveryRule key) x v :=
  prescribed_effect _ _ _

inductive LocalChargeReliefQuestion where
  | ca4985x05 (facts : ConstructionStay)
  | ca4985x1 (facts : OfficerLevyError)
  | ca4985 (facts : OfficerLevyError)
  | ca4985x2 (facts : TaxLaw.RollRepair.LocalEvent)
  | ca4986 (facts : LevyCancellation)
  | ca4986x8 (facts : LevyCancellation)
  | ca5011 (facts : LevyCancellation)
  deriving Repr, ToJson, FromJson

def localChargeReliefPlan : LocalChargeReliefQuestion → Plan RegionalEffect
  | .ca4985x05 x => constructionStayRows "4985.05" x
  | .ca4985x1 x => officerChargeRows "4985.1" x
  | .ca4985 x => officerChargeRows "4985" x
  | .ca4985x2 x => delinquencyWaiverRows "4985.2" x
  | .ca4986 x => levyCancellationRows "4986" x
  | .ca4986x8 x => levyCancellationRows "4986.8" x
  | .ca5011 x => levyCancellationRows "5011" x

abbrev localChargeReliefRule := readPlan localChargeReliefPlan
theorem localChargeRelief_cases (key : String) (x : LocalChargeReliefQuestion) (v : Judgments RegionalEffect) :
    resolve (localChargeReliefRule key) x = some v ↔ permits (localChargeReliefRule key) x v :=
  prescribed_effect _ _ _

inductive EscheatAndPublicLandQuestion where
  | ca4986x5 (facts : EscheatedParcel)
  | ca4986x6 (facts : EscheatedParcel)
  | ca4991 (facts : DefaultCancellation)
  | ca4992 (facts : DefaultCancellation)
  | ca5029 (facts : PublicLandPatent)
  | ca5061 (facts : PublicLandPatent)
  | ca5062 (facts : PublicLandPatent)
  | ca5063 (facts : PublicLandPatent)
  deriving Repr, ToJson, FromJson

def escheatAndPublicLandPlan : EscheatAndPublicLandQuestion → Plan RegionalEffect
  | .ca4986x5 x => escheatRows "4986.5" x
  | .ca4986x6 x => escheatRows "4986.6" x
  | .ca4991 x => defaultCancellationRows "4991" x
  | .ca4992 x => defaultCancellationRows "4992" x
  | .ca5029 x => patentRows "5029" x
  | .ca5061 x => patentRows "5061" x
  | .ca5062 x => patentRows "5062" x
  | .ca5063 x => patentRows "5063" x

abbrev escheatAndPublicLandRule := readPlan escheatAndPublicLandPlan
theorem escheatAndPublicLand_cases (key : String) (x : EscheatAndPublicLandQuestion) (v : Judgments RegionalEffect) :
    resolve (escheatAndPublicLandRule key) x = some v ↔ permits (escheatAndPublicLandRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
