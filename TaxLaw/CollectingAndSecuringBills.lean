import TaxLaw.CountyBooksAndBills
import TaxLaw.SecurityForUnsecuredRoll
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CountyBillChannelsQuestion where
  | ca2503x2 (facts : TaxInstrument)
  | ca2509 (facts : TaxInstrument)
  | ca2510 (facts : TaxInstrument)
  | ca2505 (facts : TaxInstrument)
  | ca2511x1 (facts : PropertyCard)
  | ca2512 (facts : BillArrival)
  | ca2513 (facts : BillArrival)
  | ca2514 (facts : CountyPostponement)
  | ca2515 (facts : CountyPostponement)
  deriving Repr, ToJson, FromJson

def countyBillChannelsPlan : CountyBillChannelsQuestion → Plan RegionalEffect
  | .ca2503x2 x => instrumentRows "2503.2" x
  | .ca2509 x => instrumentRows "2509" x
  | .ca2510 x => instrumentRows "2510" x
  | .ca2505 x => instrumentRows "2505" x
  | .ca2511x1 x => cardTenderRows "2511.1" x
  | .ca2512 x => arrivalRows "2512" x
  | .ca2513 x => arrivalRows "2513" x
  | .ca2514 x => postponementRecordRows "2514" x
  | .ca2515 x => postponementRecordRows "2515" x

abbrev countyBillChannelsRule := readPlan countyBillChannelsPlan
theorem countyBillChannels_cases (key : String) (x : CountyBillChannelsQuestion) (v : Judgments RegionalEffect) :
    resolve (countyBillChannelsRule key) x = some v ↔ permits (countyBillChannelsRule key) x v :=
  prescribed_effect _ _ _

inductive CountyBillPreparationQuestion where
  | ca2601 (facts : TaxRollCopy)
  | ca2609 (facts : TaxRollCopy)
  | ca2611 (facts : RollBill)
  | ca2611x2 (facts : RollBill)
  | ca2611x6 (facts : RollBill)
  | ca2612x5 (facts : RollBill)
  | ca2615 (facts : RollBill)
  | ca2615x6 (facts : RollBill)
  | ca2910x5 (facts : RollBill)
  | ca2913 (facts : RollBill)
  | ca2611x5 (facts : TaxLaw.BillPayment.Difference × Bool)
  | ca2611x7 (facts : ConsolidatedBill)
  | ca2616 (facts : AuditorSettlement)
  | ca2623 (facts : AuditorSettlement)
  | ca2626 (facts : AuditorSettlement)
  | ca2627 (facts : AuditorSettlement)
  deriving Repr, ToJson, FromJson

def countyBillPreparationPlan : CountyBillPreparationQuestion → Plan RegionalEffect
  | .ca2601 x => auditorCopyRows "2601" x
  | .ca2609 x => auditorCopyRows "2609" x
  | .ca2611 x => rollBillRows "2611" x
  | .ca2611x2 x => rollBillRows "2611.2" x
  | .ca2611x6 x => rollBillRows "2611.6" x
  | .ca2612x5 x => rollBillRows "2612.5" x
  | .ca2615 x => rollBillRows "2615" x
  | .ca2615x6 x => rollBillRows "2615.6" x
  | .ca2910x5 x => rollBillRows "2910.5" x
  | .ca2913 x => rollBillRows "2913" x
  | .ca2611x5 x => cashDifferenceRows "2611.5" x
  | .ca2611x7 x => consolidatedBillRows "2611.7" x
  | .ca2616 x => auditorSettlementRows "2616" x
  | .ca2623 x => auditorSettlementRows "2623" x
  | .ca2626 x => auditorSettlementRows "2626" x
  | .ca2627 x => auditorSettlementRows "2627" x

abbrev countyBillPreparationRule := readPlan countyBillPreparationPlan
theorem countyBillPreparation_cases (key : String) (x : CountyBillPreparationQuestion) (v : Judgments RegionalEffect) :
    resolve (countyBillPreparationRule key) x = some v ↔ permits (countyBillPreparationRule key) x v :=
  prescribed_effect _ _ _

inductive UnsecuredBillEnforcementQuestion where
  | ca2910x1 (facts : UnsecuredBillClock)
  | ca2922 (facts : UnsecuredBillClock)
  | ca2922x5 (facts : UnsecuredBillClock)
  | ca2951 (facts : UnsecuredProcess)
  | ca2953 (facts : UnsecuredProcess)
  | ca2954 (facts : UnsecuredProcess)
  | ca2958 (facts : UnsecuredProcess)
  | ca3006 (facts : EarlyUnsecuredSuit)
  | ca3101 (facts : UnsecuredCertificate)
  | ca3107 (facts : UnsecuredCertificate)
  | ca3205 (facts : UnsecuredCertificate)
  deriving Repr, ToJson, FromJson

def unsecuredBillEnforcementPlan : UnsecuredBillEnforcementQuestion → Plan RegionalEffect
  | .ca2910x1 x => unsecuredBillRows "2910.1" x
  | .ca2922 x => unsecuredBillRows "2922" x
  | .ca2922x5 x => unsecuredBillRows "2922.5" x
  | .ca2951 x => unsecuredProcessRows "2951" x
  | .ca2953 x => unsecuredProcessRows "2953" x
  | .ca2954 x => unsecuredProcessRows "2954" x
  | .ca2958 x => unsecuredProcessRows "2958" x
  | .ca3006 x => earlySuitRows "3006" x
  | .ca3101 x => unsecuredCertificateRows "3101" x
  | .ca3107 x => unsecuredCertificateRows "3107" x
  | .ca3205 x => unsecuredCertificateRows "3205" x

abbrev unsecuredBillEnforcementRule := readPlan unsecuredBillEnforcementPlan
theorem unsecuredBillEnforcement_cases (key : String) (x : UnsecuredBillEnforcementQuestion) (v : Judgments RegionalEffect) :
    resolve (unsecuredBillEnforcementRule key) x = some v ↔ permits (unsecuredBillEnforcementRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
