import TaxLaw.DemandsUponRedemption
import TaxLaw.RedeemingInInstallments
import TaxLaw.RedemptionRegisters
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CountyPartitionOfParcelsQuestion where
  | ca2801 (facts : SeparateTitle)
  | ca2802 (facts : SeparateTitle)
  | ca4131 (facts : SeparateTitle)
  | ca4132 (facts : SeparateTitle)
  | ca2821 (facts : PartitionFiling)
  | ca4151 (facts : PartitionFiling)
  | ca2823 (facts : PartitionSurvey)
  | ca4153 (facts : PartitionSurvey)
  deriving Repr, ToJson, FromJson

def countyPartitionOfParcelsPlan : CountyPartitionOfParcelsQuestion → Plan RegionalEffect
  | .ca2801 x => dividedTitleRows "2801" x
  | .ca2802 x => dividedTitleRows "2802" x
  | .ca4131 x => dividedTitleRows "4131" x
  | .ca4132 x => dividedTitleRows "4132" x
  | .ca2821 x => partitionFilingRows "2821" x
  | .ca4151 x => partitionFilingRows "4151" x
  | .ca2823 x => partitionSurveyRows "2823" x
  | .ca4153 x => partitionSurveyRows "4153" x

abbrev countyPartitionOfParcelsRule := readPlan countyPartitionOfParcelsPlan
theorem countyPartitionOfParcels_cases (key : String) (x : CountyPartitionOfParcelsQuestion) (v : Judgments RegionalEffect) :
    resolve (countyPartitionOfParcelsRule key) x = some v ↔ permits (countyPartitionOfParcelsRule key) x v :=
  prescribed_effect _ _ _

inductive ParcelLevyAndRedemptionQuestion where
  | ca2811 (facts : PartitionBill)
  | ca2825 (facts : PartitionBill)
  | ca2826 (facts : PartitionBill)
  | ca4141 (facts : PartitionBill)
  | ca4154 (facts : PartitionBill)
  | ca4155 (facts : PartitionBill)
  | ca4156 (facts : PartitionBill)
  | ca4157 (facts : PartitionBill)
  | ca4102 (facts : PartitionBill)
  | ca4103 (facts : PartitionBill)
  deriving Repr, ToJson, FromJson

def parcelLevyAndRedemptionPlan : ParcelLevyAndRedemptionQuestion → Plan RegionalEffect
  | .ca2811 x => pieceTotals "2811" x
  | .ca2825 x => pieceTotals "2825" x
  | .ca2826 x => pieceTotals "2826" x
  | .ca4141 x => pieceTotals "4141" x
  | .ca4154 x => pieceTotals "4154" x
  | .ca4155 x => pieceTotals "4155" x
  | .ca4156 x => pieceTotals "4156" x
  | .ca4157 x => pieceTotals "4157" x
  | .ca4102 x => defaultPriceRows "4102" x
  | .ca4103 x => defaultPriceRows "4103" x

abbrev parcelLevyAndRedemptionRule := readPlan parcelLevyAndRedemptionPlan
theorem parcelLevyAndRedemption_cases (key : String) (x : ParcelLevyAndRedemptionQuestion) (v : Judgments RegionalEffect) :
    resolve (parcelLevyAndRedemptionRule key) x = some v ↔ permits (parcelLevyAndRedemptionRule key) x v :=
  prescribed_effect _ _ _

inductive ContactAndCorrectionQuestion where
  | ca3704x7 (facts : ResidentSale)
  | ca4112 (facts : ResidentSale)
  | ca4114 (facts : ShortRedemption)
  | ca4115 (facts : ShortRedemption)
  deriving Repr, ToJson, FromJson

def contactAndCorrectionPlan : ContactAndCorrectionQuestion → Plan RegionalEffect
  | .ca3704x7 x => residentSaleRows "3704.7" x
  | .ca4112 x => residentSaleRows "4112" x
  | .ca4114 x => shortSaleRows "4114" x
  | .ca4115 x => shortSaleRows "4115" x

abbrev contactAndCorrectionRule := readPlan contactAndCorrectionPlan
theorem contactAndCorrection_cases (key : String) (x : ContactAndCorrectionQuestion) (v : Judgments RegionalEffect) :
    resolve (contactAndCorrectionRule key) x = some v ↔ permits (contactAndCorrectionRule key) x v :=
  prescribed_effect _ _ _

inductive PlanForParcelRedemptionQuestion where
  | ca4143 (facts : PartialTender)
  | ca4186 (facts : RedemptionInstallment)
  | ca4216 (facts : RedemptionInstallment)
  | ca4217 (facts : RedemptionInstallment)
  | ca4218 (facts : RedemptionInstallment)
  | ca4220 (facts : RedemptionInstallment)
  | ca4221 (facts : RedemptionInstallment)
  | ca4225 (facts : RedemptionInstallment)
  | ca4222x5 (facts : PlanDisasterYear)
  deriving Repr, ToJson, FromJson

def planForParcelRedemptionPlan : PlanForParcelRedemptionQuestion → Plan RegionalEffect
  | .ca4143 x => partialTenderRows "4143" x
  | .ca4186 x => installmentRedemptionRows "4186" x
  | .ca4216 x => installmentRedemptionRows "4216" x
  | .ca4217 x => installmentRedemptionRows "4217" x
  | .ca4218 x => installmentRedemptionRows "4218" x
  | .ca4220 x => installmentRedemptionRows "4220" x
  | .ca4221 x => installmentRedemptionRows "4221" x
  | .ca4225 x => installmentRedemptionRows "4225" x
  | .ca4222x5 x => disasterInstallmentRows "4222.5" x

abbrev planForParcelRedemptionRule := readPlan planForParcelRedemptionPlan
theorem planForParcelRedemption_cases (key : String) (x : PlanForParcelRedemptionQuestion) (v : Judgments RegionalEffect) :
    resolve (planForParcelRedemptionRule key) x = some v ↔ permits (planForParcelRedemptionRule key) x v :=
  prescribed_effect _ _ _

inductive PropertyPaymentRecordsQuestion where
  | ca2781x5 (facts : DuplicateBill)
  | ca2852 (facts : AbstractRoll)
  | ca2855 (facts : AbstractRoll)
  | ca4377 (facts : AbstractRoll)
  | ca4104 (facts : RedemptionCertificate)
  | ca4105x2 (facts : RedemptionCertificate)
  | ca4106 (facts : RedemptionCertificate)
  | ca4109 (facts : RedemptionCertificate)
  | ca4109x5 (facts : RedemptionCertificate)
  | ca4108 (facts : CollectionAudit)
  | ca4108x5 (facts : CollectionAudit)
  deriving Repr, ToJson, FromJson

def propertyPaymentRecordsPlan : PropertyPaymentRecordsQuestion → Plan RegionalEffect
  | .ca2781x5 x => duplicateBillRows "2781.5" x
  | .ca2852 x => abstractRollRows "2852" x
  | .ca2855 x => abstractRollRows "2855" x
  | .ca4377 x => abstractRollRows "4377" x
  | .ca4104 x => redemptionCertificateRows "4104" x
  | .ca4105x2 x => redemptionCertificateRows "4105.2" x
  | .ca4106 x => redemptionCertificateRows "4106" x
  | .ca4109 x => redemptionCertificateRows "4109" x
  | .ca4109x5 x => redemptionCertificateRows "4109.5" x
  | .ca4108 x => collectionAuditRows "4108" x
  | .ca4108x5 x => collectionAuditRows "4108.5" x

abbrev propertyPaymentRecordsRule := readPlan propertyPaymentRecordsPlan
theorem propertyPaymentRecords_cases (key : String) (x : PropertyPaymentRecordsQuestion) (v : Judgments RegionalEffect) :
    resolve (propertyPaymentRecordsRule key) x = some v ↔ permits (propertyPaymentRecordsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
