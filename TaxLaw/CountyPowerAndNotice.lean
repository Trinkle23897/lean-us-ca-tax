import TaxLaw.MailedNoticesOfParcelSale
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ParcelSalePowerQuestion where
  | ca3691 (facts : SaleAuthority)
  | ca3691x1 (facts : SaleAuthority)
  | ca3691x2 (facts : SaleAuthority)
  | ca3692x4 (facts : RapidHousing)
  | ca3772x5 (facts : RapidHousing)
  deriving Repr, ToJson, FromJson

def parcelSalePowerPlan : ParcelSalePowerQuestion → Plan RegionalEffect
  | .ca3691 x => propertyPowerRows "3691" x
  | .ca3691x1 x => propertyPowerRows "3691.1" x
  | .ca3691x2 x => propertyPowerRows "3691.2" x
  | .ca3692x4 x => communityPurchaseRows "3692.4" x
  | .ca3772x5 x => communityPurchaseRows "3772.5" x

abbrev parcelSalePowerRule := readPlan parcelSalePowerPlan
theorem parcelSalePower_cases (key : String) (x : ParcelSalePowerQuestion) (v : Judgments RegionalEffect) :
    resolve (parcelSalePowerRule key) x = some v ↔ permits (parcelSalePowerRule key) x v :=
  prescribed_effect _ _ _

inductive PublicationOfDefaultsQuestion where
  | ca3351 (facts : DefaultBulletin)
  | ca3352 (facts : DefaultBulletin)
  | ca3371 (facts : DefaultBulletin)
  | ca3372 (facts : DefaultBulletin)
  | ca3361 (facts : DefaultBulletin)
  | ca3362 (facts : DefaultBulletin)
  | ca3363 (facts : CountyAdvertising)
  | ca3373 (facts : CountyAdvertising)
  | ca3381 (facts : CountyAdvertising)
  | ca3382 (facts : CountyAdvertising)
  | ca3385 (facts : CountyAdvertising)
  | ca3702 (facts : CountyAdvertising)
  deriving Repr, ToJson, FromJson

def publicationOfDefaultsPlan : PublicationOfDefaultsQuestion → Plan RegionalEffect
  | .ca3351 x => defaultBulletinRows "3351" x
  | .ca3352 x => defaultBulletinRows "3352" x
  | .ca3371 x => defaultBulletinRows "3371" x
  | .ca3372 x => defaultBulletinRows "3372" x
  | .ca3361 x => defaultBulletinRows "3361" x
  | .ca3362 x => defaultBulletinRows "3362" x
  | .ca3363 x => advertisingRows "3363" x
  | .ca3373 x => advertisingRows "3373" x
  | .ca3381 x => advertisingRows "3381" x
  | .ca3382 x => advertisingRows "3382" x
  | .ca3385 x => advertisingRows "3385" x
  | .ca3702 x => advertisingRows "3702" x

abbrev publicationOfDefaultsRule := readPlan publicationOfDefaultsPlan
theorem publicationOfDefaults_cases (key : String) (x : PublicationOfDefaultsQuestion) (v : Judgments RegionalEffect) :
    resolve (publicationOfDefaultsRule key) x = some v ↔ permits (publicationOfDefaultsRule key) x v :=
  prescribed_effect _ _ _

inductive MailedAuctionConditionsQuestion where
  | ca3365 (facts : NoticeOfSale)
  | ca3701 (facts : NoticeOfSale)
  | ca3704 (facts : NoticeOfSale)
  | ca3799 (facts : NoticeOfSale)
  | ca3375 (facts : PostponedLien)
  | ca3376 (facts : PostponedLien)
  | ca3452 (facts : BidCollection)
  | ca3456 (facts : BidCollection)
  | ca3441 (facts : ParcelDamage)
  deriving Repr, ToJson, FromJson

def mailedAuctionConditionsPlan : MailedAuctionConditionsQuestion → Plan RegionalEffect
  | .ca3365 x => parcelNoticeRows "3365" x
  | .ca3701 x => parcelNoticeRows "3701" x
  | .ca3704 x => parcelNoticeRows "3704" x
  | .ca3799 x => parcelNoticeRows "3799" x
  | .ca3375 x => postponementLienRows "3375" x
  | .ca3376 x => postponementLienRows "3376" x
  | .ca3452 x => failedBidRows "3452" x
  | .ca3456 x => failedBidRows "3456" x
  | .ca3441 x => defaultImpairmentRows "3441" x

abbrev mailedAuctionConditionsRule := readPlan mailedAuctionConditionsPlan
theorem mailedAuctionConditions_cases (key : String) (x : MailedAuctionConditionsQuestion) (v : Judgments RegionalEffect) :
    resolve (mailedAuctionConditionsRule key) x = some v ↔ permits (mailedAuctionConditionsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
