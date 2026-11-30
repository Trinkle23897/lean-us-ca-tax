import TaxLaw.StatuteFormats
import TaxLaw.ApprovedLease
import TaxLaw.CrossStateExempt
import TaxLaw.ExcludedTransfers
import TaxLaw.IndividualRules
import TaxLaw.InterstateBoard
import TaxLaw.Market
import TaxLaw.MarketParticipants
import TaxLaw.MisuseOfRetailCertificates
import TaxLaw.PlatformAct
import TaxLaw.ProfessionalConsumer
import TaxLaw.ProgramPurchase
import TaxLaw.RetailSupply
import TaxLaw.UnitedStatesPurchases

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactShopsInput where
  | readCA_6001 («input» : Nat)
  | readCA_6003 («input» : Nat)
  | readCA_6004 («input» : Nat)
  | readCA_6005 («input» : TaxLaw.Shops.Person)
  | readCA_6006_6 («unusedField1» : Bool) («unusedField2» : Bool) («successfulBid» : Nat)
  | readCA_6009_RTC6009_19652 («input» : TaxLaw.Shops.Movement)
  | readCA_6010_11 («input» : Bool × Bool)
  | readCA_6010_40 («input» : Bool × Bool × Bool)
  | readCA_6010_4 («producersDistributors» : Nat) («partnershipSharesEquipmentStudioPersonnelForMemberProductions» : Bool) («transfersTitle» : Bool)
  | readCA_6010_7 («unusedField1» : Bool) («unusedField2» : Bool) («chemicalToiletRent» : Nat)
  | readCA_6013 («input» : TaxLaw.Shops.Activity)
  | readCA_6016_3 («input» : Bool × Bool × Bool)
  | readCA_6016_5 («input» : TaxLaw.Shops.Utility)
  | readCA_6016_RTC6016_194136 («input» : TaxLaw.Date × Bool × Bool)
  | readCA_6018_4 («input» : TaxLaw.Shops.Encounter)
  | readCA_6018_5 («input» : TaxLaw.Shops.Encounter)
  | readCA_6018_7 («input» : TaxLaw.Shops.Encounter)
  | readCA_6018_8 («input» : TaxLaw.Shops.Encounter)
  | readCA_6019 («input» : Bool × Nat × Nat)
  | readCA_6020 («input» : TaxLaw.Shops.Encounter)
  | readCA_6025 («input» : Nat)
  | readCA_6028 («enactedSeparately» : Bool)
  | readCA_6030 («input» : TaxLaw.Shops.Streamlined)
  | readCA_6040 («input» : Nat)
  | readCA_6043_1 («input» : TaxLaw.Retail.Marketplace × TaxLaw.Shops.Charge × Bool)
  | readCA_6045 («input» : Bool × Bool × Bool)
  | readCA_6263 («installed» : Bool) («authorized» : Bool) («interferedWithProtectedLabel» : Bool)
  | readCA_6384 («input» : TaxLaw.Shops.Authority × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactShopsValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_6028 (value : SourceReading.Decision (Bool × Bool))
  | outCA_6263 (value : SourceReading.Decision (String × Nat × Nat × String))
  deriving Repr, ToJson, DecidableEq

def enactShopsPlan : EnactShopsInput → Plan EnactShopsValue
  | .readCA_6001 x =>
    ⟨"6001",[SingleDecisionsLaw.singleArticle Shops.statute.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6003 x =>
    ⟨"6003",[SingleDecisionsLaw.singleArticle Shops.salesTerm.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6004 x =>
    ⟨"6004",[SingleDecisionsLaw.singleArticle Shops.useTerm.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6005 x =>
    ⟨"6005",[SingleDecisionsLaw.singleArticle Shops.persons.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6006_6 x1 x2 x3 =>
    ⟨"6006.6",[SingleDecisionsLaw.singleArticle Shops.auction.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_6009_RTC6009_19652 x =>
    ⟨"CA:6009@RTC6009.19652",[SingleDecisionsLaw.singleArticle Shops.use25.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6010_11 x =>
    ⟨"6010.11",[SingleDecisionsLaw.singleArticle Shops.commuters.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6010_40 x =>
    ⟨"6010.40",[SingleDecisionsLaw.singleArticle Shops.animal.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6010_4 x1 x2 x3 =>
    ⟨"6010.4",[SingleDecisionsLaw.singleArticle Shops.pooledFilm.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_6010_7 x1 x2 x3 =>
    ⟨"6010.7",[SingleDecisionsLaw.singleArticle Shops.rentalDespiteTax.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_6013 x =>
    ⟨"6013",[SingleDecisionsLaw.singleArticle Shops.trade.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6016_3 x =>
    ⟨"6016.3",[SingleDecisionsLaw.singleArticle Shops.fixtures.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6016_5 x =>
    ⟨"6016.5",[SingleDecisionsLaw.singleArticle Shops.utilities.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6016_RTC6016_194136 x =>
    ⟨"CA:6016@RTC6016.194136",[SingleDecisionsLaw.singleArticle Shops.oldTangible.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6018_4 x =>
    ⟨"6018.4",[SingleDecisionsLaw.singleArticle Shops.chiropractic.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6018_5 x =>
    ⟨"6018.5",[SingleDecisionsLaw.singleArticle Shops.inlays.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6018_7 x =>
    ⟨"6018.7",[SingleDecisionsLaw.singleArticle Shops.hearing.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6018_8 x =>
    ⟨"6018.8",[SingleDecisionsLaw.singleArticle Shops.transitFleet.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6019 x =>
    ⟨"6019",[SingleDecisionsLaw.singleArticle Shops.frequent.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6020 x =>
    ⟨"6020",[SingleDecisionsLaw.singleArticle Shops.diagnosticFilm.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6025 x =>
    ⟨"6025",[SingleDecisionsLaw.singleArticle Shops.streamName.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6028 x =>
    ⟨"6028",[SingleDecisionsLaw.singleArticle Shops.stateLaws.rule .outCA_6028
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6030 x =>
    ⟨"6030",[SingleDecisionsLaw.singleArticle Shops.accord.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6040 x =>
    ⟨"6040",[SingleDecisionsLaw.singleArticle Shops.platformTerm.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6043_1 x =>
    ⟨"6043.1",[SingleDecisionsLaw.singleArticle Shops.chargeByPlatform.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6045 x =>
    ⟨"6045",[SingleDecisionsLaw.singleArticle Shops.register.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6263 x1 x2 x3 =>
    ⟨"6263",[SingleDecisionsLaw.singleArticle Shops.prohibitedLabel.rule .outCA_6263
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_6384 x =>
    ⟨"6384",[SingleDecisionsLaw.singleArticle Shops.improvement.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactShopsRule := readPlan enactShopsPlan
theorem enactShops_cases (k : String) (x : EnactShopsInput) (v : Judgments EnactShopsValue) :
    resolve (enactShopsRule k) x = some v ↔ permits (enactShopsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
