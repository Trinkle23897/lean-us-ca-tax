import TaxLaw.SingleRuleBinding
import TaxLaw.EquipmentRecovery
import TaxLaw.ExciseDisclosures
import TaxLaw.FleetDelivery
import TaxLaw.HarrisKatz
import TaxLaw.Imported
import TaxLaw.Permits
import TaxLaw.RemissionSurcharge
import TaxLaw.RetailSupply
import TaxLaw.SalesDuties
import TaxLaw.SettleDispute
import TaxLaw.SpecialReceipts
import TaxLaw.SupportServices
import TaxLaw.TransportRevenues
import TaxLaw.VolumeReports

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedTradeQuestion where
  | surtaxFundCA32230 («surtax» : Nat) («interest» : Nat) («penalties» : Nat)
  | booksCA32453 («subjectAndNecessary» : Bool) («refusal» : Bool)
  | primaryFundCA32501 («tax» : Nat) («interest» : Nat) («penalties» : Nat)
  | transferCA32502 («controllerOrder» : Bool) («amount» : Nat) («refunds» : Nat)
  | specifiedCA32551 («knowingFalse» : Bool) («refusalInspection» : Bool) («failureBooks» : Bool) («falsification» : Bool)
  | divertCA32553 («taxFreeListedNonbeverage» : Bool) («divertedOrConspiresBeverage» : Bool)
  | otherCA32554 («conviction» : Bool) («separatePenalty» : Bool)
  | felonyCA32555 («felonyConviction» : Bool) («separatePenalty» : Bool)
  | unpaidCA32557 («knowingCoveredConduct» : Bool) («taxValueCents» : Nat) («taxesUnpaid» : Bool)
  | connectionsCA35002 («regulatedBusiness» : Bool) («necessaryFacility» : Bool) («noPublicInterference» : Bool) («noNavigationInterruption» : Bool)
  | carrierSavedCA6012_5 («p» : Bool)
  | wheelsCA6022 («is415» : Bool) («is670» : Bool)
  | affidavitCA6388_3 («n» : String)
  | advertiseCA6205 («claimsToAbsorbOmitOrRefundAnyPart» : Bool)
  | criminalCA6207 («violated» : Nat)
  | registerCA6226 («salesForUseHere» : Bool)
  | import1941CA6246 («broughtByPurchaser» : Bool)
  | localNumberCA6066_4 («hasNumber» : Bool)
  | warnedCA6066_5 («formProvided» : Bool)
  | movedCA6068 («noticeComplete» : Bool)
  | againCA6069 («afterSuspensionOrRevocation» : Bool)
  | illicitCA6071 («sellsWithoutRequiredValidPermit» : Bool)
  | inactiveSupportCA6160 («activelyArranging» : Bool)
  | retentionCA6164 («sellerOrProvider» : Bool)
  | inspectionCA6166 («agencyOrWrittenAuthority» : Bool)
  | falseRecordsUS7124 («closingCompromiseOrOfferAndConcealmentOrRecordOffense» : Bool)
  | promotionCA7077 («similarFTBProgram» : Bool)
  | salesLettersCA7078 («feasiblePractical» : Bool)
  | simpleCA7086 («annualBulletinOrAppropriateSubstantiveNotice» : Bool)
  | appropriationCA7107 («generalTransfersStartingYear» : Nat)
  deriving Repr, ToJson, FromJson

def recordedTradePlan : RecordedTradeQuestion → Plan Finding
  | .surtaxFundCA32230 a0 a1 a2 =>
    let d : SourceReading.Decision (Nat × String) := StateTrade.surtaxFund_32230.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"32230",[[computed d]]⟩
  | .booksCA32453 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := StateTrade.books_32453.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"32453",[[computed d]]⟩
  | .primaryFundCA32501 a0 a1 a2 =>
    let d : SourceReading.Decision (Nat × String) := StateTrade.primaryFund_32501.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"32501",[[computed d]]⟩
  | .transferCA32502 a0 a1 a2 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := StateTrade.transfer_32502.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"32502",[[optional d]]⟩
  | .specifiedCA32551 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Option (Nat × Nat × Nat × Nat)) := StateTrade.specified_32551.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"32551",[[optional d]]⟩
  | .divertCA32553 a0 a1 =>
    let d : SourceReading.Decision Bool := StateTrade.divert_32553.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"32553",[[predicate d]]⟩
  | .otherCA32554 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := StateTrade.other_32554.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"32554",[[optional d]]⟩
  | .felonyCA32555 a0 a1 =>
    let d : SourceReading.Decision (Option (Nat × Nat)) := StateTrade.felony_32555.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"32555",[[optional d]]⟩
  | .unpaidCA32557 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := StateTrade.unpaid_32557.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"32557",[[predicate d]]⟩
  | .connectionsCA35002 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := StateTrade.connections_35002.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"35002",[[predicate d]]⟩
  | .carrierSavedCA6012_5 a0 =>
    let d : SourceReading.Decision String := Shops.carrierSaved.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6012.5",[[computed d]]⟩
  | .wheelsCA6022 a0 a1 =>
    let d : SourceReading.Decision (Bool × Bool) := Shops.wheels.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"6022",[[computed d]]⟩
  | .affidavitCA6388_3 a0 =>
    let d : SourceReading.Decision String := Shops.affidavit.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6388.3",[[computed d]]⟩
  | .advertiseCA6205 a0 =>
    let d : SourceReading.Decision String := SalesAct.advertise.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6205",[[computed d]]⟩
  | .criminalCA6207 a0 =>
    let d : SourceReading.Decision String := SalesAct.criminal.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6207",[[computed d]]⟩
  | .registerCA6226 a0 =>
    let d : SourceReading.Decision String := SalesAct.register.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6226",[[computed d]]⟩
  | .import1941CA6246 a0 =>
    let d : SourceReading.Decision String := SalesAct.import1941.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6246",[[computed d]]⟩
  | .localNumberCA6066_4 a0 =>
    let d : SourceReading.Decision String := Permits.localNumber.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6066.4",[[computed d]]⟩
  | .warnedCA6066_5 a0 =>
    let d : SourceReading.Decision String := Permits.warned.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6066.5",[[computed d]]⟩
  | .movedCA6068 a0 =>
    let d : SourceReading.Decision String := Permits.moved.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6068",[[computed d]]⟩
  | .againCA6069 a0 =>
    let d : SourceReading.Decision Nat := Permits.again.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6069",[[computed d]]⟩
  | .illicitCA6071 a0 =>
    let d : SourceReading.Decision String := Permits.illicit.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6071",[[computed d]]⟩
  | .inactiveSupportCA6160 a0 =>
    let d : SourceReading.Decision String := Permits.inactiveSupport.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6160",[[computed d]]⟩
  | .retentionCA6164 a0 =>
    let d : SourceReading.Decision String := Permits.retention.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6164",[[computed d]]⟩
  | .inspectionCA6166 a0 =>
    let d : SourceReading.Decision String := Permits.inspection.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"6166",[[computed d]]⟩
  | .falseRecordsUS7124 a0 =>
    let d : SourceReading.Decision String := TraderRights.falseRecords.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:7124",[[computed d]]⟩
  | .promotionCA7077 a0 =>
    let d : SourceReading.Decision (String × Bool) := TraderRights.promotion.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7077",[[computed d]]⟩
  | .salesLettersCA7078 a0 =>
    let d : SourceReading.Decision (Bool × String) := TraderRights.salesLetters.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7078",[[computed d]]⟩
  | .simpleCA7086 a0 =>
    let d : SourceReading.Decision (String × Bool) := TraderRights.simple.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7086",[[computed d]]⟩
  | .appropriationCA7107 a0 =>
    let d : SourceReading.Decision String := TraderRights.appropriation.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7107",[[computed d]]⟩

def recordedTradeRule := readPlan recordedTradePlan
theorem recordedTrade_cases (k : String) (x : RecordedTradeQuestion) (v : Judgments Finding) :
    resolve (recordedTradeRule k) x = some v ↔ permits (recordedTradeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
