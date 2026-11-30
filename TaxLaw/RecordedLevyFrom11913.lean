import TaxLaw.SingleRuleBinding
import TaxLaw.BurnsTax
import TaxLaw.CarrierPrices
import TaxLaw.DeedBill
import TaxLaw.EvidenceUse
import TaxLaw.GroceryAssessments
import TaxLaw.LodgingTax
import TaxLaw.QuarterAmendment
import TaxLaw.QuarterReceipts
import TaxLaw.SupplementCollection
import TaxLaw.SupplementFunds
import TaxLaw.TransferInstruments

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedLevyFrom11913Question where
  | mobileCA11913 («installed18551» : Bool) («locallyTaxed» : Bool)
  | publicAcquisitionCA11922 («specifiedParty» : Bool) («takesTitle» : Bool)
  | reconveyCA11928 («caPublicGrantor» : Bool) («immediateReturnAgreement» : Bool)
  | financingCA11929 («d» : Date) («stateToNonprofit» : Bool) («qualifyingDebt» : Bool)
  | giftCA11930 («interVivos» : Bool) («death» : Bool) («toTrust» : Bool)
  | recordFaceCA11932 («countyOrdinance» : Bool) («taxable» : Bool) («submitted» : Bool) («showsTax» : Bool) («showsCityOrUnincorporated» : Bool)
  | recordingCA11933 («taxable» : Bool) («paid» : Bool) («declared» : Bool) («contents» : Bool) («reasonToDoubt» : Bool)
  | refundCA11934 («claim» : Bool)
  | registryUS5802 («withinCoveredBusiness» : Bool) («firstOrAnnualRegistrationDue» : Bool)
  | consistentUS5846 («namedTaxOrStampLaw» : Bool) («inconsistent» : Bool) («taxSection» : Nat)
  | maximaUS5871 («convictedOfChapterViolation» : Bool)
  | continuingCA36036 («issued» : Bool) («canceled» : Bool) («revoked» : Bool)
  | fundNetCA36041 («collections» : Nat) («refunds» : Nat) («administration» : Nat)
  | invalidityCA36043 («heldInvalid» : Bool)
  | byReferenceCA7203_2 («partOrdinance» : Bool)
  | protectedHireCA7233 («forHireTransportFromEffectiveDate» : Bool)
  | boardCollectionCA7283 («delinquency» : Bool)
  | remainderCA7284_14 («otherWorksIndependently» : Bool)
  | endActCA7284_16 («d» : Date)
  | defaultLawCA75_53 («unpaidLienPastPublishedCutoffAfterSecond» : Bool)
  | notReimbursableCA75_66 («provided7565» : Bool)
  | accessoryChargesCA75_72 («supplementalDelinquency» : Bool)
  deriving Repr, ToJson, FromJson

def recordedLevyFrom11913Plan : RecordedLevyFrom11913Question → Plan Finding
  | .mobileCA11913 a0 a1 =>
    let d : SourceReading.Decision Bool := LocalLevies.mobile_11913.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11913",[[predicate d]]⟩
  | .publicAcquisitionCA11922 a0 a1 =>
    let d : SourceReading.Decision Bool := LocalLevies.publicAcquisition_11922.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11922",[[predicate d]]⟩
  | .reconveyCA11928 a0 a1 =>
    let d : SourceReading.Decision Bool := LocalLevies.reconvey_11928.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11928",[[predicate d]]⟩
  | .financingCA11929 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Bool) := LocalLevies.financing_11929.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11929",[[optional d]]⟩
  | .giftCA11930 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LocalLevies.gift_11930.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11930",[[predicate d]]⟩
  | .recordFaceCA11932 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := LocalLevies.recordFace_11932.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"11932",[[predicate d]]⟩
  | .recordingCA11933 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := LocalLevies.recording_11933.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"11933",[[computed d]]⟩
  | .refundCA11934 a0 =>
    let d : SourceReading.Decision String := LocalLevies.refund_11934.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"11934",[[computed d]]⟩
  | .registryUS5802 a0 a1 =>
    let d : SourceReading.Decision Bool := HistoricalLevies.registry.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"US:5802",[[predicate d]]⟩
  | .consistentUS5846 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := HistoricalLevies.consistent.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"US:5846",[[predicate d]]⟩
  | .maximaUS5871 a0 =>
    let d : SourceReading.Decision (Nat × Nat × String) := HistoricalLevies.maxima.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"US:5871",[[computed d]]⟩
  | .continuingCA36036 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := HistoricalLevies.continuing.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"36036",[[predicate d]]⟩
  | .fundNetCA36041 a0 a1 a2 =>
    let d : SourceReading.Decision Int := HistoricalLevies.fundNet.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"36041",[[computed d]]⟩
  | .invalidityCA36043 a0 =>
    let d : SourceReading.Decision String := HistoricalLevies.invalidity.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"36043",[[computed d]]⟩
  | .byReferenceCA7203_2 a0 =>
    let d : SourceReading.Decision String := Local.byReference.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7203.2",[[computed d]]⟩
  | .protectedHireCA7233 a0 =>
    let d : SourceReading.Decision String := Levy.protectedHire.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7233",[[computed d]]⟩
  | .boardCollectionCA7283 a0 =>
    let d : SourceReading.Decision String := Levy.boardCollection.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7283",[[computed d]]⟩
  | .remainderCA7284_14 a0 =>
    let d : SourceReading.Decision String := Levy.remainder.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7284.14",[[computed d]]⟩
  | .endActCA7284_16 a0 =>
    let d : SourceReading.Decision String := Levy.endAct.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7284.16",[[computed d]]⟩
  | .defaultLawCA75_53 a0 =>
    let d : SourceReading.Decision String := Supp.defaultLaw.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"75.53",[[computed d]]⟩
  | .notReimbursableCA75_66 a0 =>
    let d : SourceReading.Decision String := Supp.notReimbursable.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"75.66",[[computed d]]⟩
  | .accessoryChargesCA75_72 a0 =>
    let d : SourceReading.Decision String := Supp.accessoryCharges.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"75.72",[[computed d]]⟩

def recordedLevyFrom11913Rule := readPlan recordedLevyFrom11913Plan
theorem recordedLevyFrom11913_cases (k : String) (x : RecordedLevyFrom11913Question) (v : Judgments Finding) :
    resolve (recordedLevyFrom11913Rule k) x = some v ↔ permits (recordedLevyFrom11913Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
