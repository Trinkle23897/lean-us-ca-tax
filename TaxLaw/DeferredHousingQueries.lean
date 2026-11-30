import TaxLaw.HousingReviewOrders

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DeferralFiling where
  | post20581 (facts : Postponement.Program)
  | post20582 (facts : Bool)
  | post20583 (facts : Postponement.Application)
  | post20584 (facts : Postponement.Bill)
  | post20585 (facts : PostponementCeiling)
  | post20586 (facts : DesignateHome)
  | post20601 (facts : Postponement.Application)
  | post20602 (facts : Postponement.Application)
  | post20603 (facts : Bool × Bool)
  | post20605 (facts : Postponement.Escrow)
  | post20621 (facts : Postponement.Application)
  | post20622 (facts : Postponement.Postmark)
  | post20625 (facts : Postponement.Program)
  | post20626 (facts : Bool)
  | post20627 (facts : Postponement.Application)
  | post20628 (facts : Postponement.Application)
  | post20629 (facts : Postponement.Application)
  | post20630 (facts : Postponement.Application)
  | post20630_5 (facts : Postponement.Application)
  | post20632 (facts : Nat)
  | post20634 (facts : DueNow)
  | post20635 (facts : LienAccount × LienActivity)
  | post20636 (facts : Bool × Nat × Nat)
  | post20637 (facts : DueNow)
  | post20638 (facts : Bool × LienAccount × Nat)
  | post20639 (facts : Postponement.Program)
  | post20639_1 (facts : Bool × Bool)
  | post20639_2 (facts : HomeManufacture)
  | post20639_4 (facts : Postponement.Application)
  | post20639_5 (facts : Postponement.Proof)
  | post20639_6 (facts : Postponement.Application)
  | post20639_7 (facts : Bool × Bool)
  | post20639_8 (facts : Postponement.Postmark)
  | post20639_9 (facts : Postponement.Application)
  | post20639_10 (facts : Nat)
  | post20639_11 (facts : DueNow)
  | post20639_12 (facts : DueNow)
  | post20639_13 (facts : California.Date)
  | post20640 (facts : Postponement.Program)
  | post20640_1 (facts : Bool × Bool)
  | post20640_2 (facts : Postponement.Application)
  | post20640_3 (facts : Postponement.Application)
  | post20640_4 (facts : Postponement.Application)
  | post20640_5 (facts : Postponement.Proof)
  | post20640_6 (facts : PostponementPriority)
  | post20640_7 (facts : Bool × Bool)
  | post20640_8 (facts : Postponement.Postmark)
  | post20640_9 (facts : Postponement.Application)
  | post20640_10 (facts : Nat)
  | post20640_11 (facts : DueNow)
  | post20640_12 (facts : DueNow)
  | post20641 (facts : Postponement.Program)
  | post20641_5 (facts : Postponement.Program × Nat × Bool × California.Date)
  | post20642 (facts : Bool)
  | post20643 (facts : Bool × Bool)
  | post20644 (facts : Nat × Nat × Bool)
  | post20644_5 (facts : Nat)
  | post20645 (facts : Postponement.Dispute)
  | post20645_1 (facts : Postponement.Dispute)
  | post20645_5 (facts : Postponement.Delinquency)
  | post20645_6 (facts : Postponement.AppealYear)
  | post20645_7 (facts : WarrantDeposit)
  | post20645_9 (facts : WarrantDeposit)
  | post20646 (facts : Nat × California.Date × Option Bool)
  deriving Repr, ToJson, FromJson

def ptpByLine : DeferralFiling → Plan Effect
  | .post20581 x => ⟨"20581",programNameRows .ordinary x⟩
  | .post20582 x => ⟨"20582",[citedPartsRows .ordinary x]⟩
  | .post20583 x => ⟨"20583",titleExclusions x⟩
  | .post20584 x => ⟨"20584",attributableRows x⟩
  | .post20585 x => ⟨"20585",ptpCeilingRows x⟩
  | .post20586 x => ⟨"20586",householdPickRows x⟩
  | .post20601 x => ⟨"20601",[postRequest .ordinary x]⟩
  | .post20602 x => ⟨"20602",[postPayment .ordinary x]⟩
  | .post20603 x => ⟨"20603",appointmentRows x⟩
  | .post20605 x => ⟨"20605",escrowRows x⟩
  | .post20621 x => ⟨"20621",ordinaryPapers x⟩
  | .post20622 x => ⟨"20622",[postTiming x]⟩
  | .post20625 x => ⟨"20625",programNameRows .cooperative x⟩
  | .post20626 x => ⟨"20626",[citedPartsRows .cooperative x]⟩
  | .post20627 x => ⟨"20627",memberClaimRows x⟩
  | .post20628 x => ⟨"20628",coopDwellingRows x⟩
  | .post20629 x => ⟨"20629",coopTaxRows x⟩
  | .post20630 x => ⟨"20630",stockElectionRows x⟩
  | .post20630_5 x => ⟨"20630.5",stockPapers x⟩
  | .post20632 x => ⟨"20632",postRegisters .cooperative x⟩
  | .post20634 x => ⟨"20634",dueLongInterest true x⟩
  | .post20635 x => ⟨"20635",creditRows x⟩
  | .post20636 x => ⟨"20636",inheritedDebtRows x⟩
  | .post20637 x => ⟨"20637",availableRecovery .cooperative x⟩
  | .post20638 x => ⟨"20638",statementRows x⟩
  | .post20639 x => ⟨"20639",programNameRows .manufactured x⟩
  | .post20639_1 x => ⟨"20639.1",localPartsRows .manufactured x⟩
  | .post20639_2 x => ⟨"20639.2",mobileClassRows x⟩
  | .post20639_4 x => ⟨"20639.4",mobileClaimRows x⟩
  | .post20639_5 x => ⟨"20639.5",mobileCollateralRows x⟩
  | .post20639_6 x => ⟨"20639.6",mobileAdvanceRows x⟩
  | .post20639_7 x => ⟨"20639.7",appointmentRows x⟩
  | .post20639_8 x => ⟨"20639.8",[postTiming x]⟩
  | .post20639_9 x => ⟨"20639.9",mobilePapers x⟩
  | .post20639_10 x => ⟨"20639.10",postRegisters .manufactured x⟩
  | .post20639_11 x => ⟨"20639.11",dueMobile x⟩
  | .post20639_12 x => ⟨"20639.12",extendedRecovery .manufactured x⟩
  | .post20639_13 x => ⟨"20639.13",chapterStartRows x⟩
  | .post20640 x => ⟨"20640",programNameRows .possessory x⟩
  | .post20640_1 x => ⟨"20640.1",localPartsRows .possessory x⟩
  | .post20640_2 x => ⟨"20640.2",possessedRows x⟩
  | .post20640_3 x => ⟨"20640.3",occupancyRows x⟩
  | .post20640_4 x => ⟨"20640.4",leaseClaimRows x⟩
  | .post20640_5 x => ⟨"20640.5",leaseCollateralRows x⟩
  | .post20640_6 x => ⟨"20640.6",possessionAdvanceRows x⟩
  | .post20640_7 x => ⟨"20640.7",appointmentRows x⟩
  | .post20640_8 x => ⟨"20640.8",[postTiming x]⟩
  | .post20640_9 x => ⟨"20640.9",leasePapers x⟩
  | .post20640_10 x => ⟨"20640.10",postRegisters .possessory x⟩
  | .post20640_11 x => ⟨"20640.11",dueLongInterest false x⟩
  | .post20640_12 x => ⟨"20640.12",extendedRecovery .possessory x⟩
  | .post20641 x => ⟨"20641",homeFormRows x⟩
  | .post20641_5 x => ⟨"20641.5",extendHomeRows x⟩
  | .post20642 x => ⟨"20642",ftbHomeRows x⟩
  | .post20643 x => ⟨"20643",denyHomeRows x⟩
  | .post20644 x => ⟨"20644",excessiveHomeRows x⟩
  | .post20644_5 x => ⟨"20644.5",noClaimantInterest x⟩
  | .post20645 x => ⟨"20645",appealRows false x⟩
  | .post20645_1 x => ⟨"20645.1",appealRows true x⟩
  | .post20645_5 x => ⟨"20645.5",delinquencyRows x⟩
  | .post20645_6 x => ⟨"20645.6",reversalRows x⟩
  | .post20645_7 x => ⟨"20645.7",homeCivilRows x⟩
  | .post20645_9 x => ⟨"20645.9",homeOffenseRows x⟩
  | .post20646 x => ⟨"20646",enactmentHomeRows x⟩

def ownerDeferralRule := readPlan ptpByLine
theorem ownerDeferral_cases (k : String) (x : DeferralFiling) (v : Judgments Effect) :
    resolve (ownerDeferralRule k) x = some v ↔ permits (ownerDeferralRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
