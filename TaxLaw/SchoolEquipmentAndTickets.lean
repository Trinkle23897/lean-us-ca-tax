import TaxLaw.CorporateGiftsAndRemainders
namespace TaxLaw.AnnualTaxLaw
open Lean
open Charity
deriving instance Repr,ToJson,FromJson for Equipment,Computer

/-- Amounts here are twice the deduction before percentage caps.
    Cases requiring additional recapture reductions are outside the input. -/
def studyEquipment (ca : Bool) (x : Equipment) : Option (Option Nat) :=
  if x.completed.valid && x.gift.valid then
    some (if equipment ca x then some (enhancedTwice x.fmv x.basis) else none)
  else none

def researchGrant (ca : Bool) (x : Equipment) : Prop :=
  x.tangibleInventoryScientific ∧ x.nonService ∧ x.writtenStatements ∧ x.originalUseByDonee ∧
  x.noExchange ∧ x.completed.stamp ≤ x.gift.stamp ∧ x.gift.stamp ≤ (ISO.afterMonths x.completed 24).stamp ∧
  (ca → 19830701 ≤ x.gift.stamp ∧ x.gift.stamp ≤ 19931231 ∧ x.californiaCollege ∧
      x.eligibleInstructionOrResearch ∧ x.documentedInstructionAndSoftwareIfRequired ∧
      x.filedFTBAndRelevantEducationalBody) ∧
  (¬ca → x.regularCorpNotPHC ∧ x.builtOrAssembled ∧ 2*x.unrelatedParts≤x.basis ∧
      x.donee41e6AB ∧ x.usResearchOrTrainingPhysicalBiological)

theorem local_window_on_science (ca : Bool) (x : Equipment) (v : Option Nat) :
    studyEquipment ca x=some v ↔ x.completed.valid ∧ x.gift.valid ∧
       (researchGrant ca x → v=some (min (2*x.fmv) (min (x.fmv+x.basis) (4*x.basis)))) ∧
       (¬researchGrant ca x → v=none) := by
  have h : equipment ca x ↔ researchGrant ca x := by
    cases ca <;> simp [equipment,researchGrant,equipmentYear] <;> grind
  simp only [studyEquipment,enhancedTwice,←h,Bool.and_eq_true];grind

def donatedComputer (x : Computer) : Option (Option Nat) :=
  if x.gift.valid && x.acquiredOrOriginallyCompleted.valid && x.yearStarts≤x.gift.stamp then
    some (if computer x then some (enhancedTwice x.fmv x.basis) else none)
  else none

theorem computer_two_expirations (x : Computer) (v : Option Nat) :
    donatedComputer x=some v ↔ x.gift.valid ∧ x.acquiredOrOriginallyCompleted.valid ∧ x.yearStarts≤x.gift.stamp ∧
     let y := x.yearStarts
     let available := y<20000101 ∨ 20011231≤y ∧ y≤20031231
     (available ∧ computer x → v=some (min (2*x.fmv) (min (x.fmv+x.basis) (4*x.basis)))) ∧
     (¬available ∨ ¬computer x → v=none) := by
  have window : computer x → x.yearStarts<20000101 ∨ 20011231≤x.yearStarts ∧ x.yearStarts≤20031231 := by
    simp [computer,computerYear];grind
  simp [donatedComputer,enhancedTwice];grind

def trainingPayment (p : Nat × Bool × Bool × Bool) :=
  preserveGrant p.1 p.2.1 p.2.2.1 p.2.2.2

theorem motives_and_other_bars (p : Nat × Bool × Bool × Bool) (v : Option Nat) :
    some (trainingPayment p)=some v ↔
      Rules.Clauses (p.2.1 ∨ p.2.2.1) p.2.2.2 none (some p.1) (some 0) v := by
  simp [trainingPayment,preserveGrant,donorReasons,Rules.Clauses];grind

structure Stadium where
  university170b1Aii3304f : Bool
  receivesRightToPurchaseStadiumTickets : Bool
  otherwiseDeductible : Bool
  gross : Nat
  ticketPrice : Nat
  deriving Repr,ToJson,FromJson

def universitySeat (corporateCA : Bool) (x : Stadium) : Option (Option Nat) :=
  if x.ticketPrice>x.gross then none else
  some (if x.university170b1Aii3304f && x.receivesRightToPurchaseStadiumTickets then
      some (seating (corporateCA && x.otherwiseDeductible) x.gross x.ticketPrice) else none)

theorem separate_ticket_purchase (ca : Bool) (x : Stadium) (v : Option Nat) :
    universitySeat ca x=some v ↔ x.ticketPrice≤x.gross ∧
     Rules.Clauses (x.university170b1Aii3304f ∧ x.receivesRightToPurchaseStadiumTickets)
       (ca ∧ x.otherwiseDeductible) none (some 0) (some ((8*(x.gross-x.ticketPrice)+5)/10)) v := by
  simp [universitySeat,seating,Rules.Clauses];grind

structure PremiumTransfer where
  personalBeneficiary : Bool
  exemptMatchingAnnuity : Bool
  exemptCRTDistribution : Bool
  paymentPriorCurrentOrExpectedInConnection : Bool
  premiumsSubjectToExcise : Nat
  deriving Repr,ToJson,FromJson

def premiumTax (ca : Bool) (x : PremiumTransfer) :=
  personalPolicy ca (beneficiary x.personalBeneficiary x.exemptMatchingAnnuity x.exemptCRTDistribution)
    x.paymentPriorCurrentOrExpectedInConnection x.premiumsSubjectToExcise

theorem no_state_premium_excise (ca : Bool) (x : PremiumTransfer) (v : Bool × Nat) :
    some (premiumTax ca x)=some v ↔
      (v.1=true ↔ x.personalBeneficiary ∧ ¬x.exemptMatchingAnnuity ∧ ¬x.exemptCRTDistribution ∧
        x.paymentPriorCurrentOrExpectedInConnection) ∧
      (v.1 ∧ ¬ca → v.2=x.premiumsSubjectToExcise) ∧ (ca ∨ ¬v.1 → v.2=0) := by
  obtain ⟨a,b⟩:=v
  simp [premiumTax,personalPolicy,beneficiary];grind

def researchEquip (y : Nat) : Equipment :=
  ⟨⟨y,4,22⟩,⟨y,1,1⟩,true,true,true,true,true,true,true,3000,6000,24000,true,true,true,true,true,true⟩
def usedPC (y : Nat) : Computer :=
  ⟨y*10000+101,⟨y,9,30⟩,⟨y,1,1⟩,true,true,150,false,true,true,true,true,false,false,false,300,1175⟩
end TaxLaw.AnnualTaxLaw
