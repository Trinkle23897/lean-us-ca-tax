import TaxLaw.CheckCorporatePredecessor
import TaxLaw.ProjectTransfer
import TaxLaw.CheckCorporateRetailSitus

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean
open California (Date)

def formerEnvironmental := "CA:6010.10@RTC6010.10.200964334"
def climateEnvironment := "CA:6010.10@RTC6010.10.202571019"

inductive AuthorityTransfer where
  | titleToPollutionAuthority | leaseFromPollutionAuthority | titleFromPollutionAuthority | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure EnvironmentalFinance where
  day : Date
  property : Goods
  party44506 : Bool
  projectOrFacility44508 : Bool
  qualifiesUnder1999Chapter756 : Bool
  underHealthAndSafetyDivision27 : Bool
  conveyance : AuthorityTransfer
  refundBondsOrDebtNotOriginallyIssuedByAuthority : Bool
  authorityFoundProjectEligibleOnRefinancing : Bool
  deriving Repr, ToJson, FromJson

def pollutionAuthority2025 (f : EnvironmentalFinance) :=
  tpp f.property && f.party44506 && f.projectOrFacility44508 && f.qualifiesUnder1999Chapter756 &&
    f.underHealthAndSafetyDivision27 && f.conveyance != .other &&
    !(f.refundBondsOrDebtNotOriginallyIssuedByAuthority && f.authorityFoundProjectEligibleOnRefinancing)

def PollutionExclusion (f : EnvironmentalFinance) :=
  Physical f.property ∧ f.underHealthAndSafetyDivision27 ∧ f.qualifiesUnder1999Chapter756 ∧
    f.projectOrFacility44508 ∧ f.party44506 ∧
    f.conveyance ∈ [AuthorityTransfer.leaseFromPollutionAuthority,
      .titleFromPollutionAuthority,.titleToPollutionAuthority] ∧
    (f.refundBondsOrDebtNotOriginallyIssuedByAuthority → ¬f.authorityFoundProjectEligibleOnRefinancing)

def priorEnvironment (f : EnvironmentalFinance) :=
  underText formerEnvironmental climateEnvironment f.day (pollutionAuthority2025 f)

def EnvironmentalLaw (f : EnvironmentalFinance) :=
  VersionOf (formerEnvironmental = ·) climateEnvironment f.day (GoodsLaw.Identifies (PollutionExclusion f))

theorem before_authority_change (f : EnvironmentalFinance) (y : Outcome (Enactment Bool)) :
    priorEnvironment f = y ↔ EnvironmentalLaw f y := by
  apply edition (by simp)
  intro b
  rw [Bool.eq_iff_iff]
  cases e : f.conveyance <;>
    simp [GoodsLaw.Identifies,PollutionExclusion,pollutionAuthority2025,fixtures_and_lines,e] <;> grind

def pollutionFacility := rule EnvironmentalLaw priorEnvironment before_authority_change
   ⟨⟨2025,12,31⟩,fixedInBuilding,true,true,true,true,.leaseFromPollutionAuthority,true,false⟩

def formerPledge := "CA:6010.15@RTC6010.15.20211641"
def extendedPledge := "CA:6010.15@RTC6010.15.2026761"

def recoveredProperty2025 (p : Shops.Pawn) :=
  p.fromPawnbrokerToOriginalPledgorAfter21201 && p.originalSalesTaxDocumented &&
    Procedure.withinMonths p.vested 6 p.boughtBack && p.requiredConsideration == Shops.mayCharge p

def BuybackByPledgor (p : Shops.Pawn) :=
  p.originalSalesTaxDocumented ∧ p.fromPawnbrokerToOriginalPledgorAfter21201 ∧
    p.vested.stamp ≤ p.boughtBack.stamp ∧ p.boughtBack.stamp ≤ (Procedure.months p.vested 6).stamp ∧
    GoodsLaw.AmountOnLoan p

def pledgeGap := "Date when the pawnbroker acquired title"
def priorPledge (p : Shops.Pawn) :=
  requireFacts p.vested.valid pledgeGap <|
    underText formerPledge extendedPledge p.boughtBack (recoveredProperty2025 p)

def PledgeLaw (p : Shops.Pawn) (y : Outcome (Enactment Bool)) :=
  Supported p.vested.valid pledgeGap
    (VersionOf (formerPledge = ·) extendedPledge p.boughtBack (GoodsLaw.Identifies (BuybackByPledgor p)) y) y

theorem loan_breakpoint_and_charges (p : Shops.Pawn) (y : Outcome (Enactment Bool)) :
    priorPledge p = y ↔ PledgeLaw p y := by
  apply supported Iff.rfl
  apply edition (by simp)
  intro b
  rw [Bool.eq_iff_iff]
  simp [recoveredProperty2025,BuybackByPledgor,GoodsLaw.Identifies,GoodsLaw.AmountOnLoan,
        Procedure.withinMonths,Shops.mayCharge]
  grind

def pawnExample : Shops.Pawn := ⟨true,⟨2024,8,31⟩,⟨2025,2,28⟩,250000,251000,3300,1900,252900,true⟩
def redeemed := rule PledgeLaw priorPledge loan_breakpoint_and_charges pawnExample

theorem original_loan_and_last_day :
    recoveredProperty2025 pawnExample ∧
    ¬recoveredProperty2025 {pawnExample with loanCents := 249999} ∧
    ¬recoveredProperty2025 {pawnExample with boughtBack := ⟨2025,3,1⟩} := by decide +kernel

def projectFormer := "CA:6010.8@RTC6010.8.201969014"
def projectExtended := "CA:6010.8@RTC6010.8.20252116"
def projectLater := "CA:6010.8@RTC6010.8.20252117"

structure ProjectTransfer where
  day : Date
  goods : Goods
  projectApprovedUnder26003a8B : Bool
  participatingPartyUnder26003a7B : Bool
  titleTransferred : Bool
  leased : Bool
  toParticipant : Bool
  toContractorForParticipantConstruction : Bool
  participantWillUsePropertyAsIntegralPartOfApprovedProject : Bool
  deriving Repr, ToJson, FromJson

def equipment2025 (f : ProjectTransfer) :=
  tpp f.goods && f.projectApprovedUnder26003a8B && f.participatingPartyUnder26003a7B &&
   (f.titleTransferred || f.leased) &&
   (f.toParticipant || (f.toContractorForParticipantConstruction && f.participantWillUsePropertyAsIntegralPartOfApprovedProject))

def ProjectExclusion (f : ProjectTransfer) :=
  (f.leased ∨ f.titleTransferred) ∧ Physical f.goods ∧ f.participatingPartyUnder26003a7B ∧
    f.projectApprovedUnder26003a8B ∧
    ((f.participantWillUsePropertyAsIntegralPartOfApprovedProject ∧ f.toContractorForParticipantConstruction) ∨ f.toParticipant)

def currentProject (requested : String) (f : ProjectTransfer) :=
  let active := if f.day.stamp < 20251001 then projectFormer else projectExtended
  underText active requested f.day (equipment2025 f)

def ProjectLaw (requested : String) (f : ProjectTransfer) :=
  VersionOf (fun k => (20251001 ≤ f.day.stamp ∧ k = projectExtended) ∨
     (f.day.stamp < 20251001 ∧ k = projectFormer))
    requested f.day (GoodsLaw.Identifies (ProjectExclusion f))

theorem contractor_extension (id : String) (f : ProjectTransfer) (y : Outcome (Enactment Bool)) :
    currentProject id f = y ↔ ProjectLaw id f y := by
  apply edition
  · intro k
    grind
  intro b
  rw [Bool.eq_iff_iff]
  simp [equipment2025,ProjectExclusion,fixtures_and_lines,GoodsLaw.Identifies]
  grind

def contractor : ProjectTransfer := ⟨⟨2025,10,1⟩,volume,true,true,true,false,false,true,true⟩
def extendedProject := rule (ProjectLaw projectExtended) (currentProject projectExtended)
   (contractor_extension projectExtended) contractor
def subsequentProject := rule (ProjectLaw projectLater) (currentProject projectLater)
   (contractor_extension projectLater) contractor

theorem change_at_october_first :
    currentProject projectExtended {contractor with day := ⟨2025,9,30⟩} =
      .special ⟨projectFormer,false,true⟩ ∧
    ¬equipment2025 {contractor with participantWillUsePropertyAsIntegralPartOfApprovedProject := false} ∧
    currentProject projectExtended contractor = .ordinary ⟨projectExtended,true,true⟩ ∧
    currentProject projectLater contractor = .special ⟨projectExtended,false,true⟩ := by decide +kernel

end TaxLaw.CheckCorporate
