import TaxLaw.CheckCaliforniaService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

inductive Noun where
  | board | department | another
  deriving Repr, DecidableEq, ToJson, FromJson

def agencyRun (tax : Account) (x : Account × Noun) : Outcome String :=
  ordinaryWhen (x.1 == tax && (x.2 == .board || (tax != .hazardous && x.2 == .department)))
    "California Department of Tax and Fee Administration"

def agencyLaw (tax : Account) (x : Account × Noun) :=
  effectLaw (tax = x.1 ∧ (x.2 = .board ∨ (x.2 = .department ∧ tax ≠ .hazardous)))
    (fun name => name = "California Department of Tax and Fee Administration")

theorem agency_agrees (tax : Account) (x : Account × Noun) (y : Outcome String) :
    agencyRun tax x = y ↔ agencyLaw tax x y := by
  apply effect_agrees
  · simp; grind
  · intro a; exact eq_comm

def agency (tax : Account) : Rule :=
  rule (agencyLaw tax) (agencyRun tax) (agency_agrees tax) (tax,.board)

structure Seizure where
  account : Account
  jeopardyDeterminationAgainstPetitioner : Bool
  petitionDaysFromService : Option Nat
  requiredSecurityCents : Nat
  depositedCents : Nat
  depositDaysFromService : Option Nat
  availableAtPetitionFiling : Bool
  saleNecessaryToRecoverDebt : Bool
  requiredPartDebtCents : Nat
  otherDivisionDebtCents : Nat
  saleNotice : NoticeDocument
  realizedSaleCents : Option Nat
  deriving Repr, ToJson, FromJson

structure Petition where
  timelyPetitionAndSecurity : Bool
  maySellPublicly : Bool
  optionalSaleNoticeAt : Option Int
  surplusToDepositorCents : Option Nat
  deriving Repr, DecidableEq, ToJson

def deposited (x : Seizure) : Bool :=
  x.requiredSecurityCents == 0 || (x.depositedCents ≥ x.requiredSecurityCents &&
    x.depositDaysFromService.any (· ≤ 10) &&
    (x.account != .cigarettes || (x.availableAtPetitionFiling &&
      x.depositDaysFromService.getD 11 ≤ x.petitionDaysFromService.getD 0)))

def petitionRun (p : Account) (x : Seizure) : Outcome Petition :=
  ordinaryWhen (p == x.account && x.jeopardyDeterminationAgainstPetitioner)
    ⟨x.petitionDaysFromService.any (· ≤ 10) && deposited x,
     x.requiredPartDebtCents > 0 && x.depositedCents > 0 && x.saleNecessaryToRecoverDebt,
     methodTime p x.saleNotice, x.realizedSaleCents.map fun n =>
       n - (x.requiredPartDebtCents + if p == .alcohol then x.otherDivisionDebtCents else 0)⟩

def timelyPetition (x : Seizure) : Prop :=
  ∃ d, x.petitionDaysFromService = some d ∧ d < 11 ∧
    (x.requiredSecurityCents = 0 ∨ (x.requiredSecurityCents ≤ x.depositedCents ∧
     ∃ t, x.depositDaysFromService = some t ∧ t < 11 ∧
       (x.account = .cigarettes → t ≤ d ∧ x.availableAtPetitionFiling)))

theorem deposit_agrees (x : Seizure) :
    (x.petitionDaysFromService.any (· ≤ 10) && deposited x) = true ↔ timelyPetition x := by
  cases h : x.petitionDaysFromService <;> cases k : x.depositDaysFromService <;>
    simp [deposited,timelyPetition,h,k] <;> grind

def petitionLaw (p : Account) (x : Seizure) : Outcome Petition → Prop :=
  effectLaw (x.jeopardyDeterminationAgainstPetitioner ∧ x.account = p) fun v =>
    (v.timelyPetitionAndSecurity ↔ timelyPetition x) ∧
    (v.maySellPublicly ↔ x.saleNecessaryToRecoverDebt ∧ x.depositedCents ≠ 0 ∧ x.requiredPartDebtCents ≠ 0) ∧
    (∀ t, v.optionalSaleNoticeAt = some t ↔ completedAt p x.saleNotice t) ∧
    v.surplusToDepositorCents = x.realizedSaleCents.map (fun n =>
      (n - x.requiredPartDebtCents) - if p = .alcohol then x.otherDivisionDebtCents else 0)

theorem petition_agrees (p : Account) (x : Seizure) (y : Outcome Petition) :
    petitionRun p x = y ↔ petitionLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨t,s,d,v⟩
    rw [Petition.mk.injEq,bool_equivalence _ t,deposit_agrees,bool_equivalence _ s,
      option_iff_some _ d]
    simp [methodTime_agrees,Nat.sub_sub]
    grind

def atTen (p : Account) : Seizure :=
  ⟨p,true,some 9,500,525,some 10,false,true,396,23,⟨true,true,.mail 13 .namedPostFacility true⟩,some 570⟩

def jeopardy (p : Account) : Rule := rule (petitionLaw p) (petitionRun p) (petition_agrees p) (atTen p)

theorem deposit_at_filing_and_division_surplus :
    petitionRun .cigarettes (atTen .cigarettes) = .ordinary ⟨false,true,some 13,some 174⟩ ∧
    petitionRun .alcohol (atTen .alcohol) = .ordinary ⟨true,true,some 13,some 151⟩ ∧
    petitionRun .oil {(atTen .oil) with depositDaysFromService := some 11} =
      .ordinary ⟨false,true,some 13,some 174⟩ := by decide +kernel

end TaxLaw.CheckCalifornia.Recent
