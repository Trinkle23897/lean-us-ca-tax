import TaxLaw.ReadingGroup
import TaxLaw.Wealth
namespace TaxLaw.RealLaw
open Lean
open California (Date)
open Realty (Transfer Award)
-- A present beneficial fee in one unit. A limited set of §62/§63 exclusions
-- can be determined here. Other exclusions must be ruled out independently.
def passes (t : Transfer) := t.presentInterest && t.beneficialUse && t.substantiallyFee
theorem fee_elements (t : Transfer) (b : Bool) :
    some (passes t) = some b ↔
      (b = true ↔ t.presentInterest ∧ t.beneficialUse ∧ t.substantiallyFee) := by
  simp [passes];grind
def marital (t : Transfer) := t.exception == .interspousal ||
  t.exception == .spousalDeath || t.exception == .divorceSettlement
def otherTitle (t : Transfer) := t.exception == .heldAsSecurityOnly ||
  t.exception == .legalTitleOnly || t.exception == .proportionalOwnershipAllParcels
theorem marital_title (t : Transfer) (b : Bool) :
    some (marital t) = some b ↔
      (b = true ↔ t.exception = .interspousal ∨ t.exception = .spousalDeath ∨
                        t.exception = .divorceSettlement) := by simp [marital];grind
theorem nominal_title (t : Transfer) (b : Bool) :
    some (otherTitle t) = some b ↔
      (b = true ↔ t.exception = .heldAsSecurityOnly ∨ t.exception = .legalTitleOnly ∨
                   t.exception = .proportionalOwnershipAllParcels) := by simp [otherTitle];grind
theorem event_priority (t : Transfer) :
    Realty.presumptive t = true ↔ passes t ∧ marital t = false ∧ otherTitle t = false := by
  rw [Realty.transfer_conditions]
  unfold passes marital otherTitle
  cases t.exception <;> simp [and_assoc]

-- The transfer-date base, temporary enrolled-value ceiling, and
-- prospective base before factoring have different meanings.
structure AtEvent where
  relief : Award
  baseAtChange : Nat
  assessedAtChange : Nat
  laterUnfactored : Option Nat
  revertBeforeFactoring : Option Nat
  deriving Repr,ToJson,DecidableEq
def snapshot (v : Realty.Valuation) : AtEvent :=
  ⟨v.award,v.transferDateBase,v.transferDateAssessed,
   v.prospectiveUnfactored,v.resetBaseBeforeFactoring⟩
def familyEvent (t : Transfer) := (Realty.transferValue t).toOption.map snapshot
def amount19 (t : Transfer) := max t.oldFactored (t.fullCash - Realty.familyLimit t.date)
def filed (t : Transfer) : Prop := ∀ c, t.claim = some c → Realty.validateFamily t.date c = .ok ()
def claimed (t : Transfer) := (t.claim.map (Realty.award t.date)).getD .unavailable
def result19 (t : Transfer) : AtEvent :=
  if !Realty.presumptive t then ⟨.unavailable,t.oldFactored,min t.oldFactored t.fullCash,none,none⟩
  else match claimed t with
  | .unavailable => ⟨.unavailable,t.fullCash,t.fullCash,none,none⟩
  | .retroactive => ⟨.retroactive,amount19 t,min (amount19 t) t.fullCash,none,some t.fullCash⟩
  | .prospective y => ⟨.prospective y,t.fullCash,t.fullCash,some (amount19 t),some t.fullCash⟩
theorem alternatives19 (t : Transfer) : snapshot (Realty.value t (amount19 t)) = result19 t := by
  unfold snapshot Realty.value result19 claimed
  cases Realty.presumptive t <;> cases (t.claim.map (Realty.award t.date)).getD .unavailable <;> simp
theorem claim_and_valuation (t : Transfer) (v : AtEvent) :
    familyEvent t = some v ↔ t.date.valid2025 ∧ filed t ∧ v = result19 t := by
  unfold familyEvent Realty.transferValue
  by_cases h : t.date.valid2025
  · have eqn : California.Property.intergenerational t.date t.oldFactored t.fullCash = some (amount19 t) :=
      Realty.family_base _ h _ _
    rw [eqn]
    unfold filed
    cases q : t.claim with
    | none => simp [Except.toOption,h,Pure.pure,Except.pure,alternatives19,eq_comm]
    | some c =>
      simp only [Option.some.injEq]
      cases u : Realty.validateFamily t.date c <;>
        simp [u,Bind.bind,Except.bind,Except.toOption,h,Pure.pure,Except.pure,alternatives19,eq_comm]
  · simp [h,California.Property.intergenerational,throw,throwThe,Except.toOption]

theorem immediate_base (t : Transfer) (v : AtEvent) (ok : familyEvent t = some v) :
    v.relief = .retroactive ↔ passes t ∧ marital t = false ∧ otherTitle t = false ∧
      ∃ c, t.claim = some c ∧ c.certifiedNoCompetingBaseTransfer ∧ Realty.family c.parties ∧
        Realty.used t.date c.premises ∧ Realty.timely t.date c ∧ Realty.timelyResidence t.date c := by
  rw [(claim_and_valuation t v).mp ok |>.2.2]
  have a : (result19 t).relief = .retroactive ↔ Realty.presumptive t ∧ claimed t = .retroactive := by
    unfold result19
    cases Realty.presumptive t <;> cases claimed t <;> simp
  rw [a,event_priority]
  cases q : t.claim <;> simp [claimed,q,Realty.retroactive_iff,and_assoc]

-- The limit changes on February 16, not January 1.
theorem indexed_interval (t : Transfer) (v : AtEvent) (ok : familyEvent t = some v)
    (winner : v.relief = .retroactive) :
    v.baseAtChange = t.oldFactored + (t.fullCash - (t.oldFactored +
       if t.date.stamp < 20250216 then 1022600 else 1044586)) ∧
    v.revertBeforeFactoring = some t.fullCash := by
  obtain ⟨h,_,rfl⟩ := (claim_and_valuation _ _).mp ok
  have y : t.date.year = 2025 := by grind [Date.valid2025]
  unfold result19 at winner ⊢
  cases d : Realty.presumptive t <;> cases r : claimed t <;>
    simp [d,r] at winner ⊢
  simp only [amount19,Realty.familyLimit, Date.stamp,y]
  split <;> split <;> omega
end TaxLaw.RealLaw
