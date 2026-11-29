import TaxLaw.IndividualRules

/-! IRC §§163(h)(3),(5), 280A(d)(1), 56(e). In California's reference
    edition the residence definition is §163(h)(4). Days are classified
    under §280A(d)(2)-(4) beforehand. Tests are at the time of accrual. -/
namespace TaxLaw.Interest
open Lean Mortgage

inductive Residence where
  | principal
  | second (selected rented : Bool) (personalDays fairRentDays : Nat)
  | other
  deriving DecidableEq, Repr, ToJson, FromJson

def usedAsHome (own rented : Nat) := decide (own > 14 ∧ 10*own > rented)

def residence : Residence → Bool
  | .principal => true
  | .second chosen letOut days fair => chosen && (!letOut || usedAsHome days fair)
  | .other => false

def shareHomes (separate bothSigned : Bool) (mine theirs : Nat) :=
  mine ≤ 2 && (!separate || (mine + theirs ≤ 2 && (mine ≤ 1 && theirs ≤ 1 || bothSigned)))

theorem second_home (s r : Bool) (personal rented : Nat) :
    residence (.second s r personal rented) = true ↔
      s = true ∧ (r = false ∨ (14 < personal ∧ rented < 10*personal)) := by
  simp [residence,usedAsHome]

theorem separate_homes (signed : Bool) (a b : Nat) :
    shareHomes true signed a b = true ↔
      a + b ≤ 2 ∧ (a ≤ 1 ∧ b ≤ 1 ∨ signed = true) := by
  simp [shareHomes]
  omega

inductive Security where
  | recorded
  | protectionInForce19860816IsOnlyDefect
  | tenantStock216 (pledged cannotPledge acquisitionProvedToSecretary : Bool)
  | unsecured
  deriving Repr, ToJson, FromJson

def secured : Security → Bool
  | .unsecured => false
  | .tenantStock216 pledge prohibited proved => pledge || (prohibited && proved)
  | _ => true

def trustHome (heldByEstateOrTrust provedBeneficiaryHome presentInterest residue : Bool) :=
  heldByEstateOrTrust && provedBeneficiaryHome && (presentInterest || residue)

theorem tenant_and_trust (a b c d : Bool) :
    (secured (.tenantStock216 a b c) = true ↔ a = true ∨ (b = true ∧ c = true)) ∧
    (trustHome a b c d = true ↔ a = true ∧ b = true ∧ (c = true ∨ d = true)) := by
  simp [secured,trustHome,and_assoc]

inductive Dwelling where
  | house | apartment | condominium | nontransientMobileHome | other
  deriving DecidableEq, Repr, ToJson, FromJson

def housingUse (home : Residence) (kind : Dwelling) (traced older1982 : Bool) :=
  older1982 || (traced && (home == .principal || kind != .other))

theorem housing_exception (home : Residence) (d : Dwelling) (acquired preJuly1982 : Bool) :
    housingUse home d acquired preJuly1982 = true ↔
    preJuly1982 = true ∨ (acquired = true ∧ (home = .principal ∨ d ≠ .other)) := by
  simp [housingUse]

/-- One refinancing. Its date and term are the FIRST for a balloon.
    The borrower substantiates amortization and the pre-refinance balance. -/
structure Refinancing where
  date : Date
  originalMaturity : Date
  originalAmortizes : Bool
  firstMaturity : Date
  immediatelyBefore : Nat
  /-- Portion of cash-out spent substantially improving this same home.
      Remainder is private consumption. -/
  improvements : Nat
  deriving Repr, ToJson, FromJson

def lastProtected (r : Refinancing) : Nat :=
  if r.originalAmortizes then r.originalMaturity.stamp
  else min r.firstMaturity.stamp (r.date.stamp + 300000)

theorem balloon_term (r : Refinancing) (d : Date) (balloon : r.originalAmortizes = false) :
    d.stamp ≤ lastProtected r ↔
    d.stamp ≤ r.firstMaturity.stamp ∧ d.stamp ≤ r.date.stamp + 300000 := by
  simp [lastProtected,balloon]; omega

structure Tranche where
  tracedAcquisition : Bool
  origin : Date
  continuouslySecuredSince19871013 : Bool
  pre1982PrincipalOrFamilyDwellingAtBorrowing : Bool
  binding : Option Contract
  refinancing : Option Refinancing
  principal : Nat
  deriving Repr, ToJson, FromJson

structure Split where
  grandfather : Nat := 0
  legacy : Nat := 0
  modern : Nat := 0
  privateUse : Nat := 0
  deriving DecidableEq, Repr, ToJson

def Split.acquired (s : Split) := s.grandfather + s.legacy + s.modern
def Split.size (s : Split) := s.acquired + s.privateUse

def Split.add (s t : Split) : Split :=
  ⟨s.grandfather+t.grandfather,s.legacy+t.legacy,s.modern+t.modern,s.privateUse+t.privateUse⟩

/-- Preserve only the portion refinanced, with the original dating only
    during the protected term. A qualifying new improvement has its own date. -/
def loanKind (n : Nat) (gf acquisition legacy : Bool) : Split :=
  if gf then ⟨n,0,0,0⟩ else if !acquisition then ⟨0,0,0,n⟩
  else if legacy then ⟨0,n,0,0⟩ else ⟨0,0,n,0⟩

def retained (prior current : Nat) := min prior current
def improvement (prior current spent : Nat) := min (current-prior) spent

def oldDate (date : Date) (contract : Option Contract) :=
  date.stamp ≤ 20171215 || (date.stamp ≤ 20180401 && contract.any protectedPurchase)

def trace (p : Tranche) (whenDue : Nat) : Split :=
  let origin := p.origin.stamp ≤ 19871013 && p.continuouslySecuredSince19871013
  let old := oldDate p.origin p.binding
  match p.refinancing with
  | none => loanKind p.principal origin p.tracedAcquisition old
  | some r =>
    let remains := decide (whenDue ≤ lastProtected r)
    let legacy := if remains then old else oldDate r.date none
    let kept := loanKind (retained r.immediatelyBefore p.principal)
      (origin && remains) p.tracedAcquisition legacy
    let improve := improvement r.immediatelyBefore p.principal r.improvements
    let fresh := loanKind improve false true (oldDate r.date none)
    kept.add (fresh.add {privateUse := p.principal - r.immediatelyBefore - improve})

theorem refinancing_cap (prior current spent : Nat) :
    retained prior current ≤ prior ∧
    improvement prior current spent ≤ current-prior ∧
    retained prior current + improvement prior current spent +
      (current-prior-improvement prior current spent) = current := by
  unfold retained improvement
  omega

private theorem kind_size (a b c : Bool) (n : Nat) :
    (loanKind n a b c).size = n := by
  cases a <;> cases b <;> cases c <;> simp [loanKind,Split.size,Split.acquired]

private theorem join_size (s t : Split) : (s.add t).size = s.size+t.size := by
  simp only [Split.size,Split.acquired,Split.add]
  omega

theorem trace_preserves (t : Tranche) (day : Nat) : (trace t day).size = t.principal := by
  unfold trace
  cases t.refinancing with
  | none => exact kind_size _ _ _ _
  | some r =>
    simp only [join_size,kind_size]
    unfold Split.size Split.acquired
    have h := (refinancing_cap r.immediatelyBefore t.principal r.improvements).2.2
    simp only [Nat.zero_add]
    omega

/-- Pub. 936 mixed mortgage principal payments go to private, then
    grandfathered, then acquisition. One acquisition bucket at a time. -/
structure Mixed where
  consumption : Nat
  grandfather : Nat
  acquisition : Nat
  deriving DecidableEq, Repr, ToJson

def repay (m : Mixed) (paid : Nat) : Mixed :=
  ⟨m.consumption-paid, m.grandfather-(paid-m.consumption),
    m.acquisition-(paid-m.consumption-m.grandfather)⟩

theorem pay_order (m : Mixed) (paid : Nat) :
    let after := repay m paid
    (paid ≤ m.consumption → after.grandfather = m.grandfather) ∧
    (paid ≤ m.consumption + m.grandfather → after.acquisition = m.acquisition) ∧
    after.consumption + after.grandfather + after.acquisition =
      m.consumption + m.grandfather + m.acquisition - paid := by
  simp only [repay]; omega

def balances (m : Mixed) : List Nat → List Mixed
  | [] => []
  | x :: xs => let after := repay m x; after :: balances after xs

theorem publication_936 :
    ((balances ⟨20000,0,180000⟩ (List.replicate 10 1000)).map Mixed.acquisition).sum / 12 = 150000 ∧
    ((balances ⟨10000,0,180000⟩ (List.replicate 12 1000)).map Mixed.acquisition).sum / 12 = 179750 := by
  decide +kernel

end TaxLaw.Interest
