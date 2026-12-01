import TaxLaw.StatutoryCheck
import TaxLaw.InterestInstruments
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalHomeAcquisition
open Lean StatutoryCheck

open California (Date)
open Interest (Residence Security Split)

-- The principal and the single designated other home are common to
-- both spouses. Select the residence(s) this spouse may claim.
inductive Selection where
  | jointOrUnmarried | separatePrincipal | separateOther
  | bothByWrittenConsent | cededByWrittenConsent
  deriving Repr, DecidableEq, ToJson, FromJson

def selected (p : Selection) (h : Residence) :=
  match p with
  | .separatePrincipal => h == Residence.principal
  | .separateOther => h != Residence.principal
  | .cededByWrittenConsent => false
  | _ => true

structure Home where
  atAccrual : Residence
  security : Security
  -- For §163(h)(5)(D) the residence is that of the named
  -- beneficiary. Provide any present and residuary interests.
  beneficiaryInterestsIfEstateOrTrust : Option (Bool × Bool)
  electedUnsecured1163_10T : Bool
  deriving Repr, ToJson, FromJson

def securedResidence (p : Selection) (h : Home) :=
  !h.electedUnsecured1163_10T && Interest.secured h.security &&
    selected p h.atAccrual && Interest.residence h.atAccrual &&
    h.beneficiaryInterestsIfEstateOrTrust.all (fun v => v.1 || v.2)

def qualified (p : Selection) (h : Home) : Prop :=
  (match h.atAccrual with
    | .principal => p ≠ .cededByWrittenConsent ∧ p ≠ .separateOther
    | .second chosen rented own fair =>
        p ≠ .cededByWrittenConsent ∧ p ≠ .separatePrincipal ∧ chosen ∧
          (rented = false ∨ (14 < own ∧ fair < 10*own))
    | .other => False) ∧
  h.electedUnsecured1163_10T = false ∧
  Interest.secured h.security ∧ h.beneficiaryInterestsIfEstateOrTrust ≠ some (false,false)

theorem couple_and_beneficiary (p : Selection) (h : Home) :
    securedResidence p h = true ↔ qualified p h := by
  have k : h.beneficiaryInterestsIfEstateOrTrust.all (fun v => v.1 || v.2) = true ↔
      h.beneficiaryInterestsIfEstateOrTrust ≠ some (false,false) := by
    cases h.beneficiaryInterestsIfEstateOrTrust with
    | none => simp
    | some v => cases v; simp; grind
  simp only [securedResidence,qualified,Bool.and_eq_true,k]
  cases h.atAccrual <;> cases p <;> simp [selected,Interest.residence,Interest.usedAsHome] <;> grind

structure Renewal where
  date : Date
  maturity : Date
  oldBalanceCents : Nat
  newBalanceCents : Nat
  securedBySameResidence : Bool
  deriving Repr, ToJson, FromJson

def rolledAmount (n : Nat) (r : Renewal) :=
  if r.securedBySameResidence then min (min n r.oldBalanceCents) r.newBalanceCents else 0

def successive : Nat → List Renewal → Nat
  | n,[] => n
  | n,r::rs => successive
      (if r.securedBySameResidence then min r.newBalanceCents (min r.oldBalanceCents n) else 0) rs

theorem each_refinance_cap (rs : List Renewal) (n : Nat) :
    rs.foldl rolledAmount n = successive n rs ∧ successive n rs ≤ n := by
  induction rs generalizing n with
  | nil => simp [successive]
  | cons r rs ih =>
    simp only [List.foldl_cons,successive]
    have h := ih (rolledAmount n r)
    unfold rolledAmount at *
    grind

-- New acquisition or improvement uses of a cash-out start a new
-- tranche. Supply monthly balances net of principal payments using
-- Pub. 936's payment ordering (Interest.repay). Group equal balances
-- by the time weights used in the elected annual averaging method.
structure Tranche where
  atDay : Date
  weight : Nat
  balanceCents : Nat
  home : Home
  incurred : Date
  principalAtIssueCents : Nat
  acquisitionConstructionImprovement : Bool
  securedOnAndSince19871013 : Bool
  contract : Option Mortgage.Contract
  amortizing : Bool
  originalMaturity : Date
  renewals : List Renewal
  interestAndPointsCents : Nat
  deriving Repr, ToJson, FromJson

def datingProtected (x : Tranche) :=
  match x.renewals with
  | [] => true
  | first::_ => x.atDay.stamp ≤
      if x.amortizing then x.originalMaturity.stamp
      else min first.maturity.stamp (first.date.stamp+300000)

def grandfather (x : Tranche) :=
  x.incurred.stamp ≤ 19871013 && x.securedOnAndSince19871013 && datingProtected x

def legacy (x : Tranche) :=
  if datingProtected x then Interest.oldDate x.incurred x.contract
  else x.renewals.getLast?.any fun last => Interest.oldDate last.date none

def kept (x : Tranche) :=
  min x.balanceCents (x.renewals.foldl rolledAmount x.principalAtIssueCents)

def segment (p : Selection) (x : Tranche) : Split :=
  if securedResidence p x.home then
    let s := Interest.loanKind (x.weight*kept x) (grandfather x)
      x.acquisitionConstructionImprovement (legacy x)
    s.add {privateUse := x.weight*(x.balanceCents-kept x)}
  else {}

noncomputable def debts (p : Selection) (x : Tranche) : Split := by
  classical
  let a := min (successive x.principalAtIssueCents x.renewals) x.balanceCents
  let traced := a * x.weight
  let excess := (x.balanceCents-a)*x.weight
  exact if ¬qualified p x.home then {}
    else if grandfather x then ⟨traced,0,0,excess⟩
    else if x.acquisitionConstructionImprovement then
      if legacy x then ⟨0,traced,0,excess⟩ else ⟨0,0,traced,excess⟩
    else ⟨0,0,0,traced+excess⟩

theorem category (p : Selection) (x : Tranche) : segment p x = debts p x := by
  have h := couple_and_beneficiary p x.home
  simp only [debts,segment,kept,(each_refinance_cap x.renewals x.principalAtIssueCents).1]
  simp only [Interest.loanKind,Interest.Split.add]
  grind

def goodDates (day previous : Nat) : List Renewal → Bool
  | [] => true
  | a::rs => a.date.valid && previous ≤ a.date.stamp && a.date.stamp ≤ day &&
    a.maturity.valid && a.date.stamp ≤ a.maturity.stamp && goodDates day a.date.stamp rs

def supported (x : Tranche) :=
  x.atDay.valid && x.incurred.valid && x.incurred.stamp ≤ x.atDay.stamp &&
    goodDates x.atDay.stamp x.incurred.stamp x.renewals &&
    (x.renewals.isEmpty || !x.amortizing || x.originalMaturity.valid) &&
    x.contract.all (fun b => b.entered.valid && b.closeBy.valid && b.purchased.valid)

end TaxLaw.CheckFederalHomeAcquisition
