import TaxLaw.StatutoryCheck
import TaxLaw.RealtyElection

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean

/-- §594(a),(b). The last field is the separate department's §816 status. -/
structure MutualBank where
  mutualSavingsBank : Bool
  stockRepresentedByShares : Bool
  stateLawPermitsLifeInsurance : Bool
  separateDepartmentConductsLifeBusiness : Bool
  separateBooks : Bool
  departmentQualifiesUnder816 : Bool
  deriving Repr, ToJson, FromJson

def splitBank (b : MutualBank) :=
  b.mutualSavingsBank && !b.stockRepresentedByShares && b.stateLawPermitsLifeInsurance &&
    b.separateDepartmentConductsLifeBusiness && b.separateBooks && b.departmentQualifiesUnder816

def Department (b : MutualBank) : Prop :=
  b.mutualSavingsBank ∧ b.stateLawPermitsLifeInsurance ∧ b.separateDepartmentConductsLifeBusiness ∧
  b.separateBooks ∧ ¬b.stockRepresentedByShares ∧ b.departmentQualifiesUnder816

theorem separate_department (b : MutualBank) : splitBank b ↔ Department b := by
  simp [Department, splitBank]
  grind

/-- Taxable amounts enter in cents after the adjustments of the applicable
    tax-base provisions. Multiplication yields hundredths of a cent. -/
def federalAmount (taxable : Int) : Nat := 21 * taxable.toNat

def Amount11 (taxable : Int) (tax : Nat) : Prop :=
  (taxable ≤ 0 ∧ tax = 0) ∨ (0 < taxable ∧ (tax : Int) = taxable * 21)

theorem twenty_one (b : Int) (t : Nat) : federalAmount b = t ↔ Amount11 b t := by
  unfold federalAmount Amount11
  omega

inductive Jurisdiction11 where
  | otherTaxpayer | domesticCorporation | foreignCorporation
  deriving Repr, ToJson, FromJson, DecidableEq

/-- Only legal statuses under *other* provisions. Missing taxable-income
    amounts cannot be read as zero. A RIC or REIT label alone does not
    certify that the tax of subchapter M applies. -/
inductive OtherStatute where
  | chapterL | chapterM | section501a | election1363a | remic860A | disc991
  | furtherExemption (statuteOrTreaty : String)
  deriving Repr, ToJson, FromJson, DecidableEq

structure Connection882 where
  conductedUSTradeOrBusiness : Bool
  deemedTradeIncluding897 : Bool
  realtyAndInterest : EnterpriseLaw.ForeignAssets
  deriving Repr, ToJson, FromJson

def engaged (f : Connection882) :=
  f.conductedUSTradeOrBusiness || f.deemedTradeIncluding897 ||
    EnterpriseLaw.specialECI f.realtyAndInterest > 0

def ReachedBy882 (f : Connection882) : Prop :=
  let a := f.realtyAndInterest
  f.conductedUSTradeOrBusiness ∨ f.deemedTradeIncluding897 ∨
    (a.otherwiseNonECIUnitedStatesRealty > 0 ∧
      EnterpriseLaw.On a.election (decide (0 < a.otherwiseNonECIUnitedStatesRealty))) ∨
    (a.createdInOrUnderLawOfPossession ∧ a.conductsBankingInPossession ∧
      0 < a.nonportfolioUSObligationInterestNotAlreadyConnected)

theorem foreign_connections (q : Connection882) : engaged q ↔ ReachedBy882 q := by
  have h := EnterpriseLaw.persists_to_later_years q.realtyAndInterest.election
    (decide (0 < q.realtyAndInterest.otherwiseNonECIUnitedStatesRealty))
  unfold engaged ReachedBy882 EnterpriseLaw.specialECI EnterpriseLaw.convertIncome
    EnterpriseLaw.reservedInterest
  grind

structure FederalYear where
  organization : Jurisdiction11
  savings : Option MutualBank
  otherStatute : Option OtherStatute
  foreignConnection : Option Connection882
  taxableIncomeCents : Option Int
  taxableEffectivelyConnectedIncomeCents : Option Int
  deriving Repr, ToJson, FromJson

inductive Assessment11 where
  | under594 (limit55By882 : Bool)
  | elsewhere (statute : OtherStatute) (limit55By882 : Bool)
  | excludedBy882Including55
  | domestic (hundredthsOfCent : Nat)
  | foreign11And55LimitedBy882 (hundredthsOfCent : Nat)
  deriving Repr, ToJson, DecidableEq

def bill11 (foreign : Bool) : Option Int → Outcome Assessment11
  | none => .needs (if foreign then "Taxable effectively connected income under §882" else "Taxable income")
  | some n =>
    let t := federalAmount n
    if foreign then .special (.foreign11And55LimitedBy882 t) else .ordinary (.domestic t)

def Billed11 (foreign : Bool) (base : Option Int) (v : Outcome Assessment11) : Prop :=
  (base = none ∧ v = .needs (if foreign then "Taxable effectively connected income under §882" else "Taxable income")) ∨
  ∃ b t, base = some b ∧ Amount11 b t ∧
    (if foreign then v = .special (.foreign11And55LimitedBy882 t) else v = .ordinary (.domestic t))

theorem billed11 (f : Bool) (b : Option Int) (v : Outcome Assessment11) :
    bill11 f b = v ↔ Billed11 f b v := by
  cases b <;> cases f <;> simp [bill11, Billed11, ← twenty_one, eq_comm]

def run11 (x : FederalYear) : Outcome Assessment11 :=
  if x.organization == .otherTaxpayer then .outside
  else
    let foreign := x.organization == .foreignCorporation
    if x.savings.any splitBank then .special (.under594 foreign)
    else match x.otherStatute with
    | some s => .special (.elsewhere s foreign)
    | none =>
      if !foreign then bill11 false x.taxableIncomeCents
      else match x.foreignConnection with
      | none => .needs "US business, deemed trade, real estate election and possession bank interest"
      | some f =>
        if engaged f then bill11 true x.taxableEffectivelyConnectedIncomeCents
        else .special .excludedBy882Including55

def Foreign11 (x : FederalYear) (v : Outcome Assessment11) : Prop :=
  (x.foreignConnection = none ∧
   v = .needs "US business, deemed trade, real estate election and possession bank interest") ∨
  ∃ f, x.foreignConnection = some f ∧
    ((¬ReachedBy882 f ∧ v = .special .excludedBy882Including55) ∨
     (ReachedBy882 f ∧ Billed11 true x.taxableEffectivelyConnectedIncomeCents v))

def Law11 (x : FederalYear) (v : Outcome Assessment11) : Prop :=
  let specialBank := ∃ b, x.savings = some b ∧ Department b
  let foreign := decide (x.organization = .foreignCorporation)
  (x.organization = .otherTaxpayer ∧ v = .outside) ∨
  (x.organization ≠ .otherTaxpayer ∧
    ((specialBank ∧ v = .special (.under594 foreign)) ∨
     (¬specialBank ∧ ∃ s, x.otherStatute = some s ∧ v = .special (.elsewhere s foreign)) ∨
     (¬specialBank ∧ x.otherStatute = none ∧
       ((x.organization = .domesticCorporation ∧ Billed11 false x.taxableIncomeCents v) ∨
        (x.organization = .foreignCorporation ∧ Foreign11 x v)))))

theorem taxes11 (x : FederalYear) (v : Outcome Assessment11) : run11 x = v ↔ Law11 x v := by
  have bank : (∃ b, x.savings = some b ∧ Department b) ↔ x.savings.any splitBank := by
    cases x.savings <;> simp [← separate_department]
  simp only [Law11, bank, Foreign11, ← billed11, ← foreign_connections]
  cases h : x.organization <;> cases s : x.otherStatute <;> cases f : x.foreignConnection <;>
    simp [run11, h, s, f] <;> grind

def ordinaryYear : FederalYear := ⟨.domesticCorporation,none,none,none,some 10000000,none⟩
def corporation11 : Rule := rule Law11 run11 taxes11 ordinaryYear

def rentalConnection : Connection882 :=
  ⟨false,false,⟨⟨.continuing,.unchanged,true,false⟩,2000,0,false,false⟩⟩
theorem residence_selects_the_base :
    let x := {ordinaryYear with organization := .foreignCorporation, foreignConnection := some rentalConnection,
                                taxableEffectivelyConnectedIncomeCents := some 1200}
    run11 ordinaryYear = .ordinary (.domestic 210000000) ∧
    run11 x = .special (.foreign11And55LimitedBy882 25200) ∧
    run11 {x with otherStatute := some .chapterM} = .special (.elsewhere .chapterM true) ∧
    run11 {x with foreignConnection := some {rentalConnection with
      realtyAndInterest := {rentalConnection.realtyAndInterest with otherwiseNonECIUnitedStatesRealty := 0}}} =
      .special .excludedBy882Including55 := by decide +kernel

end TaxLaw.CheckCorporate
