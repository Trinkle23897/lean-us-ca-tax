import TaxLaw.CheckCorporateFederal
import TaxLaw.CheckCorporateEstateOfficers

namespace TaxLaw.IndependentCompanyEstate
open StatutoryCheck CheckCorporate CheckCorporate.EstateOfficers

/-- An appointment can be as executor or administrator. A single person must
    satisfy both remaining requirements. Possession need not have positive value. -/
def serves (o : Officer) :=
  (o.actingInCalifornia || o.actingElsewhereInUS) && o.qualified

/-- §§2203 and 2002, 26 CFR §20.2002-1. Include all decedent property actually
    or constructively possessed, counted once. Use the common unpaid balance. -/
def predictEstate (x : Record) : Outcome Responsibility :=
  let unpaid := x.estateTaxAssessedCents - x.alreadyPaidOrSatisfiedCents
  if x.ownAppointment.any serves then
    .ordinary ⟨true, false, unpaid, unpaid, false⟩
  else if x.othersAppointed.any serves || x.decedentPropertyInPossession.isEmpty then
    .ordinary ⟨false, false, unpaid, 0, false⟩
  else
    let value := (x.decedentPropertyInPossession.map Possessed.valueCents).sum
    .ordinary ⟨true, false, unpaid, min value unpaid, false⟩

theorem estate_agrees (x : Record) :
    (EstateOfficers.representative true).run x = predictEstate x := by
  change Outcome.ordinary (liability true x) = _
  have h : acts true = serves := by
    funext o
    simp [acts, serves, Bool.and_comm]
  have p : hasProperty true x = !x.decedentPropertyInPossession.isEmpty := by
    unfold hasProperty
    cases x.decedentPropertyInPossession <;> simp
  unfold liability represents Legacy.representative named other payOfficer predictEstate
  rw [p, h]
  cases x.ownAppointment.any serves <;> cases x.othersAppointed.any serves <;>
    cases x.decedentPropertyInPossession.isEmpty <;> simp [Nat.min_comm]

def holder : Record :=
  ⟨none, [], [⟨.constructive, true, 4000000⟩], .none, 4000000, 12000000, 0⟩

def acting : Officer := ⟨.administrator, true, false, true⟩

theorem estate_roles :
    let official := {holder with ownAppointment := some acting, othersAppointed := [acting]}
    liability true official = ⟨true, false, 12000000, 12000000, false⟩ ∧
    liability true holder = ⟨true, false, 12000000, 4000000, false⟩ ∧
    liability true {holder with othersAppointed := [acting]} =
      ⟨false, false, 12000000, 0, false⟩ ∧
    liability true {holder with alreadyPaidOrSatisfiedCents := 9900000} =
      ⟨true, false, 2100000, 2100000, false⟩ := by decide +kernel

theorem possession_and_individual_qualification :
    let people := [{acting with qualified := false}, {acting with actingElsewhereInUS := false}]
    let x := {holder with othersAppointed := people}
    liability true x = liability true holder ∧
    liability true {x with decedentPropertyInPossession := [⟨.actual, false, 0⟩]} =
       ⟨true, false, 12000000, 0, false⟩ ∧
    liability true {x with decedentPropertyInPossession := []} =
       ⟨false, false, 12000000, 0, false⟩ := by decide +kernel

/-- §594(a),(b) imposes two partial taxes in lieu of §11(a). -/
def bank594 (b : MutualBank) :=
  !b.stockRepresentedByShares && b.mutualSavingsBank && b.stateLawPermitsLifeInsurance &&
    b.separateBooks && b.separateDepartmentConductsLifeBusiness && b.departmentQualifiesUnder816

/-- §882(a),(d),(e). The election history reflects any timely rescission
    with effect from the initial year. Gross amounts are residual non-ECI. -/
def connection (f : Connection882) : Bool :=
  let a := f.realtyAndInterest
  let e := a.election
  let elect := e.current == .elect && e.mannerAndTimePrescribed
  let takesEffect := match e.history with
    | .never => elect
    | .continuing => !(e.current == .revoke && e.secretaryConsent && e.mannerAndTimePrescribed)
    | .revoked years => elect && (5 ≤ years || e.secretaryConsent)
  f.conductedUSTradeOrBusiness || f.deemedTradeIncluding897 ||
    (takesEffect && 0 < a.otherwiseNonECIUnitedStatesRealty) ||
    (a.conductsBankingInPossession && a.createdInOrUnderLawOfPossession &&
      0 < a.nonportfolioUSObligationInterestNotAlreadyConnected)

theorem connection_agrees (f : Connection882) : engaged f = connection f := by
  unfold connection engaged EnterpriseLaw.specialECI EnterpriseLaw.reservedInterest
    EnterpriseLaw.convertIncome EnterpriseLaw.chosen EnterpriseLaw.waitOver
  cases h : f.realtyAndInterest.election.history <;> simp [h] <;> grind

/-- §11(b). The exact unit for tax on a cent-denominated base is 1/100 cent. -/
def levy (foreign : Bool) (base : Option Int) : Outcome Assessment11 :=
  match foreign, base with
  | true, none => .needs "Taxable effectively connected income under §882"
  | false, none => .needs "Taxable income"
  | true, some b => .special (.foreign11And55LimitedBy882 (b * 21).toNat)
  | false, some b => .ordinary (.domestic (b * 21).toNat)

/-- §11(c) routes the direct tax. A foreign company retains the §11(d)
    restriction on §55 regardless of which regime determines the regular tax. -/
def predictCompany (x : FederalYear) : Outcome Assessment11 :=
  let foreign := x.organization == .foreignCorporation
  if x.organization == .otherTaxpayer then .outside
  else if x.savings.any bank594 then .special (.under594 foreign)
  else match x.otherStatute with
    | some regime => .special (.elsewhere regime foreign)
    | none => if foreign then
        match x.foreignConnection with
        | none => .needs "US business, deemed trade, real estate election and possession bank interest"
        | some f =>
          if connection f then levy true x.taxableEffectivelyConnectedIncomeCents
          else .special .excludedBy882Including55
      else levy false x.taxableIncomeCents

theorem company_agrees (x : FederalYear) : corporation11.run x = predictCompany x := by
  change run11 x = _
  have hb : splitBank = bank594 := by
    funext b
    simp [splitBank, bank594, Bool.and_comm, Bool.and_left_comm]
  have hl (f : Bool) (b : Option Int) : bill11 f b = levy f b := by
    cases b <;> cases f <;> simp [bill11, levy, federalAmount] <;> omega
  cases j : x.organization <;> cases t : x.otherStatute <;>
    cases a : x.foreignConnection <;> simp [run11, predictCompany, hb, hl, connection_agrees, j,t,a]

/-- 26 CFR §1.871-10(d)(1)(i), first ever election. The effective filing
    dates (YYYYMMDD) account for any applicable extension. Proper filing
    includes all required amended returns or claims for the affected years. -/
def afterFirstWithdrawal (f : Connection882) (firstElectionYear removedFromYear
    filedOn initial6511LastDay : Nat) : Connection882 :=
  let a := f.realtyAndInterest
  let e := a.election
  if e.history == .continuing && e.current == .revoke && e.mannerAndTimePrescribed && !e.secretaryConsent &&
      firstElectionYear == removedFromYear && removedFromYear ≤ 2025 && filedOn ≤ initial6511LastDay then
    { f with realtyAndInterest := { a with election := ⟨.never, .unchanged, true, false⟩ } }
  else f

theorem timely_first_withdrawal (f : Connection882) (year filed lastDay : Nat)
    (h : f.realtyAndInterest.election = ⟨.continuing, .revoke, true, false⟩)
    (y : year ≤ 2025) (t : filed ≤ lastDay) :
    engaged (afterFirstWithdrawal f year year filed lastDay) =
      (f.conductedUSTradeOrBusiness || f.deemedTradeIncluding897 ||
        (f.realtyAndInterest.conductsBankingInPossession &&
         f.realtyAndInterest.createdInOrUnderLawOfPossession &&
         0 < f.realtyAndInterest.nonportfolioUSObligationInterestNotAlreadyConnected)) := by
  have noNew : (EnterpriseLaw.Act.unchanged == .elect) = false := by decide
  simp [connection_agrees, connection, afterFirstWithdrawal, h, y, t, noNew]

def rent : Connection882 :=
  ⟨false, false, ⟨⟨.continuing, .revoke, true, false⟩, 2000000, 0, false, false⟩⟩

def landlord (f : Connection882) : FederalYear :=
  { ordinaryYear with organization := .foreignCorporation, foreignConnection := some f,
                      taxableEffectivelyConnectedIncomeCents := some 2000000 }

theorem company_bases :
    run11 ordinaryYear = .ordinary (.domestic 210000000) ∧
    run11 {ordinaryYear with taxableIncomeCents := some (-1)} = .ordinary (.domestic 0) ∧
    run11 {ordinaryYear with taxableIncomeCents := none} = .needs "Taxable income" ∧
    run11 {landlord rent with otherStatute := some .chapterL} = .special (.elsewhere .chapterL true) ∧
    run11 (landlord rent) = .special (.foreign11And55LimitedBy882 42000000) := by decide +kernel

theorem initial_year_window :
    run11 (landlord (afterFirstWithdrawal rent 2025 2025 20290615 20290615)) =
      .special .excludedBy882Including55 ∧
    run11 (landlord (afterFirstWithdrawal rent 2025 2025 20290616 20290615)) =
      .special (.foreign11And55LimitedBy882 42000000) ∧
    run11 (landlord (afterFirstWithdrawal rent 2020 2025 20260701 20240617)) =
      .special (.foreign11And55LimitedBy882 42000000) := by decide +kernel

end TaxLaw.IndependentCompanyEstate
