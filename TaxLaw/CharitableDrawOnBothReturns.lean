import TaxLaw.CharityAndIRABasis
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)
/-- One live resident with same federal and state IRA basis, adjustment
    for §219, and public cash donation. Direct gifts count towards the
    RMD, even if only part of a gift can be excluded under §408(d)(8). -/
structure IRACharityReturn where
  personal : Personal.Input
  gift : FromIRA
  adjustedPriorBalancesCents : List Nat
  uniformTableLiveOwnerNoPriorDue : Bool
  sameBasisAmountsBothAndCashDeductionOnly : Bool
  correction : Retirement.Correction := {}
  deriving Repr, ToJson, FromJson

def donationFacts (p : IRACharityReturn) :=
  ObligatedOwner.mk p.personal.base.household.head.age p.adjustedPriorBalancesCents
       p.uniformTableLiveOwnerNoPriorDue

def planShortfall (p : IRACharityReturn) (required : Nat) : DrawFailure :=
  let paid := p.gift.gift.amount*100
  let deadlineThisYear := if (donationFacts p).ageDuring2025=73 then 0 else required
  ⟨.account408a,deadlineThisYear,paid,p.correction.reasonableErrorStepsAndFullWaiverGranted,0,
    ⟨deadlineThisYear-paid,.ordinary,false⟩,p.correction,true⟩

def postDonation (p : IRACharityReturn) (v : DirectEffect) :=
  let h := p.personal.base.household
  let next := {h with
    iraDistributions := v.taxable
    charitableCash := h.charitableCash+v.offeredForItemization}
  {p.personal with base := {p.personal.base with household := next}}

def supportedGifts (x : IRACharityReturn) :=
  Retirement.resident x.personal && Retirement.validDates x.personal x.gift.born x.gift.paid &&
   x.personal.donations?.isNone && x.personal.base.california.items.charityDifference == 0 &&
   x.sameBasisAmountsBothAndCashDeductionOnly

structure QCDReturn where
  gift : DirectEffect
  due : Option Date × Nat
  pendingToAprilCents : Nat
  missed : DrawCharge
  owner : Personal.Output
  deriving Repr, ToJson

def completeGift (p : IRACharityReturn) (gift : DirectEffect) (due : Option Date × Nat)
    (excise : DrawCharge) (r : Personal.Output) : QCDReturn :=
  ⟨gift,due,due.2 - p.gift.gift.amount*100 - excise.missedCents,excise,Remuneration.schedule2 r excise.taxDollars⟩

def charityDue (x : IRACharityReturn) : Except String QCDReturn :=
  if !supportedGifts x then .error "Verify one live resident owner, identical state basis, no overlapping IRA entries and public cash gift."
  else match outrightIRA x.gift,requiredIRA (donationFacts x) with
  | some (some gift),some due =>
    match exciseForRMD (planShortfall x due.2) with
    | some (some c) => (Personal.calculate (postDonation x gift)).map (completeGift x gift due c)
    | _ => .error "Establish shortfall, correction dates and any waiver under Form 5329."
  | _,_ => .error "Verify QCD eligibility, value and cost of all IRAs, §219 offsets and applicable RMD table."

def JointGift (p : IRACharityReturn) (v : QCDReturn) :=
  supportedGifts p ∧ outrightIRA p.gift = some (some v.gift) ∧
  requiredIRA (donationFacts p) = some v.due ∧
  exciseForRMD (planShortfall p v.due.2) = some (some v.missed) ∧
  ∃ r, Personal.calculate (postDonation p v.gift) = .ok r ∧ completeGift p v.gift v.due v.missed r = v

theorem income_itemization_and_excise (p : IRACharityReturn) (v : QCDReturn) :
    charityDue p = .ok v ↔ JointGift p v := by
  constructor
  · unfold charityDue
    intro h
    obtain ⟨pass,second⟩ := unlessError _ _ _ h
    split at second <;> try contradiction
    next e d gift due =>
      split at second <;> try contradiction
      next c rate =>
        cases t:Personal.calculate (postDonation p e) <;> simp [t,Except.map] at second
        subst v
        exact ⟨by simpa using pass,gift,due,rate,_,t,rfl⟩
  · rintro ⟨pass,g,d,c,r,t,v⟩
    simp [charityDue,pass,g,d,c,t,Except.map,v]

theorem two_due_years_one_balance (x : IRACharityReturn) (v : QCDReturn)
    (h : JointGift x v) :
    v.owner.netTax = v.owner.federal.line.netTax + v.owner.california.netTax ∧
    v.pendingToAprilCents+v.missed.missedCents = v.due.2-x.gift.gift.amount*100 ∧
    ((donationFacts x).ageDuring2025=73 → v.missed.taxDollars=0) ∧
    ((donationFacts x).ageDuring2025≠73 → v.pendingToAprilCents=0) := by
  obtain ⟨_,_,_,c,r,paid,returned⟩ := h
  obtain ⟨i,_,rfl⟩ := Personal.selected_return _ _ paid
  have b := (Remuneration.tax_balance _ v.missed.taxDollars (Personal.net_balance (postDonation x v.gift) i)).1
  have owner := congrArg QCDReturn.owner returned
  have wait := congrArg QCDReturn.pendingToAprilCents returned
  simp only [completeGift] at owner wait
  constructor
  · rw [←owner]; exact b
  have charge : Charge4974 (planShortfall x v.due.2) v.missed := by
    have p := (apply_before_reduction _ _).mp c
    grind
  simp only [Charge4974,planShortfall] at charge
  by_cases a:(donationFacts x).ageDuring2025=73 <;> simp [a] at charge ⊢ <;> grind

def amyReturn (offset : Nat) : IRACharityReturn :=
  ⟨Retirement.forOwner 75,{amy with gift := {amy.gift with deductions219StartingYear70half := offset}},
    [3000000],true,true,{}⟩

def charityShort (correctionLate : Bool) : IRACharityReturn :=
  let source := Retirement.shortIRA 74 (noticeInJuly correctionLate)
  ⟨source.personal,⟨source.birth,source.donationPaidOn,⟨true,7000,0,0⟩,false,false,true,255000,0,true⟩,
    source.yearEnd2024BalancesCents,true,true,source.correction⟩
end TaxLaw.RetirementLaw
