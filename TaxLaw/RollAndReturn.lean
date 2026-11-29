import TaxLaw.RollAmounts
namespace TaxLaw.RealLaw
open Lean
open CountyCharge (RollAndPayments Result)
def assessedYear (x : RollAndPayments) : Unit := ⟨x.plan.assessment,x.plan.marketDollars⟩
def countyOrder (x : RollAndPayments) : Election := ⟨x.plan.evenOrder?,2025⟩
def basicLevy (x : RollAndPayments) (v : Result) : Entry :=
   ⟨v.paid.bill.taxableCents,10000,binding (countyOrder x)⟩
def personalRoll (x : RollAndPayments) (v : Result) : Amounts :=
   ⟨v.paid.bill.totalCents,0,x.plan.oddCentToSecond⟩
def EnteredOnRoll (x : RollAndPayments) (v : Result) (o : Bool) (u : Realty.Occupation)
    (t : Realty.FilingTime) : Prop :=
  let b := v.paid.bill
  eligibleAmount (dwellingOf x.plan.lien o u t) = some b.exemptCents ∧
  indexedCents x.plan.assessment = b.factoredCents ∧ appraise (assessedYear x) = b.assessedCents ∧
  b.taxableCents = b.assessedCents - b.exemptCents ∧
  b.basicCents = collected (basicLevy x v) ∧ b.totalCents = b.basicCents+b.debtCents+b.directCents ∧
  (∀ debt ∈ x.plan.outstandingDebts, CountyCharge.constitutional debt) ∧
  installment false false (personalRoll x v) = (v.firstDue,v.firstCents) ∧
  installment false true (personalRoll x v) = (v.secondDue,v.secondCents)
theorem roll_of_record (x : RollAndPayments) (v : Result) (o : Bool) (u : Realty.Occupation)
    (t : Realty.FilingTime) (ord : x.plan.relief = .ordinary o u t)
    (ok : CountyCharge.file x = .ok v) : EnteredOnRoll x v o u t := by
  obtain ⟨inRoll,_⟩ := CountyCharge.complete_receipt x v ok
  obtain ⟨bonds,total,b,run,extended⟩ := CountyCharge.allowable _ _ inRoll
  obtain ⟨home,base,assessed,sum⟩ := ordinary_roll _ _ _ _ ord b run
  refine ⟨?_,?_,?_,?_,?_,total,bonds,?_⟩
  · rw [extended];exact home
  · rw [extended];exact base
  · rw [extended];exact assessed
  · rw [extended]
    change b.taxableCents = b.assessedCents-b.exemptCents
    omega
  · unfold basicLevy
    rw [extended]; rfl
  · unfold CountyCharge.file at ok
    rw [inRoll] at ok
    simp only [Bind.bind,Except.bind] at ok
    cases h : Parcel.paidAgainst (CountyCharge.receipts x) v.paid.bill <;> simp [h] at ok
    rw [←Except.ok.inj ok]; exact ⟨rfl,rfl⟩

def MatchedOutlays (x : RollAndPayments) (v : Result) :=
  (∀ r ∈ x.paidToCollector, countPaid (generalTax r) = some (allowedBasic r) ∧
                             countPaid (special r) = some (allowedExtra r)) ∧
  v.paid.propertyEligibleDollars = ((x.paidToCollector.map allowedBasic).sum +
         (x.paidToCollector.map allowedExtra).sum + 50)/100 ∧
  ∃ l, x.owner.localTaxes? = some l ∧
    let y := Parcel.addProperty x.paidToCollector l
    (SALT.split y).federalBeforeCap = (SALT.split l).federalBeforeCap + v.paid.propertyEligibleDollars ∧
    stateColumn y = stateColumn l + v.paid.propertyEligibleDollars ∧
    Personal.calculate {x.owner with localTaxes? := some y} = .ok v.paid.owner ∧
      v.paid.owner.netTax = v.paid.owner.federal.line.netTax + v.paid.owner.california.netTax
theorem unique_payments (x : RollAndPayments) (v : Result) (ok : CountyCharge.file x = .ok v) :
    MatchedOutlays x v := by
  obtain ⟨b,_⟩ := CountyCharge.complete_receipt _ _ ok
  unfold CountyCharge.file at ok
  rw [b] at ok
  simp only [Bind.bind,Except.bind] at ok
  cases p : Parcel.paidAgainst (CountyCharge.receipts x) v.paid.bill <;> simp [p] at ok
  obtain ⟨_,amt,l,ledger,owner⟩ := CountyCharge.entered_and_paid _ _ _ p
  have good : ∀ r ∈ x.paidToCollector, r.paidToCollector.valid := by
    unfold Parcel.paidAgainst CountyCharge.receipts at p
    dsimp only at p
    simp only [ledger] at p
    split at p
    · simp [Bind.bind,Except.bind,throw,throwThe] at p
    · rename_i checks
      have all : x.paidToCollector.all (fun r => r.paidToCollector.valid && r.paidToCollector.stamp ≥ 20250701) := by grind
      intro r a
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ a)).1
  rw [←Except.ok.inj ok]
  refine ⟨fun r a => outlays r (good _ a),?_,l,ledger,?_,?_,owner,income_balance _ _ owner⟩
  · rw [real_line];exact amt
  · have := (Parcel.two_bases x.paidToCollector l).1
    simpa [CountyCharge.showOnRoll,amt,Parcel.paidDollars] using this
  · have := (Parcel.two_bases x.paidToCollector l).2
    simpa [CountyCharge.showOnRoll,stateColumn,amt,Parcel.paidDollars] using this
end TaxLaw.RealLaw
