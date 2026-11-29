import TaxLaw.AnLLCUnderBothActs
namespace TaxLaw.MembersLaw
open Lean
open PteLedger
def AuthorizedCredits (p : Person) (award : Nat) (r : SeparateReturn) :=
  (∃ w, w.lots=allCredits p award ∧ w.ownerYear=2025 ∧
     Gives .oldCredit (.carry w) (.carry r.filed.account)) ∧
  (∀ o, p.taxedTwice=some o → ∃ c, r.sharedCredits=some c ∧
    BalancedCredits p.resident (scheduleInput o r.filed) c ∧
    Gives (if p.resident then .livesHere else .livesAway) (.schedule (scheduleInput o r.filed)) (.schedule c) ∧
    Gives .paidByEntity (.spent o.tax) (.spent (Reciprocal.paid o.tax)) ∧
    c.otherStateUsed = r.filed.income.california.creditsUsed.otherState ∧
    c.pteUsed = r.filed.income.california.creditsUsed.pte)

theorem carry_return (p : Person) (award : Nat) (f : Personal.Output) (j : Joint)
    (h : personal verifiedClaims (allCredits p award) f = .ok j) :
    ∃ w, w.lots=allCredits p award ∧ w.ownerYear=2025 ∧ accountUnder false w=some j.account := by
  let w := Window.mk verifiedClaims 2025 (roomOn540 f).toNat (allCredits p award)
  have old : governs false w := by simp [governs,w,allCredits]
  refine ⟨w,rfl,rfl,?_⟩
  simp only [accountUnder,old,↓reduceIte,when_ok]
  unfold personal at h;split at h
  · cases h
  cases k : forward w <;> simp only [←show w = Window.mk _ _ _ _ from rfl,k,Bind.bind,Except.bind] at h
  · cases h
  cases h;rfl

theorem each_allowed (x : TwoMembers) (b : EntityBook) (p : Person) (n : Nat) (v : SeparateReturn)
    (h : FiledPerson x b p n v) : AuthorizedCredits p n v := by
  obtain ⟨f,_,ok⟩ := h.2.2.2
  obtain ⟨w,l,y,k⟩ := carry_return _ _ _ _ ok
  refine ⟨⟨w,l,y,?_⟩,?_⟩
  · rw [entered];simp only [findRule,ByText.fromRule];exact liftRule Reply.carry k
  · intro o t
    obtain ⟨c,e,q,g,r⟩ := claim_in_order _ _ _ _ _ h _ t
    have u := (both_limits ..).mp q
    have pay : ownerPaid o.tax = some (Reciprocal.paid o.tax) := by
      have a : Reciprocal.reasonable o.tax := (Bool.and_eq_true_iff.mp u.1).2
      simp [ownerPaid,a]
    refine ⟨c,e,u,?_,?_,g,r⟩
    · rw [entered];cases k : p.resident <;>
        simp only [k,Bool.false_eq_true,↓reduceIte,findRule,ByText.fromRule] at q ⊢ <;>
        exact liftRule Reply.schedule q
    · rw [entered];exact liftRule Reply.spent pay

def AllThree (x : TwoMembers) (r : FamilyOfReturns) :=
  Independent x r ∧ ChargedHere x r.company ∧
    AuthorizedCredits x.first r.company.firstCredit r.first ∧
    AuthorizedCredits x.second r.company.secondCredit r.second

theorem bothFilers (x : TwoMembers) (v : FamilyOfReturns) (h : together x=.ok v) : AllThree x v := by
  have u := actual_three x v h
  exact ⟨u,ordinary_under_both _ _ u.1.1,each_allowed _ _ _ _ _ u.1.2.1,each_allowed _ _ _ _ _ u.1.2.2.1⟩
def costOfEither (spring : Bool) :=
  (together (twoParties spring false)).toOption.map (fun v =>
    (v.company.election.result.additionalTax, v.company.deductibleStateTaxesEach,
     v.first.filed.income.netTax, v.second.filed.income.netTax, v.twoIndividualsAndLLCIncludingFee))
set_option maxRecDepth 128000 in
set_option maxHeartbeats 12000000 in
theorem when_cash_changes :
    costOfEither false=some (18600,9700,41391,37859,99550) ∧
    costOfEither true=some (18600,1400,43463,40513,104276) :=
  by constructor <;> decide +kernel
end TaxLaw.MembersLaw
