import TaxLaw.RateAuthority
namespace TaxLaw.PersonalLaw
open Lean
open TaxCode.Individual Taxable
open TaxCode.Forms.ScheduleD

def steps (s : C.Sched) (x : Int) :=
   10*max 0 x + 2*max 0 (x-s.e1) + 10*max 0 (x-s.e2) + 2*max 0 (x-s.e3) +
    8*max 0 (x-s.e4) + 3*max 0 (x-s.e5) + 2*max 0 (x-s.e6)

-- Summing the marginal rate increases independently yields the
-- same cents as looking up the bracket and its printed base.
theorem schedule_layers (f : Filing) (ti : Int) :
    C.scheduleCents f ti = steps (C.sched f) ti := by
  have good := C.sched_ok f
  simp only [C.Sched.Ok] at good
  simp only [C.scheduleCents,C.Sched.cents,steps]
  grind

theorem fiduciary_layers (x : Nat) :
    estateCents x =
      (if x ≤ 3150 then 10*x
       else if x ≤ 11450 then 31500 + 24*(x-3150)
       else if x ≤ 15650 then 230700 + 35*(x-11450)
       else 377700 + 37*(x-15650)) := by
  unfold estateCents; grind

-- §1(h) with §1(j)(5). The graduated-cent amount (before the
-- tax table) and the actual Form 1040 amount are separate.
theorem tax_ceiling (f : Filing) (g : Gains) :
    let s := columns f g
    let ordinary := steps (C.sched f) g.taxable
    let ceiling := steps (C.sched f) (amtA s)+15*amtC s+20*amtD s+25*amtE s+28*amtF s
    Rules.Clauses (ncg s > 0) (ordinary < ceiling)
      ordinary ceiling ordinary (rateReadings f g).1 ∧
    (rateReadings f g).2.1 ≤ C.line16Tax f g.taxable := by
  refine ⟨?_, Capital.rate_ceiling _⟩
  simp only [rateReadings,statuteTax,capSum,schedule_layers,Rules.Clauses]
  have form : (columns f g).filing = f := rfl
  have income : (columns f g).ti = (g.taxable:Int) := rfl
  rw [form,income]
  grind

theorem adjusted (f : Filing) (g : Gains) :
    let net := g.netCapitalWithoutDividends - g.electedGainAsInvestmentIncome
    ncg (columns f g) = (net:Int)+g.qd ∧
    ancg (columns f g) = ((net-g.unrecaptured1250-g.rate28:Nat):Int)+g.qd := by
  simp only [columns,ncg,ancg,true_and]; omega

theorem loss_classes (x : ClassAmounts)
    (consistent : x.from1231IncludedInPrevious ≤ x.depreciation1250As100PctNotAlreadyOrdinary) :
    let r28 := x.directAndAttributedCollectiblesGains +
      (x.exclusion1202WithoutPercentLimit - x.actualExclusion1202)
    let losses := x.collectiblesLoss+x.netShortTermLoss+x.longTermCarryIn1212b1B
    let limited := x.depreciation1250As100PctNotAlreadyOrdinary - x.from1231IncludedInPrevious +
      min x.from1231IncludedInPrevious x.net1231Gain
    classes x = (r28-losses, limited-(losses-r28)) := by
  simp only [classes,Prod.mk.injEq,true_and]; omega

theorem issuer_exclusions (co : Issuer) :
    eligibleCompany co = true ↔ co.exempt501or521ThisOrPreviousYear = false ∧
    (co.domesticOrTreated7874b ∨ ((co.usPossessionOrEligibleSatisfactoryTreatyWithInformationExchange ∨
     co.readilyTradableOnUSMarket) ∧ co.pficThisOrPreviousYear = false ∧ co.surrogateAfterStatutoryDate = false)) := by
  simp [eligibleCompany,and_assoc]

theorem dividend_status (p : Dividend) :
    Rules.Clauses
      (eligibleCompany p.company ∧ p.relatedPaymentObligationOr591or404k = false ∧
       counted p.holding > if p.holding.preferredPeriodDays.any (· > 366) then 90 else 60)
      (p.eligibleAfter854and857 < p.amount ∨ p.takenAsInvestmentIncome > 0)
      0 p.amount (min p.amount p.eligibleAfter854and857 - p.takenAsInvestmentIncome)
      (preferential p) := by
  simp only [preferential,qualifies,Rules.Clauses,radius]
  grind

theorem long_term_character (loss dividends : Nat) :
    let long := longLoss loss dividends
    long ≤ dividends ∧ long ≤ loss ∧ loss - long = loss - dividends ∧
      tax2025 (.extraordinary loss dividends) = .value long := by
  simp only [tax2025,longLoss,and_true]; omega
end TaxLaw.PersonalLaw
