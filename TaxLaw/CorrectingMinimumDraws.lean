import TaxLaw.AutomaticDrawWaivers
namespace TaxLaw.RetirementLaw
open Lean
open Retirement (Correction)
open California (Date)

/-- Section 4974(c), plus §457(b) through (a). The ruling class
    includes plans previously so determined, even after loss of
    qualification. Each input concerns one plan or permissible group
    under Treas. Reg. §54.4974-1(a)(2)(iv), due in December 2025. -/
inductive AffectedArrangement where
  | exempt401a | annuity403a | deferred403b | account408a
  | annuity408b | formerDetermination | eligible457b | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure DrawFailure where
  plan : AffectedArrangement
  requiredCents : Nat
  actuallyPaidCents : Nat
  reasonableErrorAndStepsEstablished : Bool
  discretionaryShortfallWaivedCents : Nat
  death : DeathWaiver
  remedy : Correction
  verifiedDecember2025AndApplicablePlan : Bool
  deriving Repr, ToJson, FromJson

def missed (p : DrawFailure) := p.requiredCents-p.actuallyPaidCents
def remediesValid (q : DrawFailure) :=
  let c := q.remedy
  q.verifiedDecember2025AndApplicablePlan && q.death.missed2025Cents == missed q &&
    datesForWaiver q.death.facts && q.discretionaryShortfallWaivedCents ≤ missed q &&
    (q.discretionaryShortfallWaivedCents == 0 || q.reasonableErrorAndStepsEstablished) &&
    (!c.reasonableErrorStepsAndFullWaiverGranted || q.reasonableErrorAndStepsEstablished) &&
    (c.amountCorrectedCents == 0 || c.samePlanCorrectedOn.isSome) &&
    [c.deficiencyNotice,c.assessment,c.samePlanCorrectedOn,c.reducedReturnSubmitted].all
       (fun t => t.all (fun d => d.valid && d.year > 2025))

theorem earliest_window_end (w : Correction) :
    (Retirement.closes w).stamp = min 20271231
     (min ((w.assessment.map Date.stamp).getD 20271231) ((w.deficiencyNotice.map Date.stamp).getD 20271231)) := by
  have h : (Date.mk 2027 12 31).stamp = 20271231 := rfl
  cases a:w.assessment <;> cases b:w.deficiencyNotice <;>
    simp [Retirement.closes,a,b,h] <;> grind

structure DrawCharge where
  missedCents : Nat
  waivedCents : Nat
  unwaivedCents : Nat
  endDate : Date
  percent : Nat
  taxDollars : Nat
  deriving Repr, ToJson, DecidableEq

def exciseForRMD (p : DrawFailure) : Option (Option DrawCharge) :=
  if p.plan = .other then some none else
  if !remediesValid p then none else
    let short := missed p
    let waived := if waivedAutomatically p.death || p.remedy.reasonableErrorStepsAndFullWaiverGranted
                    then short else p.discretionaryShortfallWaivedCents
    let rate := if short = waived then 0 else Retirement.rate4974 p.remedy short
    some (some ⟨short,waived,short-waived,Retirement.closes p.remedy,rate,((short-waived)*rate+5000)/10000⟩)

def TimelyAndCovered (c : Correction) (short : Nat) :=
  short ≤ c.amountCorrectedCents ∧
  Retirement.inWindow c c.samePlanCorrectedOn ∧ Retirement.inWindow c c.reducedReturnSubmitted

def Charge4974 (p : DrawFailure) (v : DrawCharge) :=
  v.missedCents + min p.requiredCents p.actuallyPaidCents = p.requiredCents ∧
  ((Exception4974 p.death ∨ p.remedy.reasonableErrorStepsAndFullWaiverGranted) → v.waivedCents=v.missedCents) ∧
  (¬Exception4974 p.death → ¬p.remedy.reasonableErrorStepsAndFullWaiverGranted →
       v.waivedCents=p.discretionaryShortfallWaivedCents) ∧
  v.waivedCents+v.unwaivedCents=v.missedCents ∧ v.endDate=Retirement.closes p.remedy ∧
  (v.unwaivedCents=0 → v.percent=0) ∧
  (0<v.unwaivedCents → TimelyAndCovered p.remedy v.missedCents → v.percent=10) ∧
  (0<v.unwaivedCents → ¬TimelyAndCovered p.remedy v.missedCents → v.percent=25) ∧
  10000*v.taxDollars ≤ v.unwaivedCents*v.percent+5000 ∧
  v.unwaivedCents*v.percent < 10000*v.taxDollars+5000

theorem apply_before_reduction (p : DrawFailure) (v : Option DrawCharge) :
    exciseForRMD p = some v ↔ (p.plan=.other ∧ v=none) ∨
      (p.plan≠.other ∧ remediesValid p ∧ ∃ z, v=some z ∧ Charge4974 p z) := by
  by_cases o:p.plan=.other
  · simp [exciseForRMD,o];grind
  by_cases h:remediesValid p
  · have d : datesForWaiver p.death.facts ∧ p.discretionaryShortfallWaivedCents ≤ missed p := by
      simp [remediesValid] at h; grind
    have w := ((after_death_relief p.death (waivedAutomatically p.death)).mp (by simp [automaticWaiver,d.1])).2
    have ok : Retirement.healed p.remedy (missed p) ↔ TimelyAndCovered p.remedy (missed p) := by
      simp [Retirement.healed,TimelyAndCovered,and_assoc]
    simp only [exciseForRMD,o,h,Bool.not_true,↓reduceIte] 
    cases v with
    | none => simp
    | some v =>
      let amount := missed p
      let waived := if waivedAutomatically p.death || p.remedy.reasonableErrorStepsAndFullWaiverGranted
                      then amount else p.discretionaryShortfallWaivedCents
      let rate := if amount=waived then 0 else Retirement.rate4974 p.remedy amount
      have due : amount + min p.requiredCents p.actuallyPaidCents = p.requiredCents := by
        simp only [amount,missed];omega
      have share : waived ≤ amount ∧
        ((Exception4974 p.death ∨ p.remedy.reasonableErrorStepsAndFullWaiverGranted) → waived=amount) ∧
        (¬Exception4974 p.death → ¬p.remedy.reasonableErrorStepsAndFullWaiverGranted →
          waived=p.discretionaryShortfallWaivedCents) := by
        simp [waived,←w,amount];grind
      have range : (amount=waived → rate=0) ∧
        (waived < amount → TimelyAndCovered p.remedy amount → rate=10) ∧
        (waived < amount → ¬TimelyAndCovered p.remedy amount → rate=25) := by
        simp [rate,Retirement.rate4974,amount,ok];grind
      let actual : DrawCharge := ⟨amount,waived,amount-waived,Retirement.closes p.remedy,
                                  rate,((amount-waived)*rate+5000)/10000⟩
      have reported : Charge4974 p actual := by
        simp only [Charge4974,actual]
        refine ⟨due,share.2.1,share.2.2,by omega,True.intro,?_,?_,?_,by omega,by omega⟩ <;> grind
      have unique (q : DrawCharge) (charged : Charge4974 p q) : actual = q := by
        have m : q.missedCents = amount := by have := charged.1; omega
        have b : q.waivedCents = waived := by
          have := charged.2.1; have := charged.2.2.1; grind
        cases q
        simp only [Charge4974] at charged
        dsimp at m b
        simp only [actual,DrawCharge.mk.injEq]
        grind
      change some (some actual) = some (some v) ↔ _
      simp [o]
      exact ⟨fun e => e ▸ reported,unique v⟩
  · simp [exciseForRMD,o,h]

def noticeInJuly (late : Bool) : Retirement.Correction :=
  {(Retirement.fixIRA late).correction with
    deficiencyNotice := some ⟨2026,7,8⟩
    reducedReturnSubmitted := some ⟨2026,7,if late then 9 else 8⟩}

def reducedRMD (late : Bool) : DrawFailure :=
  ⟨.account408a,1000000,700000,true,100000,⟨300000,.ordinary,false⟩,noticeInJuly late,true⟩
end TaxLaw.RetirementLaw
