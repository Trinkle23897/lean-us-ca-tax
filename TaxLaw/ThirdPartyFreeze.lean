import TaxLaw.ExciseActions
namespace TaxLaw.ExciseSecurity
open SourceReading Procedure Merchants Lean
def openClock (delinquency notice abstractLimit : Nat) (q : CollectionDates) (d : Date) :=
 withinMonths q.defaultOrDebtWasDueOn delinquency d ||
 (notice > 0 && q.lastRecordedOrFiledLien.any (fun s => withinMonths s notice d)) ||
 (abstractLimit > 0 && q.mostRecentAbstract.any (fun s => withinMonths s abstractLimit d))
def holdNotice (limit last judgment : Nat) (x : Restraint) :=
 x.delinquentOrUnpaidDetermination && !x.tooLateForStateHolder &&
 openClock limit last judgment x.clock x.personalOrFirstClassToHolderOn
def holdNow (elapsed : Nat) (consent : Bool) := elapsed < 60 && !consent
def restricted (multiplier : Nat) (valid bank proper : Bool) (due available : Nat) :=
 if !valid then 0 else if !bank then available
 else if proper then min available (multiplier*due) else 0
def damage (locked transferred unpaid : Nat) (soleCause : Bool) :=
 if soleCause then min locked (min transferred unpaid) else 0
def restraint (multiplier : Nat) (noticed : Bool) (x : Restraint) :=
 let amt := restricted multiplier (noticed && holdNow x.daysSinceReceipt x.consented)
   x.bankOrSavings x.specifiesAllAmountsToBranchOrOfficeHolding x.dueAllCents x.affectedAtReceiptCents
 (amt,damage amt (x.wrongReleaseCausingLossSolely.getD 0) x.dueAllCents x.wrongReleaseCausingLossSolely.isSome)
theorem freeze_ends (m : Nat) (served : Bool) (x : Restraint) (stale : x.daysSinceReceipt ≥ 60) :
 (restraint m served x).1 = 0 := by
 simp [restraint,restricted,holdNow,Nat.not_lt_of_ge stale]
theorem liability_bounded (locked released debt : Nat) (cause : Bool) :
 damage locked released debt cause ≤ debt ∧ damage locked released debt cause ≤ locked ∧
 damage locked released debt cause ≤ released := by unfold damage; split <;> omega
theorem no_consent_issue (m : Nat) (s : Bool) (x : Restraint) (h : x.consented) :
 (restraint m s x).1 = 0 := by simp [restraint,holdNow,restricted,h]
structure BankDeposit where
 dulyServedAndBranchConfirmed : Bool
 debt : Nat
 atReceipt : Nat
 days : Nat
 consent : Bool
 deriving Repr,ToJson,FromJson
structure BankLimits where
 tobacco : Nat
 tankFee : Nat
 deriving Repr,DecidableEq,ToJson
def freezeCompare (a : BankDeposit) : BankLimits :=
 let amount := fun m => restricted m (holdNow a.days a.consent) true a.dulyServedAndBranchConfirmed a.debt a.atReceipt
 ⟨amount 2,amount 1⟩
theorem tank_le_tobacco (a : BankDeposit) :
 (freezeCompare a).tankFee ≤ (freezeCompare a).tobacco := by
 unfold freezeCompare restricted; dsimp; split <;> grind
def bankCase (days : Nat) : BankDeposit := ⟨true,100000,180000,days,false⟩
def serveFreeze_30311 : Article "CA:30311" :=
  ⟨onFacts (holdNotice 36 120 0)⟩
def serveFreeze_32381 : Article "CA:32381" :=
  ⟨onFacts (holdNotice 36 120 120)⟩
def serveFreeze_40151 : Article "CA:40151" :=
  ⟨onFacts (holdNotice 60 0 0)⟩
def serveFreeze_41120 : Article "CA:41120" :=
  ⟨serveFreeze_40151.rule⟩
def serveFreeze_43441 : Article "CA:43441" :=
  ⟨serveFreeze_32381.rule⟩
def serveFreeze_45601 : Article "CA:45601" :=
  ⟨onFacts (holdNotice 36 36 0)⟩
def serveFreeze_46402 : Article "CA:46402" :=
  ⟨serveFreeze_45601.rule⟩
def serveFreeze_50132 : Article "CA:50132" :=
  ⟨serveFreeze_45601.rule⟩
def serveFreeze_55201 : Article "CA:55201" :=
  ⟨serveFreeze_30311.rule⟩
def serveFreeze_60402 : Article "CA:60402" :=
  ⟨serveFreeze_30311.rule⟩
def serveFreeze_7851 : Article "CA:7851" :=
  ⟨onFacts (holdNotice 120 120 0)⟩
def serveFreeze_8952 : Article "CA:8952" :=
  ⟨serveFreeze_30311.rule⟩
def combinedHold_11451 : Article "CA:11451" :=
  ⟨onFacts (fun q : Restraint => let served := holdNotice 48 120 120 q; (served, restraint 2 served q))⟩
def combinedHold_38502 : Article "CA:38502" :=
  ⟨onFacts (fun q : Restraint => let served := holdNotice 36 120 120 q; (served, restraint 2 served q))⟩
def untilConsent_30312 : Article "CA:30312" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (days,consent) := q
    holdNow days consent)⟩
def untilConsent_45602 : Article "CA:45602" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_55202 : Article "CA:55202" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_60403 : Article "CA:60403" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_7852 : Article "CA:7852" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_8953 : Article "CA:8953" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_32382 : Article "CA:32382" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_40152 : Article "CA:40152" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_41121 : Article "CA:41121" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_43442 : Article "CA:43442" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_46403 : Article "CA:46403" :=
  ⟨untilConsent_30312.rule⟩
def untilConsent_50133 : Article "CA:50133" :=
  ⟨untilConsent_30312.rule⟩
def bank_30313 : Article "CA:30313" :=
  ⟨onFacts (fun q : Bool × Restraint =>
    let (noticed,q) := q
    (noticed, (restraint 2 noticed q).1))⟩
def bank_32383 : Article "CA:32383" :=
  ⟨bank_30313.rule⟩
def bank_40153 : Article "CA:40153" :=
  ⟨bank_30313.rule⟩
def bank_41122 : Article "CA:41122" :=
  ⟨bank_30313.rule⟩
def bank_60404 : Article "CA:60404" :=
  ⟨bank_30313.rule⟩
def bank_7853 : Article "CA:7853" :=
  ⟨bank_30313.rule⟩
def bank_8954 : Article "CA:8954" :=
  ⟨bank_30313.rule⟩
def bank_43443 : Article "CA:43443" :=
  ⟨onFacts (fun q : Bool × Restraint =>
    let (noticed,q) := q
    (noticed, (restraint 1 noticed q).1))⟩
def bank_45603 : Article "CA:45603" :=
  ⟨bank_43443.rule⟩
def bank_46404 : Article "CA:46404" :=
  ⟨bank_43443.rule⟩
def bank_55203 : Article "CA:55203" :=
  ⟨bank_43443.rule⟩
def bank_50134 : Article "CA:50134" :=
  ⟨bank_43443.rule⟩
def wrongful_30314 : Article "CA:30314" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool =>
    let (frozenValue,released,debt,soleCause) := q
    damage frozenValue released debt soleCause)⟩
def wrongful_32384 : Article "CA:32384" :=
  ⟨wrongful_30314.rule⟩
def wrongful_40154 : Article "CA:40154" :=
  ⟨wrongful_30314.rule⟩
def wrongful_41123 : Article "CA:41123" :=
  ⟨wrongful_30314.rule⟩
def wrongful_43444 : Article "CA:43444" :=
  ⟨wrongful_30314.rule⟩
def wrongful_50135 : Article "CA:50135" :=
  ⟨wrongful_30314.rule⟩
def wrongful_60405 : Article "CA:60405" :=
  ⟨wrongful_30314.rule⟩
def wrongful_7854 : Article "CA:7854" :=
  ⟨wrongful_30314.rule⟩
def wrongful_8955 : Article "CA:8955" :=
  ⟨wrongful_30314.rule⟩
def withholding_11453 : Article "CA:11453" :=
  ⟨Merchants.employer.rule⟩
def withholding_30316 : Article "CA:30316" :=
  ⟨withholding_11453.rule⟩
def withholding_32387_5 : Article "CA:32387.5" :=
  ⟨withholding_11453.rule⟩
def withholding_38503_5 : Article "CA:38503.5" :=
  ⟨withholding_11453.rule⟩
def withholding_40156 : Article "CA:40156" :=
  ⟨withholding_11453.rule⟩
def withholding_41123_6 : Article "CA:41123.6" :=
  ⟨withholding_11453.rule⟩
def withholding_43444_3 : Article "CA:43444.3" :=
  ⟨withholding_11453.rule⟩
def withholding_45605_5 : Article "CA:45605.5" :=
  ⟨withholding_11453.rule⟩
def withholding_46407 : Article "CA:46407" :=
  ⟨withholding_11453.rule⟩
def withholding_50136_5 : Article "CA:50136.5" :=
  ⟨withholding_11453.rule⟩
def withholding_55205_5 : Article "CA:55205.5" :=
  ⟨withholding_11453.rule⟩
def withholding_60408 : Article "CA:60408" :=
  ⟨withholding_11453.rule⟩
def withholding_8958 : Article "CA:8958" :=
  ⟨withholding_11453.rule⟩
end TaxLaw.ExciseSecurity
