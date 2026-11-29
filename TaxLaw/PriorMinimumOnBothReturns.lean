import TaxLaw.ExpressExclusionsUnderMinimum
namespace TaxLaw.MinimumLaw
open Lean
def SaleReadings (s : SaleFacts) (v : ISO.Disposed) :=
  Recognized s v ∧
  Gives .incentive (.sale s) (.sale v) ∧ Gives .employee (.sale s) (.sale v) ∧
  Gives .taxAdjust (.sale s) (.sale v) ∧ Gives .deferredPart (.sale s) (.sale v) ∧
  Gives .before56 (.sale s) (.sale v) ∧ Gives .beforeOptions (.sale s) (.sale v)

theorem sale_in_each_version (s : SaleFacts) (v : ISO.Disposed) :
    listSale s = some v ↔ SaleReadings s v := by
  constructor
  · intro h
    have r := liftRule .sale h
    exact ⟨(wage_basis_and_gain ..).mp h, (entered ..).mpr r, (entered ..).mpr r,
            (entered ..).mpr r, (entered ..).mpr r, (entered ..).mpr r, (entered ..).mpr r⟩
  · exact fun h => (wage_basis_and_gain ..).mpr h.1

def DispositionsInOrder (x : List SaleFacts) (s : List ISO.Disposed) :=
  x.length = s.length ∧
  ∀ (i : Nat) f v, x[i]? = some f → s[i]? = some v → SaleReadings f v

theorem sale_for_each_entry (x : List SaleFacts) (s : List ISO.Disposed)
    (h : x.map listSale = s.map some) : DispositionsInOrder x s := by
  constructor
  · simpa only [List.length_map] using congrArg List.length h
  intro i f v facts result
  apply (sale_in_each_version ..).mp
  have k := congrArg (fun a => a[i]?) h
  simpa [List.getElem?_map,facts,result] using k

def PriorCreditReadings (p : OptionYears) (v : Personal.Output) (h : History.Closing) :=
  Gives .before56 (.priorYear p.year1) (.priorYear (opened false p.year1)) ∧
  Gives .creditPerson (.priorYear p.year1) (.priorYear (opened true p.year1)) ∧
  Gives .credit53 (.carry (incomeOnExercise p v false)) (.carry h.federalMTC) ∧
  Gives .creditPerson (.carry (incomeOnExercise p v true)) (.carry h.californiaMTC) ∧
  (h.federalMTC.allowed : Int) = v.federal.line.nonrefundableCredits ∧
  (h.californiaMTC.allowed : Int) = v.california.creditsUsed.aboveTMT

theorem separate_balances (p : OptionYears) (v : Personal.Output) (h : History.Closing)
    (ok : returnFits p) (matchUp : reconcile p v h) : PriorCreditReadings p v h := by
  have old (ca : Bool) : exerciseCredit ca p.year1 = some (opened ca p.year1) := by
    have supports : supporting p.year1 := (Bool.and_eq_true_iff.mp ok).1
    simp [exerciseCredit,supports]
  simp only [reconcile,Bool.and_eq_true,beq_iff_eq,and_assoc] at matchUp
  obtain ⟨_,_,_,us,ca,paid,credited⟩ := matchUp
  exact ⟨(entered ..).mpr (liftRule _ (old false)), (entered ..).mpr (liftRule _ (old true)),
         (entered ..).mpr (liftRule _ us), (entered ..).mpr (liftRule _ ca), paid.symm, credited.symm⟩

def TaxedInOrder (p : OptionYears) (v : Personal.Output) :=
  let sales := v.events.option.sales
  AnnualBooks p v ∧ DispositionsInOrder (entries p) sales ∧
  Gives .incentive (.tranche p.year1.shares) (.tranche (p.year1.shares.firstExercisableShares,0)) ∧
  Gives .computed55 (.charge (personalAssessment p v)) (.charge (personalAmounts v)) ∧
  Gives .noCapitalCeiling (.resident (residentSale p v)) (.resident v.california.source.tmt) ∧
  StockExclusionLaw.Gives .additional (.net (sold8960 p sales)) (.net ((capital false sales).toNat, v.federal.line.niit)) ∧
  v.netTax = v.federal.line.netTax + v.california.netTax ∧
  ∃ h, v.transition? = some h ∧ PriorCreditReadings p v h

theorem exercised_then_taxed (p : OptionYears) (v : Personal.Output) :
    fromShares p = .ok v ↔ TaxedInOrder p v := by
  rw [two_books_with_carry]
  constructor
  · intro ledgers
    have net : v.netTax = v.federal.line.netTax + v.california.netTax := by
      obtain ⟨k,_,rfl⟩ := Personal.selected_return _ _ ledgers.2.1
      exact Personal.net_balance _ _
    obtain ⟨h,carry,used,both⟩ := ledgers.2.2
    simp only [inBothBooks,Bool.and_eq_true,beq_iff_eq,and_assoc] at both
    obtain ⟨grant,items,_,_,_,_,_,_,_,_,invest,_,us,ca⟩ := both
    exact ⟨ledgers,sale_for_each_entry _ _ items,(entered ..).mpr (liftRule .tranche grant),
            (entered ..).mpr (liftRule .charge us), (entered ..).mpr (liftRule .resident (congrArg some ca)),
            (StockExclusionLaw.entered ..).mpr (StockExclusionLaw.liftRule .net (congrArg some invest)),
            net,h,carry,separate_balances _ _ _ ledgers.1 used⟩
  · exact fun h => h.1

theorem distinct_date_for_option_income :
    Gives .deferredPart (.when (planAt 2024)) (.when (.cutOff ⟨2015,1,1⟩)) ∧
    Gives .deferredPart (.when (planAt 2025)) (.when (.cutOff ⟨2025,1,1⟩)) ∧
    Gives .asOfAMT (.select ⟨.otherPartVI,false,some false⟩) (.select .asOf20150101) :=
  ⟨(entered ..).mpr rfl,(entered ..).mpr rfl,(entered ..).mpr rfl⟩
end TaxLaw.MinimumLaw
