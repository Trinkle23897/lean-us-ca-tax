import TaxLaw.OperatingShares
namespace TaxLaw.CarryLaw
open Lean
open Loss Periods
/-- Single established domestic C corporation, entire income sourced
    here, no capital/NOL ownership limitations left, credits, taxes
    on AFSI, or different AMT basis. A common 2024 net capital loss
    and 2025 net capital gain. Independently verified 2023 NOLs. -/
structure CorporationBooks where
 beforeBoth : Int
 capital2024 : Nat
 gain2025 : Nat
 earlierUSCapacity : Window Receives
 federalNOL2023 : Nat
 stateNOL2023 : Nat
 allYearsAndOrdinaryCCorporationLimitsChecked : Bool
 currentStateLiabilityDeductible : Bool
 deriving ToJson,FromJson,Repr
def returnLedger (x : CorporationBooks) : CompanyHistory.Ledger :=
 ⟨x.capital2024,[],x.gain2025,0,0⟩
def capitalPart (ca : Bool) (x : CorporationBooks) :=
 CompanyHistory.useCapital ca x.earlierUSCapacity (returnLedger x)
def carriedCapital (x : CorporationBooks) : CompanyLoss :=
 ⟨.ordinary,⟨-(x.capital2024:Int),0⟩,0,[],x.earlierUSCapacity,[⟨x.gain2025,none⟩]⟩
def paidCompany (x : CorporationBooks) : CompanyYear :=
 let us:=if x.federalNOL2023=0 then [] else [Corp.Loss.mk 2023 x.federalNOL2023]
 let ca:=if x.stateNOL2023=0 then [] else [priorLot 2023 x.stateNOL2023]
 let m:={Cases.company with operatingProfit:=x.beforeBoth,
                             federalAdjustment:=(capitalPart false x).included,
                             stateAdjustmentBeforeSourcing:=(capitalPart true x).included,
                             us:={Cases.regularUS with losses:=us}}
 ⟨m,ca,ca,true⟩
def statePause (x : CorporationBooks) : PauseYear :=
 let net:=x.beforeBoth+(capitalPart true x).included
 ⟨2025,2023,⟨0,0,0,0,net,[net]⟩,min x.stateNOL2023 net.toNat,false,false,false,none⟩
def corporateBasis (x : CorporationBooks) (c : CompanyResult) : Bases :=
 let v:=x.beforeBoth+(capitalPart false x).included-c.corporation.california.tax
 ⟨2025,.usual,v,0,v,0,x.federalNOL2023,true⟩
structure BothLosses where
 federalCapital : CompanyHistory.CapitalUse
 stateCapital : CompanyHistory.CapitalUse
 amountAndYearsPaused : Nat × Nat
 tax : CompanyResult
 deriving Repr,ToJson
def supportedCompany (x : CorporationBooks) :=
 x.allYearsAndOrdinaryCCorporationLimitsChecked && x.currentStateLiabilityDeductible &&
  0<x.capital2024 && x.beforeBoth≥0 && x.beforeBoth+x.gain2025<10000000
def firmReconciles (x : CorporationBooks) (t : CompanyResult) :=
 let b:=corporateBasis x t
 let q:=statePause x
 t.corporation.federal.beforeLoss==b.taxableBefore172And199AAnd250 &&
 (deduct b).any (fun m=>m.claim==t.federal.canDeduct) &&
 t.corporation.caBeforeLoss==q.incomes.incomeSubjectToCompanyTax &&
 t.california.canDeduct+(stay .recent true q).1==q.availableWithoutSuspension &&
 t.corporation.netTax==t.corporation.federal.netTax+t.corporation.california.tax
def firmUsingBoth (x : CorporationBooks) : Except String BothLosses :=
 if !supportedCompany x then .error "Confirm earlier limits, full CA source, ordinary corporation and deduction for this year's state liability."
 else (corporation (paidCompany x)).bind fun t=>
   if firmReconciles x t then
     .ok ⟨capitalPart false x,capitalPart true x,stay .recent true (statePause x),t⟩
   else .error "Check the corporate NOL or state apportionment."
def CompanyPosting (x : CorporationBooks) (r : BothLosses) :=
 supportedCompany x ∧ corporation (paidCompany x)=.ok r.tax ∧ firmReconciles x r.tax ∧
 r.federalCapital=capitalPart false x ∧ r.stateCapital=capitalPart true x ∧
 r.amountAndYearsPaused=stay .recent true (statePause x)
theorem each_vintage (ca : Bool) (x : CorporationBooks) (ok : 0<x.capital2024) :
 company ca (carriedCapital x)=.carryYears (capitalPart ca x).loss2024 [(capitalPart ca x).year2025] := by
 have b:ownLoss (carriedCapital x)=x.capital2024:=by simp [ownLoss,carriedCapital]
 unfold company standardCompany
 rw [b,ite_eq_right (by omega)]
 simp [carriedCapital,capitalPart,returnLedger,CompanyHistory.useCapital,forward,ricCapacity]
theorem operating_after_capital (x : CorporationBooks) (r : BothLosses) :
 firmUsingBoth x=.ok r ↔ CompanyPosting x r := by
 constructor
 · intro h;unfold firmUsingBoth at h
   by_cases ok:supportedCompany x=true <;>simp [ok] at h
   cases t:corporation (paidCompany x) <;>simp only [t,Except.bind] at h <;>try contradiction
   split at h <;>try contradiction
   cases Except.ok.inj h
   exact ⟨ok,t,by assumption,rfl,rfl,rfl⟩
 · rintro ⟨a,b,c,d,e,f⟩; simp [firmUsingBoth,a,b,c,Except.bind,←d,←e,←f]
theorem threshold_after_shares (x : CorporationBooks) (r : BothLosses) (ok : CompanyPosting x r) :
 let v:=x.beforeBoth+r.stateCapital.included
 let w:=min x.stateNOL2023 v.toNat
 (v<1000000 → r.amountAndYearsPaused=(0,0) ∧ r.tax.california.canDeduct=w) ∧
 (v≥1000000 → r.tax.california.canDeduct=0 ∧ (w>0 → r.amountAndYearsPaused=(w,3))) ∧
 r.tax.corporation.federal.beforeLoss+r.tax.corporation.california.tax=x.beforeBoth+r.federalCapital.included:=by
 obtain ⟨_,_,a,b,c,d⟩:=ok
 simp only [firmReconciles,Bool.and_eq_true,beq_iff_eq] at a
 have e:=(no_denial_no_extension .recent true (statePause x) r.amountAndYearsPaused).mp
            (congrArg some d.symm)
 rw [←d] at a
 simp only [statePause,corporateBasis,←b,←c] at a
 simp [Meets,meansTest,statePause,extra,←c] at e
 grind
def boundaryFirm (gain : Nat) : CorporationBooks :=
 ⟨979999,90000,gain,(CompanyHistory.lossExample 50000).federalCapacities2021to2023,300000,300000,true,true⟩
end TaxLaw.CarryLaw
