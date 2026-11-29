import TaxLaw.PreviousTradingYears
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (PublicInterest Predecessor QualificationYear Classification)
def statusFor (p : PublicInterest) : Option Classification :=
 if Conform.testedPTP p then some (Conform.ptp p) else none
def TaxedAs (p : PublicInterest) (v : Classification) :=
   p.classificationsAndHistoryEstablished ∧ meaningful p.current ∧
   (v.publicPartnership=true ↔ p.establishedMarket ∨ p.readilyTradableOrSubstantialEquivalent) ∧
   (v.incomeRoute=true ↔ (¬p.ricIfDomestic ∨ p.specialCommodityException) ∧
      p.satisfiesHistorySinceFirstPublic1988Forward ∧ Satisfied p.current) ∧
   (v.binding1987=true ↔ v.publicPartnership ∧ Conform.grandfather p.history) ∧
   (v.company=true ↔ v.publicPartnership ∧ ¬v.binding1987 ∧ ¬v.incomeRoute) ∧
   (v.assetsForStockThenLiquidation=true ↔ v.company ∧ p.firstYearUnderCorporateRule) ∧
   v.partnershipTaxUS=(if v.binding1987 then (p.activeBusinessGrossIncludingLowerTiers*35+500)/1000 else 0) ∧
   v.partnershipTaxCA=(if v.binding1987 then (p.caReportableActiveGrossIncludingLowerTiers+50)/100 else 0)
theorem one_treatment (p : PublicInterest) (v : Classification) (w : Classification)
   (hv : TaxedAs p v) (hw : TaxedAs p w) : v=w := by
   unfold TaxedAs at hv hw
   obtain ⟨_,_,xp,xi,xb,xc,xa,xf,xs⟩:=hv
   obtain ⟨_,_,yp,yi,yb,yc,ya,yf,ys⟩:=hw
   have pub := Bool.eq_iff_iff.mpr (xp.trans yp.symm)
   have pas := Bool.eq_iff_iff.mpr (xi.trans yi.symm)
   rw [pub] at xb
   have old := Bool.eq_iff_iff.mpr (xb.trans yb.symm)
   rw [pub,pas,old] at xc
   have co := Bool.eq_iff_iff.mpr (xc.trans yc.symm)
   rw [co] at xa
   have liq := Bool.eq_iff_iff.mpr (xa.trans ya.symm)
   rw [old] at xf xs
   cases v; cases w;grind
theorem no_double_treatment (p : PublicInterest) (v : Classification) :
    statusFor p=some v ↔ TaxedAs p v := by
  have ok : Conform.testedPTP p=true ↔ p.classificationsAndHistoryEstablished ∧ meaningful p.current := by
    simp [Conform.testedPTP,meaningful,and_assoc]
  have effects : Conform.testedPTP p → TaxedAs p (Conform.ptp p) := by
    intro h
    obtain ⟨a,b⟩:=ok.mp h
    simp [TaxedAs,Conform.ptp,Conform.ptpCompany,Conform.traded,Conform.elected87,
          Conform.passiveGross,←ninety_or_cured,a,b,Nat.mul_comm,and_assoc]
    grind
  constructor
  · intro h
    unfold statusFor at h;split at h
    next a => cases h;exact effects a
    next => contradiction
  · intro hv
    have h:=ok.mpr ⟨hv.1,hv.2.1⟩
    have k:=one_treatment p (Conform.ptp p) v (effects h) hv
    simp [statusFor,h,k]
end TaxLaw.ConstructionLaw
