import TaxLaw.ReplacementRules
namespace TaxLaw.ReplacementLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
def InsuranceClaim (p : Rebuilding.Family) (v : Rebuilding.Filed) :=
 OnPolicy p.damaged v.insurance ∧ CountyRecord p v ∧
 Gives .involuntary (.contents p.damaged) (.contents v.insurance) ∧
 (∀ a,p.residenceInSameCounty=some a → ∃ e,v.replacementPropertyTax=some e ∧
      Gives .parcel (.appraisal a) (.appraisal e.replacement)) ∧
 (∀ o,p.damaged.mainHomeOwner=some o →
   RealLaw.Gives .home (.exclusion (residence p.damaged o)) (.exclusion (claimHome false p.damaged o)) ∧
   RealLaw.Gives .stateHome (.exclusion (residence p.damaged o)) (.exclusion (claimHome true p.damaged o)) ∧
   (claimHome false p.damaged o).excluded=v.insurance.federal.pooled.homeExcluded ∧
   (claimHome true p.damaged o).excluded=v.insurance.california.pooled.homeExcluded)
theorem read_insurance (p : Rebuilding.Family) (v : Rebuilding.Filed) (h:twinHome p=.ok v) :
 InsuranceClaim p v := by
 obtain ⟨u,s⟩:=one_taxable_owner p v h
 refine ⟨u,s,(entered ..).mpr (liftRule _ ((distribution_after_exclusion ..).mpr u)),?_,?_⟩
 · intro a g; obtain ⟨b,j,_,k,_⟩:=s a g
   exact ⟨b,j,(entered ..).mpr (liftRule _ k)⟩
 · intro o j
   obtain ⟨a,c⟩:=right_dwelling false _ _ _ j u
   obtain ⟨b,d⟩:=right_dwelling true _ _ _ j u
   refine ⟨(RealLaw.entered ..).mpr (RealLaw.liftRule _ a),(RealLaw.entered ..).mpr (RealLaw.liftRule _ b),?_,?_⟩
   · rw [u.2.1];exact c
   · rw [u.2.1];exact d
def LandClaim (p : Rebuilding.Land) (v : Rebuilding.LandTax) :=
 SeparateElections p v ∧ Gives .involuntary (.gain (Rebuilding.payment false p)) (.gain v.federalConversion) ∧
   Gives .cashRule (.gain (Rebuilding.payment true p)) (.gain v.californiaConversion)
theorem read_gain (p : Rebuilding.Land) (v : Rebuilding.LandTax) :
 tender p=.ok v ↔ LandClaim p v := by
 rw [converted_company]
 refine ⟨fun k=>?_,And.left⟩
 exact ⟨k,(entered ..).mpr (liftRule _ ((all_gain_years ..).mpr k.2.1)),
    (entered ..).mpr (liftRule _ ((all_gain_years ..).mpr k.2.2.1))⟩
def NetClaim (p : Portfolio) (v : AccountTax) :=
 Balances p v ∧ Gives .denied (.lots p.security) (.lots v.statements)
theorem read_loss (p : Portfolio) (v : AccountTax) :
 sharesOnReturns p=.ok v ↔ NetClaim p v := by
 rw [accounts_separate]
 exact ⟨fun h=>⟨h,(entered ..).mpr (liftRule _ ((no_share_consumed_twice ..).mpr h.2.1))⟩,And.left⟩
def StockClaim (p : CorporateLot) (v : CorporateTax) :=
 TwoReturns p v ∧ Gives .specialAmount (.share (ordinaryFacts p)) (.share v.usStock) ∧
 Gives .acquiredDividend (.share (ordinaryFacts p)) (.share v.caStock) ∧
 Gives .deduction (.dividends (qualifies p)) (.dividends v.usDeduction) ∧
 Gives .distributed (.cashAndGoods (paidCash p)) (.cashAndGoods (received p)) ∧
 (ordinaryFacts p).allowed24402=0
theorem read_receipt (p : CorporateLot) (v : CorporateTax) :
 cashIssuer p=.ok v ↔ StockClaim p v := by
 rw [two_taxable_amounts]
 refine ⟨fun k=>⟨k,?_,?_,?_,?_,rfl⟩,And.left⟩
 · exact (entered ..).mpr (liftRule _ ((basis_or_gain ..).mpr k.2.2.1))
 · exact (entered ..).mpr (liftRule _ ((basis_or_gain ..).mpr k.2.2.2.1))
 · exact (entered ..).mpr (liftRule _ ((domestic_percentage ..).mpr k.2.1))
 · exact (entered ..).mpr (liftRule _ (show breakdown (paidCash p)=some (received p) from rfl))
end TaxLaw.ReplacementLaw
