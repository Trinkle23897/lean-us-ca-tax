import TaxLaw.PartnershipAsCorporation
namespace TaxLaw.ConstructionLaw
open Lean
open Conform (PublicInterest)
/-- Each line is the established annual gross amount attributable to
    active conduct. Indirect interests are flattened to distributive
    shares, using §§25101 and 25110 separately for state purposes. -/
abbrev ActivePair := Nat × Nat
def activeAcross (x : ActivePair × List ActivePair) : ActivePair :=
 ((x.1.1+(x.2.map Prod.fst).sum),(x.1.2+(x.2.map Prod.snd).sum))
theorem shares_at_all_levels (x : ActivePair × List ActivePair) (v : ActivePair) :
 some (activeAcross x)=some v ↔ v.1=((x.1::x.2).map Prod.fst).sum ∧
  v.2=((x.1::x.2).map Prod.snd).sum := by cases v; simp [activeAcross,eq_comm]

/-- The tax applies even if the qualifying income test is independently
    met. Amounts in dollars rounded once at the return level. -/
inductive Assessment where
 | ordinaryRules
 | chapter1ExceptCreditPartnershipPays6655Using11OnGross (tax : Nat)
 | partnerEntityPaysAt18633AsCorporateIncludingInterestPenalties19147OnGrossExceptCredits (tax : Nat)
 deriving Repr,DecidableEq,ToJson
def administer (state : Bool) (p : PublicInterest) : Option Assessment :=
  (statusFor p).map fun t =>
   if !t.binding1987 then .ordinaryRules else if state then
    .partnerEntityPaysAt18633AsCorporateIncludingInterestPenalties19147OnGrossExceptCredits t.partnershipTaxCA
   else .chapter1ExceptCreditPartnershipPays6655Using11OnGross t.partnershipTaxUS
theorem entity_payment (state : Bool) (p : PublicInterest) (v : Assessment) :
    administer state p=some v ↔ ∃ t, TaxedAs p t ∧
     ((¬t.binding1987 ∧ v=.ordinaryRules) ∨
      (t.binding1987 ∧ ¬state ∧ v=.chapter1ExceptCreditPartnershipPays6655Using11OnGross
                  ((p.activeBusinessGrossIncludingLowerTiers*35+500)/1000)) ∨
      (t.binding1987 ∧ state ∧
       v=.partnerEntityPaysAt18633AsCorporateIncludingInterestPenalties19147OnGrossExceptCredits
                  ((p.caReportableActiveGrossIncludingLowerTiers+50)/100))) := by
  simp only [administer,Option.map_eq_some_iff,no_double_treatment]
  apply exists_congr;intro t
  apply and_congr_right; intro law
  obtain ⟨_,_,_,_,_,_,_,u,s⟩:=law
  cases h:t.binding1987 <;>cases state <;>simp [u,s,h,eq_comm]
end TaxLaw.ConstructionLaw
