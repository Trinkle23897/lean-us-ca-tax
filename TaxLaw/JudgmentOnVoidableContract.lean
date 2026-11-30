import TaxLaw.WhenFranchisePowersCease
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open CompanyLife (Contract Court AtContract trigger challenge mustRescind rescinded)
deriving instance Repr,ToJson,FromJson for AtContract,Contract

/-- Status at signing includes intraday priority of qualification,
    account assignment and relief. No-account status lasts to the
    earlier of qualification and an FTB account. An account holder's
    §23304.1(d) period ends at qualification or relief, if earlier. -/
def operativeAt (d : Date) : AtContract → Prop
   | .ordinary suspended => suspended
   | .foreignUnqualifiedNoAccount y llc =>
       (∃ s,y=some s ∧ s.stamp≤d.stamp) ∧
        (if llc then 20140101 else 19910101)≤d.stamp
   | .unqualifiedWithAccount date notice =>
       notice ∧ ∃ n,date=some n ∧ Home.ordinal n+61≤Home.ordinal d

theorem period_comparison (d : Date) (s : AtContract) :
    trigger d s ↔ operativeAt d s := by
   cases s with
   | ordinary a => rfl
   | foreignUnqualifiedNoAccount y llc => cases y <;> simp [trigger,operativeAt] <;> omega
   | unqualifiedWithAccount n b => cases n <;> simp [trigger,operativeAt] <;> omega

def entryDates (x : Contract) :=
   x.entered.valid && match x.thenStatus with
     | .ordinary _ => true
     | .unqualifiedWithAccount d _ | .foreignUnqualifiedNoAccount d _ => d.all Date.valid

def voidable (x : Contract) : Prop :=
    x.madeInCA ∧ operativeAt x.entered x.thenStatus ∧ x.anotherParty ∧ ¬x.effectiveRetroactiveCure

structure CourtOrder where
   voidableByOtherParty : Bool
   mayAssertInSuit : Bool
   orderRescission : Bool
   rescissionEffective : Bool
   deriving Repr,ToJson,DecidableEq

def contestContract (x : Contract × Court) : Option CourtOrder :=
  if !entryDates x.1 then none else
  let v := challenge x.1
  some ⟨v,v && x.2.suitByPartyInCompetentCourt,mustRescind v x.2,rescinded v x.2⟩

theorem restitution_and_opportunity_first (x : Contract × Court) (v : CourtOrder) :
    contestContract x=some v ↔ entryDates x.1 ∧ (v.voidableByOtherParty ↔ voidable x.1) ∧
     (v.mayAssertInSuit ↔ v.voidableByOtherParty ∧ x.2.suitByPartyInCompetentCourt) ∧
     (v.orderRescission ↔ v.mayAssertInSuit ∧ x.2.reasonableOpportunityToCure ∧
         x.2.courtFindsVoidable ∧ x.2.fullRestitution) ∧
     (v.rescissionEffective ↔ v.orderRescission ∧ x.2.finalJudgment) := by
   have h : challenge x.1 ↔ voidable x.1 := by
     simp [challenge,voidable,period_comparison,and_assoc]
   rcases v with ⟨a,b,c,d⟩
   simp [contestContract]
   rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c),Bool.eq_iff_iff (b:=d)]
   simp [mustRescind,rescinded,h,and_assoc];grind

structure DemandLetter where
  addressableUnqualifiedAccount : Bool
  mailedWrittenForFilingPaymentOr23772or23774 : Date
  firstComplied : Option Date
  statusToday : Date
  revisedErrorFinding : Bool
  deriving Repr,ToJson,FromJson

def firstDefaultDay (x : DemandLetter) :=
   California.Statute.plusDays 61 x.mailedWrittenForFilingPaymentOr23772or23774

/-- The public entries accompany the entity name, number, specified
    default and demand date. A later correction is also public. -/
def disclosure (x : DemandLetter) : Option (Option Date × Bool) :=
  if !x.mailedWrittenForFilingPaymentOr23772or23774.valid || !x.statusToday.valid ||
     !x.firstComplied.all Date.valid then none else
  let d := firstDefaultDay x
  let makePublic := x.addressableUnqualifiedAccount && d.stamp≤x.statusToday.stamp &&
                    !x.firstComplied.any (fun s => s.stamp<d.stamp)
  some (if makePublic then some d else none,x.revisedErrorFinding)

def demandRecord (x : DemandLetter) :=
   x.addressableUnqualifiedAccount ∧ (firstDefaultDay x).stamp≤x.statusToday.stamp ∧
   (firstDefaultDay x).stamp≤(x.firstComplied.getD x.statusToday).stamp
   deriving Decidable

theorem correction_public (x : DemandLetter) (v : Option Date × Bool) :
   disclosure x=some v ↔ x.mailedWrittenForFilingPaymentOr23772or23774.valid ∧
      x.statusToday.valid ∧ x.firstComplied.all Date.valid ∧
    v.1=(if demandRecord x then some (firstDefaultDay x) else none) ∧ v.2=x.revisedErrorFinding := by
   cases v; cases p : x.firstComplied <;> simp [disclosure,demandRecord,p] <;> grind

def demandContract (march : Nat) (restitution : Bool) : Contract × Court :=
   (⟨true,⟨2025,3,march⟩,.unqualifiedWithAccount (some ⟨2025,1,1⟩) true,true,false⟩,
      ⟨true,true,true,restitution,true⟩)
end TaxLaw.CompanyGroupLaw
