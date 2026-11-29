import TaxLaw.MixedAccounts
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (DividendFacts ShareAdjustment peak exceptionalSize grossDividend)
deriving instance ToJson,FromJson,Repr for DividendFacts
deriving instance ToJson,Repr for ShareAdjustment
def exceeds (ca : Bool) (d : DividendFacts) :=
 let es:=(d.exDay,grossDividend ca d)::d.otherExDates
 exceptionalSize d.preferred (d.electedProvenValueDayBefore.getD d.currentBasis)
    (d.electedProvenValueDayBefore.getD d.basisWithout1059) (peak es d.exDay 85) (peak es d.exDay 365)
def beginDates (es : List (Nat × Nat)) (day duration : Nat) :=
 (es.map Prod.fst).filter (fun i=>i≤day && day<i+duration)
theorem at_least_one_peak (es : List (Nat × Nat)) (day dur : Nat) (n : Nat) :
 n≤peak es day dur ↔ n=0 ∨ ∃ d∈beginDates es day dur,n≤Disposition.windowSum es d dur := by
 have g(xs : List Nat) (m : Nat): n≤xs.foldl max m ↔ n≤m ∨ ∃ i∈xs,n≤i:=by
   induction xs generalizing m with
   | nil=>simp
   | cons p q h=>
     rw [List.foldl_cons,h]
     constructor
     · rintro (z|⟨w,b,e⟩)
       · by_cases t:n≤m
         · exact .inl t
         · exact .inr ⟨p,by simp,by omega⟩
       · exact .inr ⟨w,by simp [b],e⟩
     · rintro (z|⟨w,b,e⟩)
       · left;omega
       · rcases List.mem_cons.mp b with rfl|k
         · left;omega
         · exact .inr ⟨w,k,e⟩
 unfold peak
 rw [g]
 constructor
 · rintro (z|⟨w,b,e⟩)
   · left;omega
   · obtain ⟨a,j,rfl⟩:=List.mem_map.mp b
     exact .inr ⟨a,j,e⟩
 · rintro (rfl|⟨w,b,e⟩)
   · exact .inl (by omega)
   · exact .inr ⟨_,List.mem_map.mpr ⟨w,b,rfl⟩,e⟩
theorem threshold_for_share (ca : Bool) (d : DividendFacts) (v : Bool) :
 some (exceeds ca d)=some v ↔ (v=true ↔
    let es:=(d.exDay,grossDividend ca d)::d.otherExDates
    100*peak es d.exDay 85≥(if d.preferred then 5 else 10)*d.electedProvenValueDayBefore.getD d.currentBasis ∨
    100*peak es d.exDay 365>20*d.electedProvenValueDayBefore.getD d.basisWithout1059) := by
 rw [yes_no]
 cases k:d.preferred <;> simp [exceeds,exceptionalSize,k] <;> omega
def allowedDividend (ca : Bool) (d : DividendFacts) :=
 if ca then d.allowed24402 else d.allowed243or245or245A
def untaxed (ca : Bool) (d : DividendFacts) :=
 grossDividend ca d - (d.grossInclusion-allowedDividend ca d)
def reduction (ca : Bool) (d : DividendFacts) :=
 if Disposition.preferredProtection d then min d.excessOverStatedLessEarlierReductions (untaxed ca d)
 else untaxed ca d
def excepted (d : DividendFacts) :=
 d.heldFromInceptionNoOutsideEarningsConsistentWithPurpose ||
 d.qualifying243NoOutsideGroupEarnings || (Disposition.preferredProtection d && d.overFiveYears)
def reliable (ca : Bool) (d : DividendFacts) :=
 d.yearOfReceipt==2025 && d.corporateRecipient &&
 (!ca || (d.purchased && d.allowed24402==0 && d.sec24452b==0)) &&
 d.grossInclusion≤grossDividend ca d && allowedDividend ca d≤d.grossInclusion &&
 !(Disposition.forced d && (excepted d || Disposition.preferredProtection d))
def adjustStock (ca : Bool) (d : DividendFacts) :=
 if reliable ca d then
   let r:=Disposition.extraordinary ca d
   if r==.review then none else some r
 else none
def Required (ca : Bool) (d : DividendFacts) :=
 Disposition.forced d ∨ (exceeds ca d ∧ ¬excepted d ∧ ¬d.overTwoYearsBeforeEarliestDeclarationAnnouncementOrAgreement)
def newShare (ca : Bool) (d : DividendFacts) :=
 ShareAdjustment.adjust d.exDay (d.currentBasis-reduction ca d) d.yearOfReceipt
      (untaxed ca d-d.currentBasis) d.optionsOr304CausedDividend
def Consequence (ca : Bool) (d : DividendFacts) (v : ShareAdjustment) :=
 reliable ca d ∧ ((¬Required ca d ∧ v=.unchanged) ∨
    (Required ca d ∧ (Disposition.preferredProtection d → d.disposed) ∧ v=newShare ca d))
theorem basis_or_gain (ca : Bool) (d : DividendFacts) (v : ShareAdjustment) :
 adjustStock ca d=some v ↔ Consequence ca d v := by
 have unfoldE:Disposition.extraordinary ca d=
    if d.grossInclusion>grossDividend ca d || allowedDividend ca d>d.grossInclusion ||
        (Disposition.forced d && (excepted d || Disposition.preferredProtection d)) then .review
    else if !Disposition.forced d && (!exceeds ca d || excepted d ||
        d.overTwoYearsBeforeEarliestDeclarationAnnouncementOrAgreement) then .unchanged
    else if Disposition.preferredProtection d && !d.disposed then .review else newShare ca d:=rfl
 have distinct:newShare ca d≠.review:=by simp [newShare]
 simp only [adjustStock,unfoldE,Consequence,reliable,Required]
 grind (splits:=18)
theorem basis_floor_and_excess (d : DividendFacts) (ca : Bool) (atDate b y g : Nat) (onlyRedeemed : Bool)
 (ok : adjustStock ca d=some (.adjust atDate b y g onlyRedeemed)) (h : ¬Disposition.preferredProtection d) :
 b+untaxed ca d=d.currentBasis+g ∧ (0<g → b=0) ∧ y=d.yearOfReceipt ∧ atDate=d.exDay := by
 have c:=(basis_or_gain ..).mp ok
 simp [Consequence,newShare,reduction,h] at c
 grind
end TaxLaw.ReplacementLaw
