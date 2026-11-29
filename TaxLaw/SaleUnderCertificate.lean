import TaxLaw.CertificateHolder
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (Replacement1043 ExitSale)
open California (Date)
structure Disposed where
  holder : CertificateHolder
  salePursuantAndElection : Bool
  sold : Date
  gain : Nat
  proceeds : Nat
  inAcquisitionOrder : List Replacement1043
 deriving ToJson,FromJson,Repr
def certificateSale (p : Disposed) : ExitSale :=
 ⟨positionOf p.holder.office,eligibleName p.holder,p.holder.issuedBy,
   p.holder.writtenIdentifiesProperty && p.holder.conflictReasonablyNecessaryOrCongressionalCommitteeCondition,
   p.salePursuantAndElection,p.sold,p.proceeds,p.gain,p.inAcquisitionOrder⟩
def offered (p : Disposed) := Disposition.exitPurchases (certificateSale p)
def placed (p : Disposed) :=
 p.sold.valid2025 && p.inAcquisitionOrder.all (·.date.valid) && p.gain≤p.proceeds && Roll.ordered (offered p)
def assigned (p : Disposed) : Option (Option (Nat × List Nat)) :=
 if !placed p then none
 else if Disposition.certified (certificateSale p) then some (some (Disposition.exitTerms (certificateSale p)))
 else some none
def Divested (p : Disposed) (v : Option (Nat × List Nat)) :=
 placed p ∧ (v.isSome ↔ Eligible1043 p.holder ∧ p.salePursuantAndElection) ∧
 (∀ n xs,v=some (n,xs) → n= min p.gain (p.proceeds-Roll.costTotal p.sold (offered p)) ∧
   xs=(Roll.assign p.sold (p.gain-n) (offered p)).map (·.deferred) ∧ n+xs.sum=p.gain)
theorem sold_and_replaced (p : Disposed) (v : Option (Nat × List Nat)) :
 assigned p=some v ↔ Divested p v := by
 have c:=((match_certificate p.holder _).mp rfl)
 have h : Disposition.certified (certificateSale p) ↔ Eligible1043 p.holder ∧ p.salePursuantAndElection:=by
   rw [←c];simp [Disposition.certified,certificateSale,issuerAndProperty];grind
 let g:=p.proceeds-Roll.costTotal p.sold (offered p)
 let m:=min p.gain g
 have r:Disposition.exitTerms (certificateSale p)=
     (m, (Roll.assign p.sold (p.gain-m) (offered p)).map (·.deferred)):=by
   change (p.gain-(p.gain-g),_)=_
   rw [show p.gain-(p.gain-g)=m by unfold m;omega]
   congr 3
   change p.gain-g=p.gain-m
   unfold m;omega
 have f:placed p → (Disposition.exitTerms (certificateSale p)).1+
   (Disposition.exitTerms (certificateSale p)).2.sum=p.gain:=by
   intro k;exact Disposition.divestiture_basis (certificateSale p) (by simp [placed,certificateSale] at *;grind)
 simp only [Divested,←h,assigned,r] at *
 cases v <;>simp_all [m,g] <;>grind
def judgeSales (day : Nat) : Disposed :=
 ⟨taxJudge,true,⟨2025,10,3⟩,60000,100000,
   [⟨⟨2025,10,3⟩,30000,true,true⟩,⟨⟨2025,12,day⟩,65000,true,true⟩]⟩
theorem last_purchase :
 assigned (judgeSales 1)=some (some (5000,[30000,25000])) ∧
 assigned (judgeSales 2)=some (some (60000,[0,0])) ∧
 assigned {(judgeSales 1) with holder:={taxJudge with trustInterestAlsoAttributed:=false}}=some none := by decide +kernel
end TaxLaw.ReplacementLaw
