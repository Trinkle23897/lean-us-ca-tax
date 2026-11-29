import TaxLaw.RecoveryOfCost
namespace TaxLaw.AssetCharacterLaw
open Lean
inductive Law where | us | personal | business
 deriving Repr,DecidableEq

def extra (c : Law) : List String :=
 match c with
 | .us => []
 | .personal => ["17252.5","17265","17266"]
 | .business => ["24356.2","24356.3","24356.4"]
def commonDeductions := ["179","179B","179C","179D","179E","181","190","193","194"]
/-- Test the references, not the underlying deductibility. -/
def treatAsAmortization (l : Law) (code : String) :=
 commonDeductions.contains code || (extra l).contains code
theorem added_references (l : Law) (s : String) (v : Bool) :
 some (treatAsAmortization l s)=some v ↔ (v=true ↔ s∈commonDeductions ∨ s∈extra l) := by
 cases v <;> simp [treatAsAmortization]

/-- Full realization at FMV. Related transactions with matching
    disposal dates for eligibility. Inputs limited to §197(c) assets. -/
structure Item where
 basis : Nat
 saleAtFMV : Nat
 recovery : Nat
 deriving Repr,ToJson,FromJson
structure Collation where
 disposedYear : Nat
 related : Bool
 list197 : List Item
 deriving Repr,ToJson,FromJson
def built (x : Item) := x.saleAtFMV-x.basis
def permitted (c : Law) (p : Collation) :=
 p.related && (c == .us || p.disposedYear≥2010)
def group (p : Collation) := p.list197.filter (fun x=>x.basis≤x.saleAtFMV)
def pooled (p : Collation) :=
 min ((group p).map built).sum ((group p).map Item.recovery).sum
def alone (p : Collation) :=
 (p.list197.map (fun x=>min (built x) x.recovery)).sum

def together (c : Law) (p : Collation) :=
 let g:=permitted c p && p.list197.length>1
 (g,if g then pooled p else alone p)
theorem omit_underwater (c : Law) (p : Collation) (v : Bool × Nat) :
 some (together c p)=some v ↔
    (v.1=true ↔ p.related ∧ (c=.us ∨ p.disposedYear≥2010) ∧ p.list197.length≥2) ∧
    v.2=(if v.1 then pooled p else alone p) ∧
    (∀ x∈group p, x.basis≤x.saleAtFMV) := by
 have t:∀ x∈group p, x.basis≤x.saleAtFMV:=by simp [group]
 rcases v with ⟨b,n⟩; simp [together,permitted]; grind

def logo (year : Nat) : Collation :=
 ⟨year,true,[⟨100,150,25⟩,⟨10,15,25⟩,⟨40,25,50⟩]⟩
theorem same_transfer_different_year :
 together .personal (logo 2009)=(false,30) ∧ together .personal (logo 2010)=(true,50) := by decide +kernel
end TaxLaw.AssetCharacterLaw
