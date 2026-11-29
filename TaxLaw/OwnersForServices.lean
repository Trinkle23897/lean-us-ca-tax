import TaxLaw.TransferToNonresident
import TaxLaw.StockAttribution
namespace TaxLaw.BarrierLaw
open Lean
open Payout
inductive Purpose
 | general | reallocation | qualified465 | personal469
 deriving Repr,DecidableEq,ToJson,FromJson
def atCompany (p : Purpose) (n t : Nat) :=
 match p with
 | .general => decide (2*n ≥ t)
 | .reallocation | .qualified465 => decide (20*n ≥ t)
 | .personal469 => decide (n>0)
-- Only modify a corporation-to-owner edge. Keep the ordinary
-- half threshold in the *reverse* direction. A user of this
-- test supplies one adjudicated, nonoverlapping path. §318(a)(5)(E)
-- treats the S corporation as a partnership except on its own stock.
def fromCompany (p : Purpose) (e : Link) :=
 match e with
 | .fromCorporation n t =>
    if atCompany p n t then Link.fromPartnershipEstateOrS n t else .fromPartnershipEstateOrS 0 1
 | _ => e
def traced (p : Purpose) (xs : List Link) :=
 if xs.all linkOK then some (walk .direct (xs.map (fromCompany p))) else none
def pathFraction (p : Purpose) (e : Link) :=
 match e with
 | .fromCorporation n t => if atCompany p n t then (n,t) else (0,1)
 | _ => fraction e
def productOn (p : Purpose) (m : Mode) : List Link → Nat × Nat
 | [] => (1,1)
 | x::xs =>
    let d:=direction x
    if (m=.relative ∧ d=.relative) ∨ (m=.toEntity ∧ d=.fromEntity) then (0,1)
    else
      let k:=pathFraction p x
      let n:=productOn p d xs
      (k.1*n.1,k.2*n.2)
theorem path_of_any_length (p : Purpose) (xs : List Link) (v : Nat × Nat) :
 traced p xs=some v ↔ (∀ e∈xs,linkOK e) ∧ productOn p .direct xs=v := by
 have edge (e : Link) :
   direction (fromCompany p e)=direction e ∧ fraction (fromCompany p e)=pathFraction p e:=by
   cases e <;>simp [fromCompany,pathFraction] <;>grind [direction,fraction]
 have aux (m : Mode) : walk m (xs.map (fromCompany p))=productOn p m xs := by
  induction xs generalizing m with
  | nil =>rfl
  | cons a t ih =>
    simp only [List.map_cons,walk,productOn,(edge a).1,(edge a).2,ih]
    cases m <;>cases direction a <;>simp [canContinue,Nat.mul_comm]
 simp [traced,aux]
def employeeOwner (p : Purpose) (x : California.Enterprise.Factor) :=
 match p with
 | .general=>false
 | .reallocation=>10*x.here>x.total
 | .qualified465=>20*x.here>x.total
 | .personal469=>x.here>0
def asEmployee (p : Purpose) (x : California.Enterprise.Factor) :=
 if p != Purpose.general && properPart x then some (employeeOwner p x) else none
theorem service_ownership (p : Purpose) (x : California.Enterprise.Factor) (v : Bool) :
 asEmployee p x=some v ↔ p≠.general ∧ 0<x.total ∧ x.here≤x.total ∧
 (v=true ↔ (p=.reallocation ∧ 100*x.here>10*x.total) ∨
           (p=.qualified465 ∧ 100*x.here>5*x.total) ∨ (p=.personal469 ∧ 0<x.here)) := by
 cases p <;>cases v <;>simp [asEmployee,employeeOwner,properPart] <;>omega
def twoHops (n : Nat) : List Link := [.option,.fromCorporation n 10000]
end TaxLaw.BarrierLaw
