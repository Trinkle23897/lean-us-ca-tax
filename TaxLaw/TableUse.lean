import Lean.Data.Json

namespace TaxLaw.TableUse
open Lean

/-- The second case is specifically §443(a)(1), a short return caused by a
    change in annual accounting period. It is not a part-year move. -/
inductive Kind where
  | individual | periodChange | estate | trust
  deriving Repr, ToJson, FromJson, DecidableEq

structure Context where
  kind : Kind := .individual
  /-- Applicability of the special tax under RTC §17504(b), not mere receipt of a payment. -/
  specialDistribution : Bool := false
  deriving Repr, ToJson, FromJson, DecidableEq

def excepted (ca : Bool) (p : Context) :=
  p.kind != .individual || (ca && p.specialDistribution)

def errorMessage := "This 1040/540 model excludes trusts, estates, section 443(a)(1) period changes and RTC 17504(b)."

def validate (p : Context) : Except String Unit :=
  if excepted true p then .error errorMessage else .ok ()

/-- Every exclusion of §3(b) is also an exclusion of §17048(b). -/
theorem excludes_both (p : Context) (h : excepted false p) : excepted true p := by
  simp [excepted] at *; grind

theorem disallowed (ca : Bool) (p : Context) (h : excepted ca p) :
    validate p = .error errorMessage := by
  cases ca with
  | false => simp [validate,excludes_both p h]
  | true => simp [validate,h]

end TaxLaw.TableUse
