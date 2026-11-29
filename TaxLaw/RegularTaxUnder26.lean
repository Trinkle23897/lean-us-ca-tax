import TaxLaw.GrossAndTentative
import TaxLaw.CreditLimit
namespace TaxLaw.MinimumLaw
open Lean
open PersonalCredit (Charges OtherCharge ceiling)
deriving instance Repr,ToJson,FromJson for OtherCharge
deriving instance Repr,ToJson,FromJson for Charges
def excludedCitations : List (String × Option OtherCharge) :=
 [("section 55",none),("section 59A",some .beat59A),
  ("subsection (m)(5)(B), (q), (t), or (v) of section 72",some .distribution72),
  ("section 143(m)",some .subsidy143m),("section 530(d)(4)",some .coverdell530),
  ("section 531",some .accumulated531),("section 541",some .holding541),
  ("section 1351(d)(1)",some .recovery1351),("section 1374",some .builtIn1374),
  ("section 1375",some .passive1375),("subparagraph (A) of section 7518(g)(6)",some .fund7518),
  ("sections 871(a) and 881",some .foreign871a881),("section 860E(e)",some .residual860Ee),
  ("section 884",some .branch884),("sections 453( l )(3) and 453A(c)",some .deferred453),
  ("section 220(f)(4)",some .medical220),("section 138(c)(2)",some .advantage138),
  ("sections 106(e)(3)(A)(ii), 223(b)(8)(B)(i)(II), and 408(d)(9)(D)(i)(II)",some .health106_223_408),
  ("section 170( o )(3)(B)",some .fractional170o),("section 223(f)(4)",some .hsa223),
  ("subsections (a)(1)(B)(i) and (b)(4)(A) of section 409A",some .deferred409A),
  ("section 36(f)",some .homebuyer36),("section 457A(c)(1)(B)",some .compensation457A),
  ("section 529A(c)(3)(A)",some .able529A),("section 24(j)(2)",some .advance24)]
private def beforeNote : List Char → List Char
 | [] => []
 | ' ' :: '(' :: 'r' :: 'e' :: 'l' :: 'a' :: 't' :: 'i' :: 'n' :: 'g' :: _ => []
 | x :: xs => x :: beforeNote xs
def names26 (rows : List String) :=
 ((rows.drop 6).take 15 ++ (rows.drop 22).take 10).map
    (fun t => String.ofList (beforeNote t.toList))
theorem each_tax_present (k : Option OtherCharge) :
 k ∈ excludedCitations.map Prod.snd := by
 cases k with
 | none => decide +kernel
 | some k => cases k <;>decide +kernel

def regularAndCredit (x : Charges) : Option (Nat × Nat × Nat) :=
 if x.credit27>x.chapterOneOtherThanExcluded then none else
 some (x.chapterOneOtherThanExcluded,ceiling x,x.tentative55b1)
theorem after_foreign_before_minimum (x : Charges) (v : Nat × Nat × Nat) :
 regularAndCredit x=some v ↔ x.credit27≤v.1 ∧ v.1=x.chapterOneOtherThanExcluded ∧
     v.2.1+x.credit27=v.1+x.additional55a ∧ v.2.2=x.tentative55b1 := by
 obtain ⟨a,b,c⟩:=v;unfold regularAndCredit ceiling;grind
theorem additions_not_regular (x : Charges) (l : List (OtherCharge × Nat)) :
 regularAndCredit {x with other:=l}=regularAndCredit x := rfl
end TaxLaw.MinimumLaw
