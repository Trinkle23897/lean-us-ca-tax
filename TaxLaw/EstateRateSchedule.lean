import TaxLaw.ExemptionsOn1041And541
namespace TaxLaw.FiduciaryLaw
open Lean
/-- 2025 Form 1041 rate schedule in cents. -/
def printed1041 (d : Nat) :=
  if d ≤ 3150 then 10*d else
  if d ≤ 11450 then 31500+24*(d-3150) else
  if d ≤ 15650 then 230700+35*(d-11450) else
  377700+37*(d-15650)

theorem four_federal_brackets (d : Nat) :
    TrustIncome.graduatedCents d = printed1041 d := by
  unfold TrustIncome.graduatedCents printed1041
  grind

structure Income1041 where
  esbtS : Bool
  netTaxable : Nat
  section1hRegular0To20 : Nat
  deriving Repr, ToJson, FromJson

def tax1041 (p : Income1041) := TrustIncome.regular p.esbtS p.netTaxable p.section1hRegular0To20

def byBracket (p : Income1041) (d : Nat) :=
  if p.esbtS then 37*d else printed1041 d

def NormalTaxUS (p : Income1041) (n : Nat) :=
  let ordinary := p.netTaxable - p.section1hRegular0To20
  let middle := min 15900 p.netTaxable - max 3250 ordinary
  let last := p.netTaxable - max 15900 ordinary
  let c := min (byBracket p p.netTaxable) (byBracket p ordinary + 15*middle+20*last)
  100*n ≤ c+50 ∧ c < 100*n+50

theorem lower_of_both_rates (p : Income1041) (n : Nat) :
    some (tax1041 p)=some n ↔ NormalTaxUS p n := by
  have stack (t o : Nat) :
      15*(t-max o 3250)+5*(t-max o 15900) =
      15*(min 15900 t - max 3250 o)+20*(t-max 15900 o) := by omega
  simp only [tax1041,TrustIncome.regular,NormalTaxUS,byBracket,stack,
      four_federal_brackets,Nat.add_assoc,Nat.mul_comm _ 37,Option.some.injEq]
  omega

/-- 541 line 21b, no §17733 exemption on the S share; the S
    share enters line 27 jointly with the rest of the income. -/
def sectionS (ordinaryAndS : Nat × Nat) : Nat × Nat × Int :=
  ( (California.portion ordinaryAndS.2 1230).toNat,TrustIncome.credit .esbtS 0 false,
      California.behavioralHealth (ordinaryAndS.1+ordinaryAndS.2))

theorem highest_rate_and_zero_credit (p : Nat × Nat) (v : Nat × Nat × Int) :
    some (sectionS p)=some v ↔
      1000*v.1 ≤ 123*p.2+500 ∧ 123*p.2<1000*v.1+500 ∧ v.2.1=0 ∧
      v.2.2=((p.1+p.2-1000000+50)/100:Nat) := by
  obtain ⟨q,n,h⟩ := v
  simp [sectionS,TrustIncome.credit,California.portion,California.behavioralHealth,
        California.nearest,California.pos];omega
end TaxLaw.FiduciaryLaw
