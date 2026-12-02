import TaxLaw.CheckFederalInvestment

namespace TaxLaw.IndependentNIIT

open StatutoryCheck CheckFederalInvestment

/-- Signed Form 8960 lines before the zero floor. Income already classified
    under chapter 1 and §1411 includes the applicable K-1 adjustments. -/
def line12 (i : Items) : Int :=
  i.cfcPficIncomeAdjustment - i.ordinary.allowedAllocable +
    (i.ordinary.entries.map statuteItem).sum + (i.activeSales.map statuteSale).sum

def retained (p : Portion) :=
  (line12 p.items - (p.distributedNII + p.charitableNII642c : Nat)).toNat

theorem investment_net (i : Items) : net i = (line12 i).toNat := by
  rw [net_exact]
  simp only [statuteNet, line12]
  omega

theorem trust_net (p : Portion) : undistributed p = retained p := by
  simp only [undistributed, retained, investment_net]
  omega

/-- Compute taxable excess above the threshold, then subtract the part
    exceeding investment income. Keep twelfths of a cent until applying 3.8%. -/
def form8960 (months limit n : Nat) (a : Int) : Tax :=
  let thresholdScaled := months * limit
  let excess := 12 * a.toNat - thresholdScaled
  let taxable := excess - (excess - 12 * n)
  ⟨a, n, thresholdScaled, taxable, taxable * 38⟩

theorem line17_or21 (months limit n : Nat) (a : Int) :
    assessment months limit n a = form8960 months limit n a := by
  simp only [assessment, form8960, Tax.mk.injEq, true_and]
  omega

def individualReturn (n : Nat) (p : Person) : Tax :=
  let a := p.agi62 + p.cfcPficMAGI + max 0 ((p.excluded911a1 : Int) - p.disallowed911d6)
  form8960 n (statuteThreshold p.filing) (line12 p.items).toNat a

def fiduciaryReturn (n : Nat) (f : Fiduciary) : Tax :=
  let a := f.agi67e + f.cfcPficAdjustmentToAGI
  match f.esbtSPortionAndNetIncome641 with
  | none => form8960 n 1565000 (retained f.generalPortion) a
  | some (s,income) => form8960 n 1565000 (retained f.generalPortion + retained s) (a + income)

theorem line13 (n : Nat) (p : Person) : personal n p = individualReturn n p := by
  simp only [personal, individualReturn, threshold_exact, investment_net, line17_or21]
  congr 1
  unfold Investment.adjusted
  omega

theorem line19 (n : Nat) (f : Fiduciary) : estate n f = fiduciaryReturn n f := by
  cases h : f.esbtSPortionAndNetIncome641 <;> simp [estate, fiduciaryReturn, trust_net, line17_or21, h]

def predict (x : Year) : Outcome Tax :=
  let n := x.shortMonthsFromAccountingChange.getD 12
  match x.taxpayer with
  | .individual p =>
    if jointPartOnly p.filing then .needs needElection
    else if 1 ≤ n ∧ n ≤ 12 then .ordinary (individualReturn n p) else .needs needMonths
  | .domesticEstateOrNongrantorTrust f =>
    if f.unexpiredInterests.isEmpty then .needs needInterests
    else if f.unexpiredInterests.all purpose170 then .outside
    else if 1 ≤ n ∧ n ≤ 12 then .special (fiduciaryReturn n f) else .needs needMonths
  | _ => .outside

theorem all_years (x : Year) : surtax.run x = predict x := by
  have bad (n : Nat) : (n == 0 || n > 12) = true ↔ ¬(1 ≤ n ∧ n ≤ 12) := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  rcases x with ⟨subject,months⟩
  cases subject <;> simp only [surtax, rule, run, predict, bad, ite_not, line13, line19]

theorem trust_rate_at_limit :
    let f : Fiduciary :=
      { unexpiredInterests := [.other], agi67e := 2565000, cfcPficAdjustmentToAGI := 0,
        generalPortion := ⟨{ordinary := ⟨[⟨.receipt .interest 1000000 .investment,false⟩],0⟩},400000,0⟩ }
    run {taxpayer := .domesticEstateOrNongrantorTrust f} =
      .special ⟨2565000,600000,18780000,7200000,228*1200000⟩ ∧
    (estate 12 {f with agi67e := 1565000}).tax12000thsOfCent = 0 := by decide +kernel

end TaxLaw.IndependentNIIT
