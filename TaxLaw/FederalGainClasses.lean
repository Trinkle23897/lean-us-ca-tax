import TaxLaw.FederalRateYears
namespace TaxLaw.IncomeDeductionsLaw
open Lean Taxable CodeConstructionLaw
open TaxCode.Forms.ScheduleD (amtA amtB amtC amtD amtE amtF top24)

/-- Taxable dollars assigned to §1(h)(1)(A)–(F), in statutory order. -/
structure GainBands where
  ordinary : Nat
  zero : Nat
  fifteen : Nat
  twenty : Nat
  depreciation : Nat
  collectible : Nat
  deriving Repr, DecidableEq

def estateGainBands (s : Gains) : GainBands :=
  let t := s.taxable
  let net := s.netCapitalWithoutDividends - s.electedGainAsInvestmentIncome
  let full := net + s.qd
  let adj := net - (s.rate28 + s.unrecaptured1250) + s.qd
  let cap := min adj t
  let a := max (t-full) (min 11450 (t-adj))
  let b := min cap (min t 3250 - (t-adj))
  let c := min (cap-b) (min t 15900 - (a+b))
  let e := min net s.unrecaptured1250 - (a+full-t)
  ⟨a,b,c,cap-b-c,e,t-(a+cap+e)⟩

def gainBands (q : FederalRateFacts) : GainBands :=
  match q.taxpayer.status with
  | some f =>
    let i := columns f q.amounts
    ⟨(amtA i).toNat,(amtB i).toNat,(amtC i).toNat,(amtD i).toNat,(amtE i).toNat,(amtF i).toNat⟩
  | none => estateGainBands q.amounts

def ChargeCeiling (cents : Nat → Nat) (s : GainBands) : Nat :=
  cents s.ordinary + 15*s.fifteen + 20*s.twenty + 25*s.depreciation + 28*s.collectible

theorem fiduciary_charge (s : Gains) :
    estateRate s = min (estateCents s.taxable) (ChargeCeiling estateCents (estateGainBands s)) := rfl

set_option maxHeartbeats 2000000 in
theorem assigned_once (q : FederalRateFacts) :
    let t := gainBands q
    t.ordinary + t.zero + t.fifteen + t.twenty + t.depreciation + t.collectible = q.amounts.taxable := by
  unfold gainBands
  cases q.taxpayer.status with
  | none => simp only [estateGainBands]; omega
  | some f =>
    let i := columns f q.amounts
    have props := TaxCode.Forms.ScheduleD.facts i (by simp [i, columns])
      (by simp [i, columns]) (by simp [i, columns]) (by simp [i, columns]) (by simp [i, columns])
    have ti : i.ti = q.amounts.taxable := rfl
    have r : 0 ≤ i.r28 := by simp [i, columns]
    have u : 0 ≤ i.u1250 := by simp [i, columns]
    have g : 0 ≤ i.ncg0 := by simp [i, columns]
    change (amtA i).toNat + (amtB i).toNat + (amtC i).toNat + (amtD i).toNat +
      (amtE i).toNat + (amtF i).toNat = q.amounts.taxable
    omega

def ordinaryRateBelow25 (q : FederalRateFacts) :=
  match q.taxpayer.status with | some f => (top24 f).toNat | none => 11450

/-- §1(h)(1)–(10). Worksheet flooring of negative subtractions.
    The previously modeled alternate literal zero bracket is also
    disclosed for individual cases where it changes the zero base. -/
def gainRows (q : FederalRateFacts) : List EstimateLine :=
  let x := q.amounts
  let t := x.taxable
  let n := x.netCapitalWithoutDividends - x.electedGainAsInvestmentIncome
  let full := n + x.qd
  let adjusted := n - (x.rate28+x.unrecaptured1250) + x.qd
  let s := gainBands q
  let low := min t (ordinaryRateBelow25 q)
  let ok := quantifiedGains q
  let charged := ok && full > 0
  let band := baseLine charged
  let charge := installmentLine charged
  let computed := baseLine ok
  let classified := ok && q.sources.isSome
  let input := q.sources.getD ⟨⟨0,0,0,0,0,0,0,0,0⟩,none,0,0⟩
  let h := input.amounts
  let stock := h.exclusion1202WithoutPercentLimit-h.actualExclusion1202
  let gains := h.directAndAttributedCollectiblesGains+stock
  let losses := h.collectiblesLoss+h.netShortTermLoss+h.longTermCarryIn1212b1B
  let maxDepr := h.depreciation1250As100PctNotAlreadyOrdinary - (h.from1231IncludedInPrevious-h.net1231Gain)
  let orig := baseLine classified
  let through := fun f => classified && input.fromPassThrough == some f
  let difference := (rateReadings (standardClass q) x).2.2
  [charge (ChargeCeiling (scheduleCents q) s) ++ charge (effectiveCents q),
   band s.ordinary ++ charge (scheduleCents q s.ordinary),
   band (t-full),
   band (min low (t-adjusted)),
   band low,
   band (t-adjusted),
   band s.zero ++ signedLine (charged && q.taxpayer.status.isSome && difference != 0) difference,
   band (min t (zeroEnd q)),
   band (t-adjusted),
   band s.fifteen ++ charge (15*s.fifteen),
   band (min adjusted t-s.zero),
   band (min t (fifteenEnd q)-(s.ordinary+s.zero)),
   band (min t (fifteenEnd q)),
   band (s.ordinary+s.zero),
   band s.twenty ++ charge (20*s.twenty),
   band s.depreciation ++ charge (25*s.depreciation),
   band (min x.unrecaptured1250 n),
   band (s.ordinary+full-t),
   band (s.ordinary+full),
   band t,
   band s.collectible ++ charge (28*s.collectible),
   computed n,
   computed adjusted,
   computed (n-(x.unrecaptured1250+x.rate28)),
   computed x.unrecaptured1250,
   computed x.rate28,
   computed x.qd,
   orig (gains-losses) ++ missingEstimate (ok && q.sources.isNone && (x.rate28 > 0 || x.unrecaptured1250 > 0))
      "Supply underlying gains, losses and depreciation to audit their classifications.",
   orig gains,orig h.directAndAttributedCollectiblesGains,orig stock,orig losses,
   orig h.collectiblesLoss,orig h.netShortTermLoss,orig h.longTermCarryIn1212b1B,
   taxLine classified "Use recognized long-term collectible gains and deductible losses.",
   orig (h.directAndAttributedCollectiblesGains-input.entitySaleAttributableCollectibles) ++ orig h.collectiblesLoss,
   baseLine (through .partnership || through .sCorporation || through .trust) input.entitySaleAttributableCollectibles,
   taxLine classified "Determine the unrecaptured §1250 amount.",
   orig (maxDepr-(losses-gains)),
   orig maxDepr,orig (losses-gains),orig losses,orig gains,
   orig (min h.from1231IncludedInPrevious h.net1231Gain),
   orig stock,orig h.exclusion1202WithoutPercentLimit,orig h.actualExclusion1202,
   orig input.allocated1231cOrdinary ++ taxLine (classified && input.allocated1231cOrdinary > 0)
     "Verify the allocation to the rate groups under Treasury forms or regulations.",
   taxLine true "Secretary may require pass-through reporting and prescribe implementing rules.",
   taxLine (classified && input.fromPassThrough.isSome) "Pass-through entity for these rate provisions.",
   taxLine (through .regulated) "Regulated investment company.",
   taxLine (through .realEstate) "Real estate investment trust.",
   taxLine (through .sCorporation) "S corporation.",
   taxLine (through .partnership) "Partnership.",
   taxLine (through .trust || through .estate) "Estate or trust.",
   taxLine (through .commonTrust) "Common trust fund.",
   taxLine (through .electing1295) "Qualified electing fund."]

end TaxLaw.IncomeDeductionsLaw
