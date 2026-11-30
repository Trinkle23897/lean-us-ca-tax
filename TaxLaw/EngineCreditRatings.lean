import TaxLaw.AlternativeVehicleBasis

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def cellOrLeanRows (x : PriorVehicle) : CreditRows :=
  let q := x.ratings
  let c := q.system == .fuelCell
  let l := q.system == .leanBurn
  let k := vehicleKnown x
  let a := vehicleQualified x
  let w := q.gvwr
  let regular := motorLight q
  let v := fuelCellPremium q
  let base := baseCity q
  let cc := money (a && c) (motorCredit x)
  let lc := money (a && l) (motorCredit x)
  let bonus := fun n => [money (a && c && v == n) n]
  -- Amount and fuel-cell rules, including the two inertia tables.
  [[money k (motorCredit x),requireReview (!k) "Reconcile historical certification, MSRP, exact class, sale date, grouping and §179."],
   [cc],[lc],
   [money (a && q.system == .hybrid) (motorCredit x)],
   [money (a && q.system == .alternative) (motorCredit x)],
   [note true "Conversion provision repealed. Verify former-law conversions separately."],
   [money (a && c) (fuelCellGross q x.placed)],
   [money (a && c && w ≤ 8500) (fuelCellGross q x.placed)],
   [money (a && c && 8500 < w && w ≤ 14000) 10000],
   [money (a && c && 14000 < w && w ≤ 26000) 20000],
   [money (a && c && 26000 < w) 40000],
   [money (a && c && regular) v],
   bonus 1000,bonus 1500,bonus 2000,bonus 2500,bonus 3000,bonus 3500,bonus 4000,
   [countWhen (k && regular) base],
   [countWhen (k && q.group == .passenger && base > 0) base],
   [countWhen (k && q.group == .truck && base > 0) base],
   [countWhen (k && regular) q.inertiaClass],
   [cc],
   [note (c && q.oxygenAndOnboardHydrogen) "Onboard hydrogen and oxygen fuel-cell propulsion."],
   [clause (c && q.group != .other) (!q.bin5AfterEnactment) (.instruction "Timely Tier II Bin 5 certification.")],
   [note (c && x.originalUse) "Original use."],
   [note (c && x.acquiredForUseOrLease) "Acquired for use or lease."],
   [note (c && x.manufactured) "Manufacturer-built."],
   -- Fuel economy and lifetime savings.
   [lc],
   [money (a && l) (economyBaseAward q)],
   [countWhen (k && l) base],
   [money (a && l) (conservationAward q)],
   [lc],
   [note (l && oldPowertrain q) "Qualified advanced lean-burn engine."],
   [note (l && q.excessAir) "Excess air."],
   [note (l && q.directInjection) "Direct injection."],
   [rateWhen (k && l && economyPercent q ≥ 125) (100*economyPercent q)],
   [clause (l && q.modelYear ≥ 2004) (!cleanBin q) (.instruction "Emissions certification for the model.")],
   [note (l && w ≤ 6000 && cleanBin q) "Tier II Bin 5."],
   [note (l && 6000 < w && w ≤ 8500 && cleanBin q) "Tier II Bin 8 or better."],
   [note (l && x.originalUse) "Original use."],
   [note (l && x.acquiredForUseOrLease) "Acquired for use or lease."],
   [note (l && x.manufactured) "Manufacturer-built."],
   [countWhen (a && l) (conservationGallons q)],
   [countWhen (a && l) (1200000/base)],
   [countWhen (a && l) (1200000/q.cityTenths)]]

def hybridMotorRows (x : PriorVehicle) : CreditRows :=
  let q := x.ratings
  let h := q.system == .hybrid
  let a := h && vehicleQualified x
  let small := motorLight q
  let w := q.gvwr
  let large := a && !small
  let oil := h && q.rechargeableWithConsumableEngine
  let r := hybridRatePct q
  let cap := hybridCostLimit q
  let power := 10000*q.pulsePower/motorPower q
  [[money a (motorCredit x)],
   [money (a && small) (motorSchedule q x.placed)],
   [money (a && small) (economyBaseAward q)],
   [money (a && small) (conservationAward q)],
   [money large (motorSchedule q x.placed)],
   [rateWhen large (100*r)],
   [rateWhen (large && r == 20) 2000],
   [rateWhen (large && r == 30) 3000],
   [rateWhen (large && r == 40) 4000],
   [money large (incrementalMotor q cap)],
   [money (large && w ≤ 14000) 7500],
   [money (large && 14000 < w && w ≤ 26000) 15000],
   [money (large && 26000 < w) 30000],
   [money large q.comparisonPrice],
   [note large "Manufacturer certifies increment over comparable conventional vehicle."],
   [note h "Hybrid classification."],
   [note a "Qualified hybrid motor vehicle."],
   [note oil "Dual onboard propulsion sources."],
   [note oil "Heat or internal combustion engine."],
   [note oil "Rechargeable storage."],
   [note (h && small && q.epaApproved && q.hybridCaliforniaLevEquivalent) "Equivalent California standard."],
   [note (h && small && w ≤ 6000 && cleanBin q) "Bin 5."],
   [note (h && small && w > 6000 && cleanBin q) "Bin 8 or better."],
   [clause h (!powerAvailable q) (.rateBps power)],
   [rateWhen (h && small) 400],
   [rateWhen (h && 8500 < w && w ≤ 14000) 1000],
   [rateWhen (h && 14000 < w) 1500],
   [note (h && !small && q.heavyEngineCertified) "Diesel or ottocycle heavy-duty engine certification."],
   [note (h && x.originalUse) "Original use."],
   [note (h && x.acquiredForUseOrLease) "Acquired for use or lease."],
   [note (h && x.manufactured) "Manufacturer-built."],
   [money (h && !small && w < 8500) 0,
    requireReview (h && !small && w == 8500) "Resolve power threshold at exactly 8,500 pounds for an unclassified vehicle."],
   [note oil "Combustible fuel releases energy in auxiliary unit."],
   [rateWhen (h && small && motorPower q > 0) power],
   [rateWhen (h && !small && motorPower q > 0) power],
   [money x.alsoEligible30D 0]]

def alternativeMotorRows (x : PriorVehicle) : CreditRows :=
  let q := x.ratings
  let a := q.system == .alternative
  let ok := a && vehicleQualified x
  let mixed := a && !q.alternativeOnly
  let bonus := a && environmentRate q == 80
  let w := q.gvwr
  let share := shareRate q
  [[money (ok && !mixed) (motorSchedule q x.placed)],
   [rateWhen ok (100*environmentRate q)],
   [rateWhen ok 5000],
   [rateWhen (ok && bonus) 3000],
   [note (bonus && q.epaApproved) "Most stringent nonzero federal emissions standard."],
   [note (bonus && q.californiaOrder) "Most stringent nonzero California standard with waiver."],
   [note (a && w > 14000) "Use standards available on the 2005 enactment date."],
   [money ok (incrementalMotor q (alternativeCostLimit q))],
   [money (ok && w ≤ 8500) 5000],
   [money (ok && 8500 < w && w ≤ 14000) 10000],
   [money (ok && 14000 < w && w ≤ 26000) 25000],
   [money (ok && 26000 < w) 40000],
   [note a "Alternative fuel definitions."],
   [money (ok && !mixed) (motorCredit x)],
   [note (a && q.alternativeOnly) "Only alternative fuel."],
   [note (a && x.originalUse) "Original use."],
   [note (a && x.acquiredForUseOrLease) "Acquired for use or lease."],
   [note (a && x.manufactured) "Manufacturer-built."],
   [note (a && oldMotorFuel q.fuel) "Qualifying gas, hydrogen or methanol liquid."],
   [money (ok && mixed) (motorSchedule q x.placed)],
   [rateWhen (ok && share == 70) 7000],
   [rateWhen (ok && share == 90) 9000],
   [clause mixed (w ≤ 14000) (.count w)],
   [note (mixed && q.efficientCombinationCertified) "Manufacturer-certified combination."],
   [note (mixed && motorCleanAir q) "Federal or California emissions approval."],
   [note (mixed && q.epaApproved) "Clean Air Act certificate."],
   [note (mixed && q.californiaOrder) "California order."],
   [note (mixed && x.originalUse) "Original use."],
   [note (mixed && x.acquiredForUseOrLease) "Acquired for use or lease."],
   [note (mixed && x.manufactured) "Manufacturer-built."],
   [rateWhen (mixed && share == 70) q.alternativeShareBps],
   [rateWhen (mixed && share == 90) q.alternativeShareBps]]

end TaxLaw.BusinessCreditsLaw
