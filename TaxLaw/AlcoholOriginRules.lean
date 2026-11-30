import TaxLaw.EarlierBiofuel

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def bioOriginRows (x : BioVintage) : CreditRows :=
  let known := bioKnown x
  let g := alcoholGallons x
  let v := originalBio x
  let applied := earnedAlcohol x
  let mix := applied && x.category == .mixture
  let pure := applied && x.category == .pure
  let small := applied && x.category == .smallEthanol
  let renew := applied && x.category == .secondGeneration
  let feed := x.quality
  let std := x.category == .secondGeneration && !aquaticException feed
  let sold := x.soldToAnother
  let forMix := x.use == .mixBusiness
  let algae := renew && aquaticException feed
  let low := feed.proofWithoutDenaturants < 190
  let count := fun (b : Bool) => [countWhen b g]
  let amount := fun (b : Bool) => [money b v]
  let rate := fun (b : Bool) => [fractional b (earlierBioRate x) 10000]
  let say := fun (b : Bool) (s : String) => [note b s]
  let deny := fun (b : Bool) => [money (known && b) 0]
  [[money known v, note known "Single ordered component in its originating year.",
    requireReview (!known) "Verify historical amendments, elections, quantity allocation and prior uses."],
   amount mix,amount pure,amount small,amount renew,
   say applied "Apply the ethanol-specific rates when required.",
   rate mix,
   count mix,
   count (mix && sold),count (mix && !sold),
   say mix "Only qualifying business sale or use.",
   count mix,
   [countWhen mix x.origination],
   deny (x.category == .mixture && x.casualOffFarm),
   rate pure,
   count (pure && !sold),count (pure && sold),
   deny (x.category == .pure && !sold && x.previousRetailBlendCredit),
   rate ((mix || pure) && low),
   rate small,
   say small "Small producer's qualifying ethanol.",
   count (small && sold),
   count (small && sold && forMix),
   count (small && sold && x.use == .burnBusiness),
   count (small && sold && x.use == .retailToTank),
   count (small && !sold),
   count small,
   deny (x.category == .smallEthanol && x.boughtAndRedistilled),
   say known "Adding denaturant alone does not produce a mixture.",
   amount renew,
   rate renew,
   [fractional renew (alcoholOffset x) 10000],
   [fractional renew (ethanolOffset x) 10000],
   count renew,
   count (renew && sold),
   count (renew && sold && forMix),
   count (renew && sold && x.use == .burnBusiness),
   count (renew && sold && x.use == .retailToTank),
   count (renew && !sold),
   deny (x.category == .secondGeneration && x.boughtAndRedistilled),
   count (renew && forMix),
   count (renew && forMix && sold),
   count (renew && forMix && !sold),
   say renew "Check fuel, feedstock and registration.",
   say (renew && feed.liquid) "Second-generation liquid fuel.",
   say renew "Derived from qualified feedstock.",
   say (renew && feed.epaRegistered) "EPA registration.",
   deny (x.category == .secondGeneration && feed.base != .nonAlcohol && feed.proofWithoutDenaturants < 150),
   say std "Apply water, sediment, ash and acidity limits.",
   deny (std && feed.waterAndSedimentBps > 400),
   deny (std && feed.ashBps > 100),
   deny (std && feed.acidThousandths > 25000),
   say renew "Eligible feedstock.",
   count (renew && feed.feed == .recurringCellulosic),
   count (renew && feed.feed == .cultivatedAquatic),
   say algae "Aquatic feedstock sold for qualifying refining.",
   count algae,
   say algae "Refined fuel satisfies registration and quality limits in the producer's hands.",
   deny (x.category == .secondGeneration && feed.previouslyTakenAquaticFuel),
   say (renew && x.patrons.eligible1381) "Apply §40(g)(6) patron allocation.",
   deny (x.category == .secondGeneration && !x.registered4101),
   [money (x.category == .secondGeneration && !secondYears x) 0,
    note known "Direct production ended December 31, 2024. Check Form 6478 line 3 for fiscal-year allocations."],
   [countWhen renew 2027,note renew "Final calendar year of carry under §40(e)(2)."],
   [clause known False (.cents x.overlappingExciseCents)]]

def bioResidualRows (x : BioVintage) : CreditRows :=
  let ok := bioKnown x
  let f := x.quality
  let credit := originalBio x
  let d := x.diversion.getD ⟨.smallProducer,0,0,false,false,false,false⟩
  let past := ok && credit > 0 && x.diversion.isSome
  let due := past && applicableDiversion x d
  let currently := fun k => past && x.category == k
  let qty := fun (b : Bool) => [countWhen b d.gallons]
  let tax := fun k => [fractional (due && x.category == k) (earlierBioRate x*d.gallons) 10000]
  let say := fun (b : Bool) (s : String) => [note b s]
  let other := x.category != .secondGeneration
  let table := earlyYears x && f.base == .ethanol
  let small := x.category == .smallEthanol
  let c := x.patrons
  let coop := ok && c.eligible1381 && (small || !other)
  let chosen := coop && c.timelyPatronageElection
  let assigned := if chosen then c.amountAssigned else 0
  let dates := c.periodEnd.valid && (assignmentDate c).valid
  let valid := coop && assigned ≤ credit && (!chosen || dates)
  let reduction := coop && c.priorReduction > 0
  [[note ok "Apply fuel definitions and diversion taxes."],
   say (eligibleAlcohol f) "Includes qualifying methanol and ethanol.",
   say f.fossilDerived "Petroleum, natural gas and coal alcohol excluded.",
   say (f.proofWithoutDenaturants < 150 && f.base != .nonAlcohol) "Below 150 proof.",
   [countWhen ok f.proofWithoutDenaturants],
   say x.qualifiesAsMixtureOfFuel "Include gasoline or qualifying engine fuel.",
   qty (due && currently .mixture),qty (currently .mixture),
   say (due && currently .mixture) "Tax the person responsible.",
   qty (currently .mixture && d.separated),
   qty (currently .mixture && !d.separated && d.nonfuel),
   tax .mixture,
   qty (due && currently .pure),qty (currently .pure && x.soldToAnother),
   qty (due && currently .pure),tax .pure,
   qty (due && currently .smallEthanol),qty (currently .smallEthanol),
   qty (due && currently .smallEthanol),tax .smallEthanol,
   qty (due && currently .secondGeneration),qty (currently .secondGeneration),
   qty (due && currently .secondGeneration),tax .secondGeneration,
   say due "Excise collection and penalties apply.",
   [countWhen ok x.includedDenaturants,requireReview (50*x.includedDenaturants > x.totalGallons)
     "Use the approved formula and exclude denaturants over two percent."],
   say ok "Apply §52(d) allocation to estates and trusts.",
   [money (!other && !(x.producedHere && x.usedHere)) 0],
   [money (other && !x.producedHere && !x.usedHere) 0],
   say (other && !earlyYears x) "General expiration.",
   [money (other && x.origination > 2011) 0],
   [money (other && x.statutoryExciseSuspension) 0],
   [money (ok && x.earlierUsesDollars ≤ credit) (bioBalance x),
    note ok "Apply §40 first for the three-taxable-year cessation rule.",
    requireReview (x.earlierUsesDollars > credit) "Prior uses exceed the reconstructed amount."],
   say (!other) "Second-generation production has a separate termination date.",
   [money x.electedOut 0],
   [countWhen ok 3,note ok "Election or revocation window starts at the unextended return deadline."],
   say ok "Use the prescribed election procedure.",
   say small "Apply producer limits.",
   [countWhen small x.smallCaps.peakAnnualCapacity],
   say small "Aggregate §267(f) and §52(b) groups using more-than-50-percent control.",
   say small "Test both entity and owner.",
   say small "Allocate co-owned capacity.",
   say small "Apply Treasury anti-avoidance rules.",
   [money (small && x.smallCaps.peakAnnualCapacity > 60000000) 0],
   [countWhen small (alcoholGallons x)],
   [money (valid && chosen) assigned,requireReview (coop && !valid) "Establish proper allocation and timely notices."],
   say chosen "Timely irrevocable election with written patron notice.",
   [money valid (credit-assigned)],
   [clause (valid && chosen) False (.date (assignmentDate c))],
   say reduction "Apply reduction against the retained credit first.",
   [money reduction c.priorReduction],
   [money reduction c.priorRetained],
   [money reduction (c.priorReduction-c.priorRetained)],
   say table "Ethanol blender table.",
   [fractional table (alcoholBlender x false) 10000],
   [fractional table (alcoholBlender x true) 10000],
   [fractional (table && due) (earlierBioRate x*d.gallons) 10000],
   [countWhen table x.origination],
   [clause (table && x.origination > 2008 && x.officialShortfallAllEarlierYears) False (.cents 51)],
   say x.officialShortfallAllEarlierYears "Treasury annual determination below 7.5 billion gallons since 2008."]

end TaxLaw.BusinessCreditsLaw
