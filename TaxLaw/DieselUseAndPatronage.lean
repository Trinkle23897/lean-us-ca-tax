import TaxLaw.AgriDieselGallon

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def farmDieselRows (x : AgriDieselSale) : CreditRows :=
  let ok := agriKnown x
  let n := farmCents x
  let g := countedGallons x
  let enabled := ok && g > 0
  let small := ok && capacityGroup x ≤ 60000000
  let renewable := bioRequirements x && x.kind == .biomassRenewable
  let bio := bioRequirements x && !renewable
  let sale := enabled && !x.selfUse
  let d := x.diversionThisYear.getD ⟨.retail,0,0,false,false,false,false⟩
  let credited := x.diversionThisYear.isSome
  let blended := credited && d.claimed == .mixture
  let retailed := credited && d.claimed == .retail
  let farmer := credited && d.claimed == .smallProducer
  let diverted := dieselDiversion d
  let tax := diversionCents d
  let p := x.patrons
  let coop := ok && p.eligible1381
  let elected := coop && p.timelyPatronageElection
  let assigned := if elected then p.amountAssigned else 0
  let allowable := DRD.ratio 1 100 n
  let valid := coop && assigned ≤ allowable && (!elected ||
    (p.periodEnd.valid && (assignmentDate p).valid))
  let reduced := coop && p.priorReduction > 0
  let old := fun (s : String) => [clause True True (CreditEffect.instruction s)]
  let say := fun (b : Bool) (s : String) => [note b s]
  let count := fun (b : Bool) (v : Nat) => [countWhen b v]
  let amount := fun (b : Bool) (v : Nat) => [clause b False (CreditEffect.cents v)]
  [[clause ok False (.cents n),requireReview (!ok) "Reconcile chronological allocation, ownership and production limits."],
   old "Mixture credit ended in 2024.",
   old "Pure fuel credit ended in 2024.",
   amount enabled n,
   say ok "Credit categories under §40A(b).",
   old "One dollar per gallon of qualifying mixture input.",
   old "Biodiesel with diesel fuel.",
   old "Sell as fuel.",
   old "Producer uses as fuel.",
   old "Count only qualified input.",
   old "Business sale or use.",
   old "Year of sale or use.",
   old "Exclude casual off-farm production.",
   old "One dollar per gallon of pure fuel.",
   old "Use in business.",
   old "Retail sale into the buyer's vehicle tank.",
   old "No second credit to the retail buyer.",
   old "Manufacturer or importer certificate for mixture and pure fuel credits.",
   [clause enabled False (.cents (Production.perGallon (agriBatch x))),
    note enabled "Include the small producer credit in regular gross income under §87. Exclude for individual AMT."],
   [countWhen enabled g,note (x.onDate.stamp ≥ 20250701)
     "For sale or use after June 30, meet the exclusive United States, Mexico or Canada feedstock rule."],
   count sale g,
   count (sale && x.purpose == .mixBusiness) g,
   count (sale && x.purpose == .burnBusiness) g,
   count (sale && x.purpose == .retailToTank) g,
   count (enabled && x.selfUse) g,
   count enabled (15000000-volumeBefore x),
   say (enabled && x.onDate.stamp ≥ 20250701) "The small producer and §45Z credits may apply to the same gallon.",
   amount enabled x.benefit6426or6427Cents,
   say ok "Determine the qualifying fuel.",
   say bio "Plant or animal long-chain fatty acid monoalkyl esters.",
   say (bio && x.epaRegistered) "EPA registration.",
   say (bio && x.applicableASTM) "Meets ASTM D6751.",
   say (!x.excludes40And40B) "Exclude liquid eligible under §40 or §40B.",
   say (bio && agriDiesel x) "Derived solely from virgin oils or animal fats.",
   say (blended && diverted) "Mixture diversion.",
   count blended d.gallons,
   say (blended && diverted) "Tax the person responsible.",
   count (blended && d.separated) d.gallons,
   count (blended && !d.separated && d.nonfuel) d.gallons,
   amount (blended && diverted) tax,
   say (retailed && diverted) "Retail diversion.",
   count retailed d.gallons,
   count (retailed && diverted) d.gallons,
   amount (retailed && diverted) tax,
   say (farmer && diverted) "Small producer diversion.",
   count farmer d.gallons,
   count (farmer && diverted) d.gallons,
   [clause (farmer && diverted) False (.cents tax),
    requireReview (farmer && diverted && d.rateClaimedCents != 10)
      "Section 40A(d)(3) specifies ten cents. Form 8864 instructs recapture at the claimed rate. Resolve before Form 720."],
   say (credited && diverted) "Excise collection and penalties apply. Report the diversion on Form 720.",
   say ok "Apply §52(d) estate and trust allocation rules.",
   [money (!x.producedHere && !x.toBeUsedHere) 0,note ok "United States includes possessions."],
   say ok "Apply annual capacity and production caps.",
   [countWhen small (capacityGroup x),money (ok && !small) 0],
   say ok "Aggregate §267(f) controlled groups and §52(b) common control with a more-than-half interest test.",
   count (ok && x.owner.isSome) (volumeBefore x),
   say ok "Allocate a shared facility among the interest holders.",
   say ok "Apply Treasury anti-avoidance regulations.",
   say small "No direct or indirect credit above the capacity limit.",
   count enabled g,
   [money (valid && elected) assigned,requireReview (coop && !valid) "Reconcile the patron allocation and effective notice."],
   say elected "Timely, irrevocable election and written patron designation mailed within the payment period.",
   [money valid (allowable-assigned)],
   [clause (valid && elected) False (.date (assignmentDate p))],
   say reduced "Apply prior-year reduction first to the amount retained by the cooperative.",
   [money reduced p.priorReduction],
   [money reduced p.priorRetained],
   [money reduced (p.priorReduction-p.priorRetained),note reduced "Increase tax outside credit limits."],
   say renewable "Renewable diesel coordination.",
   say renewable "Generally treated like biodiesel.",
   [money renewable 0,note renewable "Excluded from small agri-biodiesel credit."],
   say renewable "Biomass liquid fuel.",
   say (renewable && x.epaRegistered) "EPA registration.",
   say (renewable && x.applicableASTM) "ASTM D975, D396 or approved equivalent.",
   say renewable "Exclude §40 liquids and coproduction with nonbiomass feedstock.",
   [note true "Mixture and pure fuel sales or uses end December 31, 2024. Small producer sales or uses end December 31, 2026."]]

end TaxLaw.BusinessCreditsLaw
