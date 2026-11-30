import TaxLaw.ForeignDividendPortions

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def usPortionRows (x : DistributionAbroad) : List Finding :=
  let ok := valid245 x
  let special := x.fsc != .noFSC
  let gross := x.screen.grossDividend
  let treaty := separateTreaty x
  let ordinary := ok && otherwiseUS x && !treaty
  let full := ok && !special && allECI x x.paidFrom
  let fsc := special && ok && x.domesticRecipient
  let num := us245EP x
  let ys := post1986 x
  let den := totalPools ys
  let n := nominal245 x
  let reclassified := fsc && (x.fsc == .nonexempt923a2 || x.fsc == .exemptOnlyBy923a4)
  let trigger := ok && otherwiseUS x && num > 0 && gross > 0
  -- (a) Separate the source fraction from the nominal deduction.
  [[clause (ok ∧ otherwiseUS x) treaty (.dollars n),
    clause (¬ok) False (.review "Check qualifying years, earnings pools, §§246 and 246A, elections and FSC category.")],
   instructionIf (ok && qualified245 x) "Own at least ten percent by both vote and value in a non-PFIC.",
   shareIf ordinary (gross*num) den, amountIf ordinary num, amountIf ordinary den,
   amountIf ordinary den, [clause ordinary False (.date x.currentForeignYearEnds)],
   instructionIf ordinary "Use year-end E&P before current distributions.",
   amountIf ordinary num, amountIf ordinary ((ys.map EarningsPool.taxableECI).sum),
   amountIf ordinary ((ys.map (upstreamEP false)).sum),
   [clause (ordinary ∧ x.firstQualifyingYear.stamp > 19861231) False (.date x.firstQualifyingYear)],
   amountIf ordinary (totalPools (x.pools.filter (allECI x))),
   instructionIf (ordinary && num > 0) "Deny §901 credits associated with the U.S. portion.",
   shareIf ordinary (gross*num) den,
   instructionIf (ok && treaty) "Treat separately under the treaty election.",
   shareIf trigger (gross*num) den,
   instructionIf (trigger && x.foreignUnderTreaty) "The treaty assigns this portion foreign source.",
   instructionIf (trigger && x.treatyBenefitsChosen) "Treaty benefits elected.",
   instructionIf (ok && treaty) "Set aside §245(a) for this dividend and apply §§904(a)–(c), 907 and 960 separately to this portion.",
   instructionIf (ok && x.sale1248) "Exclude §1248 deemed dividends from §245(a).",
   amountIf ordinary ((ys.map (upstreamEP true)).sum-(ys.map (upstreamEP false)).sum),
   -- (b) All-ECI earnings distributed to the domestic sole owner.
   amountIf full n,
   [clause full False (.date x.paidFrom.starts)],
   instructionIf (ok && x.paidFrom.whollyOwnedThroughout) "Wholly owned for the earnings year.",
   instructionIf (ok && x.paidFrom.allGrossEffectivelyConnected) "All gross income effectively connected for that year.",
   instructionIf (ok && (x.legacy1562AtReceipt || x.paidFrom.legacy1562)) "§1562 election bars §245(b).",
   instructionIf x.legacy1562AtReceipt "Election for the receipt year.",
   instructionIf x.paidFrom.legacy1562 "Election for the foreign earnings year.",
   -- (c) Legacy FSC categories.
   amountIf fsc n, amountIf (fsc && x.fsc == .exemptTrade) n,
   amountIf (fsc && x.fsc == .taxableOtherECI) n,
   amountIf reclassified 0, amountIf (fsc && x.fsc == .nonexempt923a2) 0,
   amountIf (fsc && x.fsc == .exemptOnlyBy923a4) 0,
   instructionIf special "Neither §245(a) nor §245(b) applies to this FSC tranche.",
   instructionIf special "Use legacy FSC, trade and ECI definitions.",
   instructionIf special "Classify foreign trade income under former §923.",
   instructionIf (special && x.fsc == .taxableOtherECI) "Taxable ECI outside foreign trade income.",
   instructionIf special "Former §922 determines FSC status.",
   instructionIf special "Use §§922, 923 and 927 as in force before the 2000 repeal."]

def overseasPortionRows (x : DistributionAbroad) : List Finding :=
  let ok := valid245A x
  let specified := ok && specified245A x
  let n := nominal245A x
  let h := hybridAmount x
  let direct := x.domesticRecipient && specified
  let tier := x.recipientAlsoCFCOfUSCorporateOwner && h > 0 && specified
  let disallowed := (direct && (n > 0 || h > 0)) || tier
  let num := outsideEP x
  let den := totalPools x.pools
  [[clause direct (x.deemed1291d2B) (.dollars n),
    clause (¬ok) False (.review "Check §§964 and 986, status days, hybrid accounts and regulatory limits.")],
   instructionIf ok "Test specified-foreign-corporation status.",
   instructionIf specified "A domestic corporate U.S. shareholder holds a qualifying interest.",
   instructionIf (ok && x.pfic && !x.cfc) "Exclude a PFIC that is not a CFC.",
   instructionIf specified "Determine undistributed earnings under §§964 and 986.",
   shareIf specified (x.screen.grossDividend*num) den,
   amountIf specified num, amountIf specified den, amountIf specified den,
   [clause specified False (.date x.currentForeignYearEnds)],
   instructionIf specified "Compute E&P at the foreign year-end before current-year distributions.",
   amountIf specified num, amountIf specified ((x.pools.map EarningsPool.taxableECI).sum),
   amountIf specified ((x.pools.map (upstreamEP true)).sum),
   instructionIf disallowed "Deny associated §901 credit.",
   instructionIf disallowed "Deny deduction for those taxes even without a foreign tax credit election.",
   amountIf (direct && h > 0) h,
   instructionIf tier "Tiered CFCs have a common domestic corporate U.S. shareholder.",
   amountIf tier h, amountIf tier (tieredShare x),
   instructionIf ((direct && h > 0) || tier) "Apply credit and deduction prohibitions to hybrid receipt or inclusion.",
   amountIf (specified && x.cfc) h, amountIf specified (preliminary245A x),
   amountIf (specified && x.cfc) x.hybridAccountsAllocated,
   instructionIf x.deemed1291d2B "Exclude the specified §1291 deemed dividend.",
   [clause True False (.instruction "Apply Treasury guidance including partnership ownership."),
    clause ok False (.dollars x.otherwiseBarredByRegulation)]]

inductive DividendReceived where
  | source245 (item : DistributionAbroad)
  | abroad245a (item : DistributionAbroad)
  | allowed246 (item : Screening)
  | funded246a (item : Portfolio)
  deriving Repr, FromJson, ToJson
def receivedPlan : DividendReceived → Plan Effect
  | .source245 x => ⟨"US:245",usPortionRows x⟩
  | .abroad245a x => ⟨"US:245A",overseasPortionRows x⟩
  | .allowed246 x => ⟨"US:246",screenRows x⟩
  | .funded246a x => ⟨"US:246A",portfolioRows x⟩
abbrev corporateDRDRule := readPlan receivedPlan
theorem corporateDRD_cases (k : String) (q : DividendReceived) (v : Judgments Effect) :
    resolve (corporateDRDRule k) q = some v ↔ permits (corporateDRDRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
