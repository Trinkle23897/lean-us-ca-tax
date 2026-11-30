import TaxLaw.RetainedAssetValues
namespace TaxLaw.IncomeDeductionsLaw
open Succession CodeConstructionLaw Lean
open California (Date)

/-- The relevant power is the pre-release general power when the
    former donee invokes the statutory partial-release rule. -/
structure PowersHeld where
  created : Date
  testatorSigned : Option Date
  diedWithoutRepublicationAfterCutoff : Option Date
  reducedToNongeneralByPartialRelease : Option Date
  unableToReleaseOct1942Until : Option Date
  inFavorOfHolderEstateOrCreditors : Bool
  hemsStandard : Bool
  jointOnly : Bool
  needsCreator : Bool
  needsSubstantialAdverseParty : Bool
  needsPartyWithSuccessorPowerForSelf : Bool
  jointAppointeesIncludingHolder : Nat
  act : Act
  atAct : Nat
  atDeath : Nat
  equivalent2035to2038 : Bool
  localPowerCanRestartVestingPeriod : Bool
  lifetimeEquivalent2035to2037 : Bool
  qualifyingConsideration : Nat
  deriving Repr, ToJson, FromJson

def specialWill (x : PowersHeld) :=
  x.testatorSigned.any (fun s => s.stamp ≤ 19421021 &&
    x.diedWithoutRepublicationAfterCutoff.any (fun d => s.stamp ≤ d.stamp && d.stamp < 19490701))
def earlyNarrowing (x : PowersHeld) :=
  x.reducedToNongeneralByPartialRelease.any (fun d => d.stamp < 19511101)
def disabledNarrowing (x : PowersHeld) :=
  x.unableToReleaseOct1942Until.any (fun untilDate =>
    x.reducedToNongeneralByPartialRelease.any (fun d => d.stamp ≤ (later untilDate 6).stamp))
def outlinePower (x : PowersHeld) : Appointment :=
  let old := x.created.stamp ≤ 19421021 || specialWill x
  let adverse := x.needsCreator || x.needsSubstantialAdverseParty || x.needsPartyWithSuccessorPowerForSelf
  let power : Power := ⟨old,x.inFavorOfHolderEstateOrCreditors,x.hemsStandard,x.jointOnly,adverse,
                         x.jointAppointeesIncludingHolder,earlyNarrowing x || disabledNarrowing x⟩
  ⟨power,x.act,x.atAct,x.atDeath,x.equivalent2035to2038,x.localPowerCanRestartVestingPeriod,
    x.lifetimeEquivalent2035to2037⟩
def consistentPower (x : PowersHeld) :=
  x.created.valid && x.testatorSigned.all Date.valid && x.diedWithoutRepublicationAfterCutoff.all Date.valid &&
  x.reducedToNongeneralByPartialRelease.all (fun d => d.valid && x.created.stamp ≤ d.stamp) &&
  x.unableToReleaseOct1942Until.all (fun d => d.valid && d.stamp ≥ 19421021) &&
    (!x.jointOnly || x.jointAppointeesIncludingHolder ≥ 1)
def exercisedByWill : Act → Bool | .exercisedByWill => true | _ => false
def lifetimePower : Act → Bool | .exercisedLiving => true | _ => false
def lapsingValue : Act → Option Nat | .lapsed value => some value | _ => none

def definitionOfPower (x : PowersHeld) (value : Nat) : List EstimateLine :=
  let p := (outlinePower x).authority
  let ok := consistentPower x
  let before := p.oldOct1942OrQualifyingWill
  let joint := ok && p.jointOnly
  [taxLine (ok && generalPower p) "General power.",
   taxLine (ok && p.limitedToAscertainableHEMS) "Exclude power limited by ascertainable HEMS standard.",
   taxLine (joint && before) "Exclude old joint power.",
   taxLine (joint && !before) "Apply post-cutoff joint exercise rules.",
   taxLine (joint && !before && x.needsCreator) "Exclude joint exercise with creator.",
   taxLine (joint && !before && (x.needsSubstantialAdverseParty || x.needsPartyWithSuccessorPowerForSelf))
     "Exclude joint exercise with actual or deemed adverse party.",
   shareLine (joint && generalPower p) value p.permittedJointBeneficiaryCount,
   numbers (joint && !before) x.jointAppointeesIncludingHolder]

def lapseRows (x : PowersHeld) : List EstimateLine :=
  let a := outlinePower x
  let lapse := lapsingValue a.act
  let test := consistentPower x && !a.authority.oldOct1942OrQualifyingWill && lapse.isSome
  [baseLine test (giftPower a),baseLine test 5000,shareLine test (lapse.getD 0) 20,
   taxLine (consistentPower x && specialWill x) "Apply pre-cutoff will rule."]

def deathAppointmentRows (x : PowersHeld) : List EstimateLine :=
  let a := outlinePower x
  let before := a.authority.oldOct1942OrQualifyingWill
  let ok := consistentPower x
  let defer := ok && !before && x.localPowerCanRestartVestingPeriod
  let byWill := exercisedByWill x.act
  let transfer := lifetimePower x.act && x.equivalent2035to2038
  let vestedLater := defer && (byWill || (lifetimePower x.act && x.lifetimeEquivalent2035to2037))
  let value := estatePower a
  [baseLine ok (value-x.qualifyingConsideration),baseLine (ok && before) value,
   baseLine (ok && before && byWill) value,baseLine (ok && before && transfer) value,
   taxLine (ok && before && (!(transfer || byWill) || a.authority.protectedOldPartialRelease))
      "Exclude nonexercise or protected release.",
   taxLine (ok && before && earlyNarrowing x) "Protected release before November 1951.",
   taxLine (ok && before && disabledNarrowing x) "Protected release by disability cutoff.",
   baseLine (ok && !before) value,baseLine vestedLater value,baseLine (defer && byWill) value,
   baseLine (vestedLater && !byWill) value,taxLine vestedLater "New postponing power created.",
   taxLine ok "Determine whether the power is general."] ++
   definitionOfPower x x.atDeath ++ lapseRows x

def giftAppointmentRows (x : PowersHeld) : List EstimateLine :=
  let a := outlinePower x
  let old := a.authority.oldOct1942OrQualifyingWill
  let ok := consistentPower x
  let amount := giftPower a
  [baseLine (ok && old) amount,
   taxLine (ok && old && earlyNarrowing x) "Timely partial release.",
   taxLine (ok && old && disabledNarrowing x) "Protected disability release.",
   baseLine (ok && !old) amount] ++ definitionOfPower x x.atAct ++
   [baseLine (ok && !old && x.localPowerCanRestartVestingPeriod && lifetimePower x.act) amount] ++ lapseRows x

structure DisclaimedInterest where
  refusal : Refusal
  amount : Nat
  undividedPart : Bool
  rightIsAnAppointmentPower : Bool
  spouseTakes : Bool
  deriving Repr, ToJson, FromJson
def refusalRows (x : DisclaimedInterest) : List EstimateLine :=
  let d := x.refusal
  let ok := qualifiedRefusal d
  let pass := d.passesUndirectedToSpouseOrOther
  let last := lastRefusal d
  let timely := d.created.valid && d.turned21.valid && d.delivered.valid &&
    d.created.stamp ≤ d.delivered.stamp && d.delivered.stamp ≤ last.stamp && d.toSpecifiedRecipient
  let alternate := d.equivalentFullWrittenTransferToDefaultTaker
  [baseLine true (neverReceived (d,x.amount)),taxLine ok "Qualified disclaimer.",
   taxLine d.writtenNoQualificationIrrevocable "Unqualified and irrevocable writing.",
   quarterDate (d.created.valid && d.turned21.valid) last,
   quarterDate (d.created.stamp ≥ d.turned21.stamp) d.created,
   quarterDate (d.created.stamp < d.turned21.stamp) d.turned21,
   taxLine d.alreadyAcceptedAnything "Prior acceptance disqualifies.",
   taxLine pass "Interest passes without direction.",taxLine (pass && x.spouseTakes) "Decedent's spouse.",
   taxLine (pass && !x.spouseTakes) "Someone other than the disclaimant.",
   taxLine ok "Apply special rules to the disclaimed interest.",
   baseLine (ok && x.undividedPart) x.amount,taxLine x.rightIsAnAppointmentPower "Treat power as an interest.",
   taxLine alternate "Entire interest transferred in writing.",
   taxLine (alternate && timely && !d.alreadyAcceptedAnything) "Analogous receipt and nonacceptance tests.",
   taxLine alternate "Transfer to default taker.",baseLine (alternate && ok) x.amount]

def jointLapse : PowersHeld :=
  ⟨⟨2001,1,1⟩,none,none,none,none,true,false,true,false,false,false,2,.lapsed 400000,
    100000,200000,true,false,false,0⟩
def nineMonthsClaim : DisclaimedInterest :=
  ⟨⟨⟨2021,4,1⟩,⟨2025,2,7⟩,⟨2025,11,7⟩,true,false,true,true,true,false⟩,
    100000,true,false,false⟩
theorem fractional_lapse_and_acceptance :
    giftPower (outlinePower jointLapse) = 30000 ∧ estatePower (outlinePower jointLapse) = 60000 ∧
    giftPower (outlinePower {jointLapse with needsPartyWithSuccessorPowerForSelf := true}) = 0 ∧
    qualifiedRefusal nineMonthsClaim.refusal = true ∧
    qualifiedRefusal {nineMonthsClaim.refusal with delivered := ⟨2025,11,8⟩} = false := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
