import TaxLaw.StatutoryCases

namespace TaxLaw.ReviewedCalifornia
open StatutoryCheck
open GoodsLaw (Person Object Sense Place Occupation)
open CheckCorporate.DeathCredit (Mandate)

/-- For the Part 1 definitions, a negative answer denotes failure of
    this section's criterion. RTC §§5, 19, 6002 and specific provisions
    govern the use of that definition in a particular context. -/
private theorem answer_of (b : Bool) (p : Prop) [Decidable p] (h : b = true ↔ p) :
    Outcome.ordinary b = .ordinary (decide p) := by
  cases b <;> simp_all

/-- Each named capacity suffices by itself. The final clause concerns
    another group or combination acting as a unit. -/
private abbrev listed (x : Person) : Prop :=
  x ∈ [Person.individual,.firm,.partnership,.venture,.llc,.association,.socialClub,.fraternal,
       .corporation,.estate,.trust,.businessTrust,.receiver,.creditorsAssignee,.trustee,
       .bankruptcyTrustee,.syndicate,.unitedStates,.state,.county,.cityAndCounty,
       .municipality,.district,.otherStateSubdivision] ∨ x = .residual true

private theorem capacities (x : Person) : GoodsLaw.recognized x = true ↔ listed x := by
  cases x <;> simp [GoodsLaw.recognized,listed]

def predict6005 (p : Person) : Bool := decide (listed p)

theorem reviewed6005 (p : Person) :
    StatutoryCases.«CA:6005@RTC6005.1994120046».rule.run p = .ordinary (predict6005 p) :=
  answer_of _ _ (capacities p)

/-- Gain, benefit or advantage, direct or indirect, is the object of the
    activity. Profit actually realized and completed sales are immaterial. -/
def predict6013 (x : Occupation) : Bool :=
  decide (x.directOrIndirectGainBenefitAdvantage ∧ listed x.actor ∧ x.engagedInOrCausedByActor)

theorem reviewed6013 (x : Occupation) :
    StatutoryCases.«CA:6013@RTC6013.194136».rule.run x = .ordinary (predict6013 x) := by
  apply answer_of (GoodsLaw.business x)
  simp only [GoodsLaw.business,Bool.and_eq_true,capacities]
  grind

/-- This is the basic definition before January 1, 2027. Perceptibility
    is a capacity. Sections 6016.3 and 6016.5 address particular property. -/
def predict6016 (g : Object) : Bool :=
  decide (g.personalProperty ∧ (Sense.seen ∈ g.perceptible ∨ .weighed ∈ g.perceptible ∨
    .measured ∈ g.perceptible ∨ .felt ∈ g.perceptible ∨ .touched ∈ g.perceptible ∨
    .perceivedOtherwise ∈ g.perceptible))

theorem reviewed6016 (g : Object) :
    StatutoryCases.«CA:6016@RTC6016.194136».rule.run g = .ordinary (predict6016 g) := by
  apply answer_of (GoodsLaw.tangible g)
  cases h : g.perceptible with
  | nil => simp [GoodsLaw.tangible,h]
  | cons s ss => cases s <;> simp [GoodsLaw.tangible,h]

def predict6017 (p : Place) : Bool := decide (p.insideExteriorLimits = true)

theorem reviewed6017 (p : Place) :
    StatutoryCases.«CA:6017@RTC6017.194136».rule.run p = .ordinary (predict6017 p) :=
  answer_of p.insideExteriorLimits _ Iff.rfl

theorem federal_land_uses_same_boundary (inside : Bool) :
    StatutoryCases.«CA:6017@RTC6017.194136».rule.run ⟨inside,true⟩ =
    StatutoryCases.«CA:6017@RTC6017.194136».rule.run ⟨inside,false⟩ := rfl

/-- Under RTC §16, "shall" directs the Legislature to provide for both
    functions. This is the Proposition 6 section. -/
def predict13303 (_ : Unit) : Mandate :=
  { enactment := 13302, legislatureMustProvideForCollection := true,
    legislatureMustProvideForAdministration := true }

theorem reviewed13303 (u : Unit) :
    StatutoryCases.«CA:13303@RTC13303.1982».rule.run u = .ordinary (predict13303 u) := rfl

end TaxLaw.ReviewedCalifornia
