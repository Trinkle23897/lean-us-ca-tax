import TaxLaw.CheckCorporateDeathAllocation
import TaxLaw.LegacyFiling

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace StateGST
open DeathCredit (Money known)

inductive Means where
  | grant | gift | trust | will | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Origin where
  formOfOriginalTransferOfRealOrPersonalProperty : Means
  residentHereOnOriginalTransfer : Bool
  transferredRealOrPersonalPropertyHere : Bool
  federalClassification : Option GST.Event
  wouldBeExcludedUnder2503e : Bool
  previouslyTaxed : Bool
  earlierGeneration : Int
  thisGeneration : Int
  wouldAvoidGST : Bool
  amountOfChapter13TaxCents : Nat
  otherChapter13TaxFromSameOriginalTransferCents : Nat
  deriving Repr, ToJson, FromJson

def event (o : Origin) := GST.determined
  ⟨o.federalClassification,o.wouldBeExcludedUnder2503e,o.previouslyTaxed,
      o.earlierGeneration,o.thisGeneration,o.wouldAvoidGST⟩

def Subject (o : Origin) (v : GST.Event) :=
  o.federalClassification = some v ∧ ¬o.wouldBeExcludedUnder2503e ∧
    (¬o.previouslyTaxed ∨ o.earlierGeneration < o.thisGeneration ∨ o.wouldAvoidGST)

theorem after_federal_exceptions (o : Origin) (v : GST.Event) : event o = some v ↔ Subject o v := by
  simp [event,GST.determined,GST.exception,Subject]
  grind

def recognizes (o : Origin) := o.formOfOriginalTransferOfRealOrPersonalProperty != .other

structure Definitions where
  transferConnectedUnder16702 : Bool
  originalTransferorUnder16703 : Bool
  federalChapter13TaxCents : Nat
  deriving Repr, ToJson, DecidableEq

def coverage (o : Origin) : Definitions :=
  let fed := (event o).isSome
  let charge := if fed then o.amountOfChapter13TaxCents else 0
  let originator := recognizes o && 0 < charge + o.otherChapter13TaxFromSameOriginalTransferCents
  ⟨fed && ((originator && o.residentHereOnOriginalTransfer) || o.transferredRealOrPersonalPropertyHere),
    originator,charge⟩

def Classification (o : Origin) (v : Definitions) :=
  (v.originalTransferorUnder16703 ↔
    o.formOfOriginalTransferOfRealOrPersonalProperty ∈ [Means.grant,.gift,.trust,.will] ∧
     (0 < v.federalChapter13TaxCents ∨ 0 < o.otherChapter13TaxFromSameOriginalTransferCents)) ∧
  (((∃ t, Subject o t) ∧
     (v.transferConnectedUnder16702 ↔ o.transferredRealOrPersonalPropertyHere ∨
        (o.residentHereOnOriginalTransfer ∧ v.originalTransferorUnder16703)) ∧
     v.federalChapter13TaxCents = o.amountOfChapter13TaxCents) ∨
   (¬(∃ t, Subject o t) ∧ ¬v.transferConnectedUnder16702 ∧ v.federalChapter13TaxCents = 0))

theorem source_and_nexus (o : Origin) (v : Definitions) :
    some (coverage o) = some v ↔ Classification o v := by
  have mode : recognizes o ↔ o.formOfOriginalTransferOfRealOrPersonalProperty ∈
      [Means.grant,.gift,.trust,.will] := by
    cases h : o.formOfOriginalTransferOfRealOrPersonalProperty <;> simp [recognizes,h]
  cases v
  simp only [coverage,Classification,←mode,←after_federal_exceptions]
  cases event o <;> simp <;> grind

def fromTrust : Origin := ⟨.trust,true,false,some .termination,false,false,0,2,false,2000000,0⟩
def definitions := established "" source_and_nexus fromTrust

theorem allocated_exemption_and_other_events :
    let exempt := {fromTrust with amountOfChapter13TaxCents := 0}
    coverage exempt = ⟨false,false,0⟩ ∧
    coverage {exempt with otherChapter13TaxFromSameOriginalTransferCents := 1} = ⟨true,true,0⟩ := by
  decide +kernel

inductive Situs where
  | realInAnotherState | personalWithBusinessSitusInAnotherState | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Lot where
  situs : Situs
  taxRequiredAndCreditReceivedForOtherState : Bool
  valueCents : Nat
  deriving Repr, ToJson, FromJson

structure Recovery where
  stateGSTPaymentsOnIncludedPropertyRecognizedFor2604Cents : Nat
  entireTransferAtFederalGrossValues : List Lot
  deriving Repr, ToJson, FromJson

def removeLot (a : Lot) :=
  a.situs != .other && a.taxRequiredAndCreditReceivedForOtherState

def outOfState (a : Lot) :=
  if a.taxRequiredAndCreditReceivedForOtherState ∧
    (a.situs = .realInAnotherState ∨ a.situs = .personalWithBusinessSitusInAnotherState) then a.valueCents else 0

theorem in_and_out (xs : List Lot) :
    ((xs.filter (!removeLot ·)).map Lot.valueCents).sum + (xs.map outOfState).sum =
      (xs.map Lot.valueCents).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    have line : outOfState a = if removeLot a then a.valueCents else 0 := by
      cases s : a.situs <;> simp [removeLot,outOfState,s]
    rw [line]
    cases removeLot a <;> simp <;> omega

def pickup (fed : Nat) (r : Recovery) : Option Money :=
  let full := (r.entireTransferAtFederalGrossValues.map Lot.valueCents).sum
  let retained := ((r.entireTransferAtFederalGrossValues.filter (!removeLot ·)).map Lot.valueCents).sum
  let credit := min fed (20*r.stateGSTPaymentsOnIncludedPropertyRecognizedFor2604Cents)
  if full == 0 then none else some ⟨credit*retained,20*full⟩

def Apportioned (fed : Nat) (r : Recovery) (v : Money) :=
  let gross := (r.entireTransferAtFederalGrossValues.map Lot.valueCents).sum
  let credit := min (20*r.stateGSTPaymentsOnIncludedPropertyRecognizedFor2604Cents) fed
  0 < gross ∧ v.denominator = 20*gross ∧
    v.numeratorCents + credit*(r.entireTransferAtFederalGrossValues.map outOfState).sum = credit*gross

theorem subtraction_by_situs (fed : Nat) (r : Recovery) (v : Money) :
    pickup fed r = some v ↔ Apportioned fed r v := by
  have h := in_and_out r.entireTransferAtFederalGrossValues
  have amounts (c : Nat) :
      c*((r.entireTransferAtFederalGrossValues.filter (!removeLot ·)).map Lot.valueCents).sum +
      c*(r.entireTransferAtFederalGrossValues.map outOfState).sum =
      c*(r.entireTransferAtFederalGrossValues.map Lot.valueCents).sum := by rw [←Nat.mul_add,h]
  have sum := amounts (min fed (20*r.stateGSTPaymentsOnIncludedPropertyRecognizedFor2604Cents))
  cases v
  simp only [pickup,Apportioned,Nat.min_comm (20*_) fed]
  simp
  omega

structure Transfer where
  onDay : California.Date
  origin : Origin
  atAndCausedByDeath : Bool
  federalCreditAndValues : Option Recovery
  deriving Repr, ToJson, FromJson

def canCredit (x : Transfer) :=
  (coverage x.origin).transferConnectedUnder16702 && x.onDay.year < 2005 &&
   x.atAndCausedByDeath && (event x.origin).any (fun e => !GST.isDirect e) &&
   x.origin.amountOfChapter13TaxCents > 0

def Possible (x : Transfer) :=
  (∃ v, Classification x.origin v ∧ v.transferConnectedUnder16702) ∧
  x.onDay.year ≤ 2004 ∧ (Subject x.origin .distribution ∨ Subject x.origin .termination) ∧
  x.atAndCausedByDeath ∧ 0 < x.origin.amountOfChapter13TaxCents

theorem historical_death_transfers (x : Transfer) : canCredit x ↔ Possible x := by
  simp only [canCredit,Possible,←source_and_nexus,←after_federal_exceptions]
  cases event x.origin with
  | none => simp
  | some t => cases t <;> simp [GST.isDirect] <;> grind

inductive Assessment where
  | priorLaw
  | zero
  | payable (amount : Money)
  deriving Repr, ToJson, DecidableEq

def tax (x : Transfer) : Option Assessment :=
  if !known x.onDay then none else if x.onDay.stamp < 19870925 then some .priorLaw
  else if !canCredit x then some .zero
  else (x.federalCreditAndValues.bind (pickup x.origin.amountOfChapter13TaxCents)).map .payable

def Assessed (x : Transfer) : Assessment → Prop
  | .priorLaw => known x.onDay ∧ x.onDay.stamp ≤ 19870924
  | .zero => known x.onDay ∧ 19870925 ≤ x.onDay.stamp ∧ ¬Possible x
  | .payable a => known x.onDay ∧ 19870925 ≤ x.onDay.stamp ∧ Possible x ∧
      ∃ r, x.federalCreditAndValues = some r ∧ Apportioned x.origin.amountOfChapter13TaxCents r a

theorem sunset_and_state_allocation (x : Transfer) (v : Assessment) : tax x = some v ↔ Assessed x v := by
  cases v <;> simp only [tax,Assessed,←historical_death_transfers,←subtraction_by_situs]
  all_goals
    cases x.federalCreditAndValues with
    | none => simp <;> grind
    | some r =>
      cases h : pickup x.origin.amountOfChapter13TaxCents r <;> simp [h] <;> grind

def exampleTransfer : Transfer := ⟨⟨2004,12,31⟩,fromTrust,true,
  some ⟨150000,[⟨.other,false,3000000⟩,⟨.realInAnotherState,true,1000000⟩]⟩⟩
def stateTax := established "核实转移日、当年联邦认可的已付州税和各地财产总值"
    sunset_and_state_allocation exampleTransfer

theorem five_percent_reduced_and_terminated :
    tax exampleTransfer = some (.payable ⟨75000*80000000,80000000⟩) ∧
    tax {exampleTransfer with onDay := ⟨2005,1,1⟩, federalCreditAndValues := none} = some .zero ∧
    tax {exampleTransfer with origin.federalClassification := some .directTrust} = some .zero := by
  decide +kernel

end StateGST
end TaxLaw.CheckCorporate
