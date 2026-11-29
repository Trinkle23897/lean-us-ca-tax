import TaxLaw.InsolvencyFiling
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
def stampDesign : Article "US:6801" :=
  ⟨onFacts (fun (_applicableStampTax : Nat) =>
    "Secretary may set and change stamp designs and must prepare and distribute necessary supplies and directions.")⟩
inductive Recipient where
  | postmasterGeneral | designatedDepositary | other
  deriving DecidableEq
def freeAdvance : Article "US:6802" :=
  ⟨direct (fun t : Recipient => t != .other) (fun t => ("Furnish for sale without prepayment",t==.postmasterGeneral))⟩
def security : Article "US:6803" :=
  ⟨direct (fun t : Recipient => t==.designatedDepositary)
   (fun _ => "May require sufficient bond for unsold returns on demand and monthly payment for sold or missing items.")⟩
def handling : Article "US:6804" :=
  ⟨direct (fun overridingProvision : Bool => !overridingProvision)
    (fun _ => "Handle, cancel and destroy stamps as regulated.")⟩
structure UnusedStamp where
  purchasedFromGovernment : Date
  claimFiled : Date
  recognizedCondition : Bool
  satisfactoryEvidence : Bool
  value : Nat
  originalDiscount : Nat
def mayRedeem (x : UnusedStamp) :=
  x.recognizedCondition && x.satisfactoryEvidence && withinMonths x.purchasedFromGovernment 36 x.claimFiled
def redeem : Article "US:6805" :=
  ⟨direct mayRedeem (fun x => ("May replace or refund subject to regulations",x.value-x.originalDiscount))⟩
def displayStamps : Article "US:6806" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_specialTaxByBusinessOrEmployment,_ch35Bor36BorSubtitleE) => "Conspicuous display where doing business.")⟩
def officerMarks : Article "US:6807" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && !q.2.2)
    (fun (_saleUnderProcess,_requiredMarkAbsent,_exception5688) => "Selling officer responsible at sale.")⟩
def stampIssuance : Article "US:6808" :=
  ⟨onFacts (fun k : Fin 3 => [51,53,52][k.val]?)⟩
def couponsLicense : Article "US:7001" :=
  ⟨direct (fun q : Bool × Bool × Bool => (q.1 || q.2.1) && q.2.2)
    (fun (_business,_profit,_collectsForeignInterestOrDividendsViaSpecifiedInstruments) =>
      ("Obtain license from Secretary, subject to regulations.",7231))⟩
def registration : Article "US:7011" :=
  ⟨onFacts (fun q : Bool × Bool => let (specialTaxBusiness,exempt4905) := q
    specialTaxBusiness || exempt4905)⟩
def registerReferences : Article "US:7012" :=
  ⟨onFacts (fun n : Fin 6 => [[5802,5841,5861],[4412],[4101],[5124],[7272],[7262]][n.val]?)⟩
def depositOption : Article "US:7101" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
    (fun (_requiresSecurity,_bond7485) => "Regulated form and surety, or qualifying US securities under 31 USC 9303.")⟩
def combine (satisfiesEach : List Bool) := satisfiesEach.length≥2 && satisfiesEach.all id
def singleBond : Article "US:7102" := ⟨onFacts combine⟩
theorem every_requirement (parts : List Bool) (yes : combine parts) (b : Bool) (h : b ∈ parts) :
    b = true := by
  simp only [combine,Bool.and_eq_true,List.all_eq_true] at yes
  exact yes.2 b h
def bondsList : Article "US:7103" :=
  ⟨onFacts (fun k : Fin 11 =>
    ["6165","6863","7485","6672(b)","6165","6325(a)(2)","7324(3)","6336","7325(3)","905(c)","Subtitle E"][k.val]?)⟩
end TaxLaw.Disputes
