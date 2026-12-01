import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.SeparateMortgagePool
import TaxLaw.ServiceOrLease
import TaxLaw.BargainingAndMembership

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- The two state Parts borrow the same federal definitions but
    the referring Part matters for both kinds of basis and nonrecognition. -/
def stateBasis (part : Conform.System) (kind : DefinitionLaw.Origin) :=
  established "计税基础所依法制、原持有人和换出资产" (DefinitionLaw.definition_of_basis part kind)
    ⟨part,true,false⟩

def stateDisposition (part : Conform.System) :=
  established "完成处置并依该编至少部分不确认" (DefinitionLaw.gain_or_loss_in_part part)
    ⟨true,[part]⟩

structure FMVFloor where
  minimumEnforcedCents : Nat
  deriving Repr, ToJson, DecidableEq

def marketMinimum (x : DefinitionLaw.PropertyValue) :=
  assess x.determiningActualOrDeemedGainOrLoss (x.market < x.aggregateNonrecourseIndebtednessOnProperty)
    (FMVFloor.mk (Conform.nonrecourseValue x.market x.aggregateNonrecourseIndebtednessOnProperty))

def FMVDeemed (x : DefinitionLaw.PropertyValue) :=
  Determination x.determiningActualOrDeemedGainOrLoss (x.market < x.aggregateNonrecourseIndebtednessOnProperty)
   (fun v : FMVFloor =>
      x.market ≤ v.minimumEnforcedCents ∧ x.aggregateNonrecourseIndebtednessOnProperty ≤ v.minimumEnforcedCents ∧
      (x.market = v.minimumEnforcedCents ∨ x.aggregateNonrecourseIndebtednessOnProperty = v.minimumEnforcedCents))

theorem fair_market_floor (x : DefinitionLaw.PropertyValue) (y : Outcome FMVFloor) :
    marketMinimum x = y ↔ FMVDeemed x y := by
  apply determines Iff.rfl (by simp)
  rintro ⟨f⟩
  simp [Conform.nonrecourseValue]
  omega

def propertyFMV := rule FMVDeemed marketMinimum fair_market_floor ⟨true,3000000,4000000⟩

def laborStatus := established "确定适用的劳动法测试及例外、具体雇佣事实或外部裁断"
  DefinitionLaw.inclusion_or_labor DefinitionLaw.serves

def bargain := established "核对每个代表组织的总人数和员工兼雇主业主、高管的人数"
  DefinitionLaw.all_representatives ⟨true,true,2,[(4,8),(0,12)]⟩

def serviceLease := established "核实低收入住房事实或主管机关对合同全部相关因素的权衡"
  DefinitionLaw.decision_by_priority (DefinitionLaw.works false)

def buildingAndLoans := established "核实监管、业务和期间资产组成"
  DefinitionLaw.whole_asset_threshold (DefinitionLaw.oneLender 95000)

def carAgreement := established "核实所有用途与拟议经营用途的同单位比例"
  DefinitionLaw.lessee_and_property DefinitionLaw.leaseEx

def debtSecuritization := established "核实资产、到期日类别、债务关联和主管机关规则"
  DefinitionLaw.loan_exclusion_even_for_portion (DefinitionLaw.securitiesEx 94999)

def denomination (part : DefinitionLaw.UnitOfLaw) (x : DefinitionLaw.Association) :=
  assess x.otherwiseChurchConventionOrAssociation
    (x.individualsMayVote || x.membershipIncludesIndividualsAlongsideChurches) part

def StillQualifies (part : DefinitionLaw.UnitOfLaw) (x : DefinitionLaw.Association) :=
  Determination x.otherwiseChurchConventionOrAssociation
    (x.membershipIncludesIndividualsAlongsideChurches ∨ x.individualsMayVote)
    (fun recognizedFor => recognizedFor = part)

theorem mixed_membership (part : DefinitionLaw.UnitOfLaw) (x : DefinitionLaw.Association)
    (y : Outcome DefinitionLaw.UnitOfLaw) : denomination part x = y ↔ StillQualifies part x y :=
  determines Iff.rfl (by simp [or_comm]) (fun _ => eq_comm) y

def stateChurch (part : DefinitionLaw.UnitOfLaw) :=
  rule (StillQualifies part) (denomination part) (mixed_membership part) ⟨true,true,false⟩

def perquisite (x : DefinitionLaw.CharityPayment) : Outcome (Nat × Nat) :=
  match DefinitionLaw.unreceived x with
  | none => .outside
  | some v => .special v

def FederalOfficialPayment (x : DefinitionLaw.CharityPayment) (y : Outcome (Nat × Nat)) :=
  Determination (x.paidInsteadOnBehalfTo170cDonee ∧ x.office ≠ .privateCitizen ∧ x.payableButForApplicable13143b)
      True (fun v => v.1 + v.2 = 0) y

theorem receipt_and_deduction (x : DefinitionLaw.CharityPayment) (y : Outcome (Nat × Nat)) :
    perquisite x = y ↔ FederalOfficialPayment x y := by
  cases y <;> simp [perquisite,DefinitionLaw.unreceived,FederalOfficialPayment,Determination] <;> grind

def stateCharityPayment := rule FederalOfficialPayment perquisite receipt_and_deduction
  ⟨.legislativeSenatorRepresentativeDelegateOrResidentCommissioner,true,true,115000⟩

theorem opposite_state_parts :
    let x : DefinitionLaw.Basis := ⟨.part11,true,false⟩
    DefinitionLaw.incidence .part11 .substituted x ∧
    ¬DefinitionLaw.incidence .part10 .substituted x ∧
    ¬DefinitionLaw.incidence .part11 .exchanged x := by decide +kernel
end TaxLaw.CheckCorporate
