import TaxLaw.CollectionBeforePayment
namespace TaxLaw.CompanyGroupLaw
open Lean
open CompanyLife (Dormant mayAbate abatedTax abatedAll recaptureDoubled)
deriving instance Repr,ToJson,FromJson for Dormant

inductive DormantCharge where
    | tax17941or23153 | associatedOrPenalty19141
    | fee17942income23501or23731AndCharges | other
    deriving Repr,ToJson,FromJson,DecidableEq

structure DebtLine where
   kind : DormantCharge
   unpaid : Nat
   fromStateOrFederalAuditPendingOrFinal : Bool
   deriving Repr,ToJson,FromJson

def remittable (k : DormantCharge) (x : DebtLine) :=
   if !x.fromStateOrFederalAuditPendingOrFinal && x.kind==k then x.unpaid else 0

theorem no_income_or_audit_abatement (x : DebtLine)
   (h : x.fromStateOrFederalAuditPendingOrFinal ∨ x.kind=.fee17942income23501or23731AndCharges) :
   remittable .tax17941or23153 x=0 ∧ remittable .associatedOrPenalty19141 x=0 := by
   cases h <;> simp_all [remittable]

/-- One request year. Interest on the recapture penalty is
    computed under §19101 from the unextended tax due date to
    the date of abatement. Monetary units may be cents. -/
structure Discontinued where
    qualifyingDomesticForm : Bool
    everActive23101a : Bool
    filedAllYearsBeforeCessation : Bool
    writtenCertifiedUnderPerjuryIdleThisYear : Bool
    noAssetsAndAllOperationsCeasedAtRequest : Bool
    dissolvedOrCanceledAtSecretaryBeforeGrant : Bool
    bills : List DebtLine
    annualLimit : Nat
    boardGrants : Bool
    businessContinued : Bool
    remainingAssetsUndisclosed : Bool
    interest19101OnExtra : Nat
    deriving Repr,ToJson,FromJson

def dormantYear (x : Discontinued) : Dormant :=
  let t := (x.bills.map (remittable .tax17941or23153)).sum
  let a := (x.bills.map (remittable .associatedOrPenalty19141)).sum
  ⟨x.qualifyingDomesticForm,!x.everActive23101a || x.filedAllYearsBeforeCessation,
     x.writtenCertifiedUnderPerjuryIdleThisYear && x.noAssetsAndAllOperationsCeasedAtRequest,
     x.dissolvedOrCanceledAtSecretaryBeforeGrant,t,x.annualLimit,a,
     (x.bills.map DebtLine.unpaid).sum-t-a,x.boardGrants,
     x.businessContinued || x.remainingAssetsUndisclosed,if min t x.annualLimit=0 then 0 else x.interest19101OnExtra⟩

structure Abatement where
   boardMayRemit : Bool
   taxRemitted : Nat
   withPenaltiesAndInterest : Nat
   excludedClaims : Nat
   twiceImmediatelyDueWithAdditionalPenalty : Nat
   outsideDeficiencyProcedure : Bool
   deriving Repr,DecidableEq,ToJson

def inactiveReturn (x : Discontinued) : Abatement :=
   let a := dormantYear x
   ⟨mayAbate a,abatedTax a,abatedAll a,a.excludedIncomeLLCFeeOrAuditAmounts,
    recaptureDoubled a,decide (0<recaptureDoubled a)⟩

def abatementCase (x : Discontinued) :=
   x.qualifyingDomesticForm ∧ (x.everActive23101a → x.filedAllYearsBeforeCessation) ∧
    x.writtenCertifiedUnderPerjuryIdleThisYear ∧ x.noAssetsAndAllOperationsCeasedAtRequest ∧
     x.dissolvedOrCanceledAtSecretaryBeforeGrant

def remission (x : Discontinued) (v : Abatement) : Prop :=
   let p := dormantYear x
   (v.boardMayRemit ↔ abatementCase x) ∧
   v.taxRemitted=(if v.boardMayRemit ∧ x.boardGrants then min p.qualifiedTax x.annualLimit else 0) ∧
   v.withPenaltiesAndInterest=v.taxRemitted+
        (if v.boardMayRemit ∧ x.boardGrants then p.eligibleInterestAndPenaltiesIncluding19141 else 0) ∧
   v.excludedClaims=p.excludedIncomeLLCFeeOrAuditAmounts ∧
   v.twiceImmediatelyDueWithAdditionalPenalty=
     (if v.boardMayRemit ∧ x.boardGrants ∧ (x.businessContinued ∨ x.remainingAssetsUndisclosed)
       then 2*v.withPenaltiesAndInterest+v.taxRemitted+2*p.accrued19101OnPenalty else 0) ∧
   (v.outsideDeficiencyProcedure ↔ 0<v.twiceImmediatelyDueWithAdditionalPenalty)

theorem abatements_and_surcharge (x : Discontinued) (v : Abatement) :
   some (inactiveReturn x)=some v ↔ remission x v := by
   have allow : mayAbate (dormantYear x) ↔ abatementCase x := by
      simp [mayAbate,dormantYear,abatementCase];grind
   have cap : (dormantYear x).minimumOrAnnualTax=x.annualLimit := rfl
   have grant : (dormantYear x).approved=x.boardGrants := rfl
   have undo : (dormantYear x).discoveredUndisclosedAssetsOrContinuedTrade=
      (x.businessContinued || x.remainingAssetsUndisclosed) := rfl
   rcases v with ⟨a,b,c,d,e,f⟩
   simp only [inactiveReturn,Option.some.injEq,Abatement.mk.injEq,remission,←allow]
   rw [Bool.eq_iff_iff (b:=f)]
   simp [abatedTax,abatedAll,recaptureDoubled,cap,grant,undo,and_assoc];grind

def discoveredAssets (hidden : Bool) : Discontinued :=
  ⟨true,true,true,true,true,true,
    [⟨.tax17941or23153,800,false⟩,⟨.associatedOrPenalty19141,70,false⟩,
     ⟨.fee17942income23501or23731AndCharges,900,false⟩,⟨.tax17941or23153,300,true⟩],
    800,true,false,hidden,20⟩
end TaxLaw.CompanyGroupLaw
