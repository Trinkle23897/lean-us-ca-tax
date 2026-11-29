import TaxLaw.ForestParcels
import TaxLaw.HouseClaimTime
namespace TaxLaw.RestrictedLand
open SourceReading Procedure Merchants Lean
structure HistoricHome where
 contract : Nonrenewal
 qualifiedPersonalPrincipalHomeAndEntireValuationConfirmed : Bool
 owner : Personal.Input
 exemptionTiming : Realty.FilingTime
 eligibleDebtPPM : Nat
 nondeductibleChargesCents : Nat
 finalRemittedCents : Nat
 paidToCollector : Date
 paidPersonallyAndNoOverlapOrRefund : Bool
 deriving Repr,ToJson,FromJson
def ownerHome : Use → Bool | .historical true _ => true | _ => false
def enteredValue (v : Value) :=
 if v.bottom>0 && v.top%v.bottom==0 then some (v.top/v.bottom) else none
theorem whole_value (v : Value) (n : Nat) (h : enteredValue v = some n) :
 n*v.bottom = v.top := by
 unfold enteredValue at h
 split at h
 next ok =>
   simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
   cases Option.some.inj h
   exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ok.2)
 next => contradiction
-- Feed exactly the confirmed roll value into both fields of the
-- lower-of calculation. There is no second comparison to ordinary
-- market value after §§439.2, 439.3.
def paidHistoric (x : HistoricHome) : Except String Parcel.PaidHome := do
 if !x.qualifiedPersonalPrincipalHomeAndEntireValuationConfirmed ||
    !ownerHome x.contract.land.treatment || !usable x.contract then
    throw "先确认完整受限房产按自住条件评估、个人持有和自住减免资格"
 let some n := enteredValue (assessment x.contract) | throw "只处理评估结果为整美元的情况"
 let home : Realty.Lien := ⟨.newlyEstablished n,n,.ordinary true .principal x.exemptionTiming,
                              x.eligibleDebtPPM,x.nondeductibleChargesCents⟩
 ParcelClaims.paid ⟨home,x.owner,x.finalRemittedCents,x.paidToCollector,x.paidPersonallyAndNoOverlapOrRefund⟩
def finalYear (heard : Bool) : HistoricHome :=
 let base := historic true heard
 let c := {base with yearsUntilEnd:=1,
                     land:={base.land with sufficientRentEvidenceOfRestrictedGross:=some 149500,
                                           unrestrictedCashValue:=1800000,
                                           unrestrictedFactoredBase:=1531250}}
 ⟨c,true,(Parcel.paidTwice false 8000).owner,.carried,0,0,
   if heard then 1493000 else 993000,⟨2025,12,1⟩,true⟩
end TaxLaw.RestrictedLand
