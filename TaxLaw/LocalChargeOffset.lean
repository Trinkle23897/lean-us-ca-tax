import TaxLaw.RegionalRefundOffsets

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
structure LocalChargeRefund where
  paidTo : AllocatingAgency
  quarterLocalChargesCents : Nat
  singleTaxpayerRefundDeductedCents : Nat
  deducted : California.Date
  requested : Option California.Date
  harmsTaxpayerOrOtherLocalTransfers : Bool
  agencyQuarters : Nat
  deriving Repr, ToJson, FromJson

-- The ordinary §7271.1 offset and repayment schedule apply to the same
-- numerical inputs. Section 42106 replaces district taxes with local charges.
def chargeOffsetRows (src : String) (x : LocalChargeRefund) : Plan RegionalEffect :=
  let agency := cityOrCountyAgency x.paidTo
  let d : Local.Deduction :=
    ⟨x.quarterLocalChargesCents,x.singleTaxpayerRefundDeductedCents,x.deducted,x.requested,
      x.harmsTaxpayerOrOtherLocalTransfers,x.agencyQuarters,agency⟩
  let ordinary := ordinaryOffsetRows src true ⟨.district,d,none⟩
  ⟨src,regionalRow agency "Use the local charges transmitted this calendar quarter and the deduction for a single taxpayer." ::
    ordinary.rows.tail⟩
def chargeOffsetCase : LocalChargeRefund :=
  ⟨.county,60000000,15000000,⟨2025,6,18⟩,some ⟨2025,9,18⟩,false,4⟩
theorem quarterly_charge_refund :
    claimAt (decidePlan (chargeOffsetRows "42106" chargeOffsetCase)) 7 1 =
       some (.enacted (.cents 750000)) ∧
    (Local.offset (Local.requestedDay 19 false)).retransmitFifthCents = 0 ∧
    (Local.offset (Local.requestedDay 18 true)).retransmitFifthCents = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
