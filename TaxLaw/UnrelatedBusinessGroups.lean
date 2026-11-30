import TaxLaw.ExemptInterestAndRent
namespace TaxLaw.EntityIncomeLaw
open Lean
open TaxExempt (Bucket)

/-- Receipts in one group belong to the same trade. The classification,
    activity boundaries, and allocations (including deductible taxes)
    are input facts. -/
def amountsFor (xs : List Bucket) : Bucket :=
    ⟨(xs.map Bucket.gross).sum,(xs.map Bucket.costs).sum⟩

def accountFor (ca : Bool) (s : List Proceeds) : Option Bucket :=
    (s.mapM (lineItem ca)).map amountsFor

structure Parish where
    district : Nat
    grossOfOwnRegularUnrelatedTrades : Nat
    distinctLegalEntity : Bool
    deriving Repr,ToJson,FromJson

def parishDeduction (u : Parish) :=
    if u.distinctLegalEntity then 0 else min 1000 u.grossOfOwnRegularUnrelatedTrades

structure StatementOfTrades where
   accounts : List (List Proceeds)
   dioceseProvinceConventionOrAssociation : Bool
   units : List Parish
   ordinaryDomesticNoCapitalOrCarryovers : Bool
   deriving Repr,ToJson,FromJson

def specificDeduction (x : StatementOfTrades) :=
    if x.dioceseProvinceConventionOrAssociation then
      1000 + (x.units.map parishDeduction).sum else 1000

structure UnrelatedAmounts where
   items : List Bucket
   gross : Nat
   afterZeroFloor : Nat
   specific : Nat
   taxable : Nat
   deriving Repr,ToJson,DecidableEq

def consistentUnits (x : StatementOfTrades) (gross : Nat) :=
    x.ordinaryDomesticNoCapitalOrCarryovers && (x.dioceseProvinceConventionOrAssociation || x.units.isEmpty) &&
     decide (x.units.map Parish.district).Nodup &&
     ((x.units.filter (!·.distinctLegalEntity)).map Parish.grossOfOwnRegularUnrelatedTrades).sum ≤ gross

def totalFrom (x : StatementOfTrades) (items : List Bucket) : Option UnrelatedAmounts :=
    let gross := (amountsFor items).gross
    if consistentUnits x gross then
       some ⟨items,gross,TaxExempt.ring items,specificDeduction x,TaxExempt.ring items - specificDeduction x⟩
    else none

def groupedTaxable (ca : Bool) (x : StatementOfTrades) :=
    (x.accounts.mapM (accountFor ca)).bind (totalFrom x)

def siloAmounts (ca : Bool) (x : StatementOfTrades) (a : UnrelatedAmounts) :=
     x.accounts.mapM (accountFor ca)=some a.items ∧
     a.gross=(a.items.map Bucket.gross).sum ∧ consistentUnits x a.gross ∧
     a.afterZeroFloor=(a.items.map (fun z => z.gross-z.costs)).sum ∧
     a.specific=1000+(if x.dioceseProvinceConventionOrAssociation then
        (x.units.map parishDeduction).sum else 0) ∧
     a.taxable=a.afterZeroFloor-a.specific

theorem separate_less_one_deduction (ca : Bool) (x : StatementOfTrades) (a : UnrelatedAmounts) :
    groupedTaxable ca x=some a ↔ siloAmounts ca x a := by
    unfold groupedTaxable siloAmounts
    cases h : x.accounts.mapM (accountFor ca) with
    | none => simp
    | some items =>
        cases a; simp [totalFrom,amountsFor,TaxExempt.ring,specificDeduction]; grind

theorem same_benefit_for_every_local_unit (u : Parish) :
    parishDeduction u≤1000 ∧ parishDeduction u≤u.grossOfOwnRegularUnrelatedTrades ∧
    (u.distinctLegalEntity → parishDeduction u=0) := by
    simp [parishDeduction];grind

theorem losing_trade_does_not_offset (x : StatementOfTrades) (p : Bucket)
    (loss : p.gross≤p.costs) (others : List Bucket) (l r : UnrelatedAmounts)
    (left : totalFrom x (p::others)=some l) (right : totalFrom x others=some r) :
    l.taxable=r.taxable ∧ l.specific=r.specific := by
    have same : TaxExempt.ring (p::others)=TaxExempt.ring others := by
        simp [TaxExempt.ring,Nat.sub_eq_zero_of_le loss]
    simp [totalFrom,same] at left right; grind

def storeItems (oneTrade : Bool) : StatementOfTrades :=
    let a := Proceeds.event (businessEvent .ordinary) 24000 4000
    let b := Proceeds.event (businessEvent .ordinary) 1500 7500
    ⟨if oneTrade then [[a,b]] else [[a],[b]],false,[],true⟩

def parishes (separate : Bool) : StatementOfTrades :=
    { storeItems false with
       dioceseProvinceConventionOrAssociation:=true,
       units:=[⟨1,900,false⟩,⟨2,13000,separate⟩] }
end TaxLaw.EntityIncomeLaw
