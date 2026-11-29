import TaxLaw.FarmRecovery
import TaxLaw.WoodCut
namespace TaxLaw.Markets
open Lean SourceReading
open California (Date)

inductive PropertyKind where
  | machine (periods : List Deducted)
  | building (detail : Building)
  | field (detail : Farm) (land : Terrain)
  | minerals (detail : DepletionCost)
  deriving Repr, ToJson, FromJson
structure GainBook where
  basis : Nat
  kind : PropertyKind
  old1231 : List Nat
  deriving Repr, ToJson, FromJson
structure BusinessSale where
  taxpayer : Personal.Input
  acquired : Date
  disposed : Date
  proceedsNetCosts : Nat
  passive8960 : Bool
  book : Four GainBook
  buyerTakesDepreciation : Bool
  buyer : List Relation
  verifiedFullSaleOnly1231ActivityNoOtherLimitations : Bool
  deriving Repr, ToJson, FromJson
def specialDollars (m : BusinessSale) (b : GainBook) :=
  let g := m.proceedsNetCosts-b.basis
  match b.kind with
  | .machine v => machineProfit v b.basis m.proceedsNetCosts
  | .building x => ordinary1250 g true x
  | .field x _ =>
    let conservedAmount := conserved m.acquired m.disposed x g
    conservedAmount+sharedCost x m.disposed g conservedAmount
  | .minerals x => min (mineralCost x) g
def subjectTo1257 (b : GainBook) := match b.kind with
  | .field _ l => restricted l
  | _ => false
def before25 (b : GainBook) (g already : Nat) := match b.kind with
  | .building x => min x.adjustments g - already
  | _ => 0
def subjectTo1239 (m : BusinessSale) :=
  converts ⟨true,m.buyerTakesDepreciation,false,m.buyer⟩

structure On4797 where
  profit : Int
  assetRecapture : Nat
  ordinaryByRelationOrTerrain : Nat
  fiveYearLookback : Nat
  taxable : Entry
  deriving DecidableEq, ToJson, Repr
def characterize (m : BusinessSale) (b : GainBook) : On4797 :=
  let p := (m.proceedsNetCosts:Int)-b.basis
  let a := min p.toNat (specialDollars m b)
  let r := if subjectTo1239 m || subjectTo1257 b then p.toNat-a else 0
  let c := Extraction.netBusiness ⟨0,0,p-a-r,b.old1231⟩
  let e : Entry := if subjectTo1257 b && p < 0 then categorized true p else
    {ordinary := (a:Int)+r+c.ordinary,capital := ⟨0,c.longTerm⟩,
     priorDepreciationAt25 := min (before25 b p.toNat (a+r)) c.recognizedPool.toNat-c.recharacterized}
  ⟨p,a,r,c.recharacterized,e⟩
theorem all_recovered_once (m : BusinessSale) (b : GainBook) :
    (characterize m b).taxable.net = (m.proceedsNetCosts:Int)-b.basis := by
  simp only [characterize,Entry.net,Extraction.netBusiness,categorized]
  split <;> simp <;> omega
theorem subset_of_long_gain (m : BusinessSale) (b : GainBook) :
    (characterize m b).taxable.priorDepreciationAt25 ≤
      (characterize m b).taxable.capital.long.toNat := by
  simp only [characterize,Extraction.netBusiness,categorized]
  split <;> simp <;> omega

structure SaleTaxes where
  saleYearIndex : Nat
  relatedDepreciable : Bool
  returns : Four On4797
  owner : Personal.Output
  deriving Repr, ToJson
def validatesBook (m : BusinessSale) (b : GainBook) :=
  b.old1231.length ≤ 5 &&
  (m.buyer.isEmpty || m.proceedsNetCosts >= b.basis) &&
  match b.kind with
  | .machine _ => true
  | .building v => v.otherRehabilitationAdditional == 0
  | .field f l => costDates f m.disposed && !m.buyerTakesDepreciation &&
      (m.passive8960 || !restricted l || m.proceedsNetCosts ≥ b.basis)
  | .minerals k => validMinerals k
def sellBusiness (m : BusinessSale) : Except String SaleTaxes := do
  if !m.verifiedFullSaleOnly1231ActivityNoOtherLimitations || !m.buyer.all validated ||
     !possible m.acquired m.disposed || !laterYear m.acquired m.disposed ||
     m.disposed.year != 2025 || !m.book.all (validatesBook m) then
    throw "One long-held full business sale. Check allocated basis, only post-1975 depreciation, recognized amounts, related parties and exclusions. Resolve §1255 date, other activity, QBI, PAL, §179, mixed uses and holding periods first."
  let results := m.book.map (characterize m)
  let t := results.map On4797.taxable
  let h := m.taxpayer.base.household
  if !m.passive8960 && (h.shortTermGains < 0 || h.longTermGains < 0 || m.taxpayer.prior2024?.isSome) then
    throw "Allocate active gains and capital loss limits separately under Form 8960."
  let update8960 := if m.passive8960 then t.federal.ordinary else -t.federal.capital.long
  return ⟨yearOfSale m.acquired m.disposed,subjectTo1239 m,results,← withBooks m.taxpayer t update8960⟩

def rentalExample (percentOwned lost : Nat) : BusinessSale :=
  let t (d old : Nat) : GainBook := ⟨400000-d,.building ⟨d,d,0,.ordinary⟩,[old]⟩
  ⟨pay 380000,⟨2017,1,19⟩,⟨2025,10,5⟩,540000,true,
    ⟨t 100000 lost,t 95000 lost,t 85000 lost,t 80000 lost⟩,
    true,[.corporation ⟨percentOwned,100⟩],true⟩
def soilExample (bought : Nat) (other := 0) : BusinessSale :=
  let x : GainBook := ⟨100000,.field ⟨15000,⟨2020,2,5⟩,other⟩ {},[]⟩
  ⟨pay 130000,⟨bought,1,19⟩,⟨2025,10,5⟩,130000,false,dual x x,false,[],true⟩
def mineralExample (undivided : Bool) : BusinessSale :=
  let f := if undivided then some (Fraction.mk 1 4) else none
  let u : GainBook := ⟨40000,.minerals ⟨50000,10000,8000,0,f⟩,[]⟩
  let q := soilExample 2017
  {q with book := dual u u,proceedsNetCosts := 80000}
def tractor (records : Bool) : BusinessSale :=
  let v : GainBook := ⟨1000,.machine [⟨5000,3000,records,false⟩],[]⟩
  let q := soilExample 2018
  {q with book := dual v v,proceedsNetCosts := 7500}
def mainGain (q : BusinessSale) := characterize q q.book.federal

-- Preserve the IRS Pub 225 printed dates AND the stated 8th year as
-- separate cases. The dates in the 2025 example mean 8y+259d.
theorem soil_source_conflict :
    (mainGain (soilExample 2017)).assetRecapture = 3000 ∧
    (mainGain (soilExample 2018)).assetRecapture = 6000 ∧
    (mainGain (soilExample 2017 29000)).assetRecapture = 30000 := by decide +kernel
theorem related_building :
    (mainGain (rentalExample 50 8000)).taxable.priorDepreciationAt25 = 92000 ∧
    (mainGain (rentalExample 51 8000)).taxable.ordinary = 240000 ∧
    (mainGain (rentalExample 51 8000)).fiveYearLookback = 0 := by decide +kernel
end TaxLaw.Markets
