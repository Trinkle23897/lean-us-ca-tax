import TaxLaw.CharacterFromOwnership

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Periods
namespace CapitalEvidence
deriving instance Repr, ToJson, FromJson for LossReading.Contracts
end CapitalEvidence

inductive YearForLoss
  | corporate (account : CompanyLoss) (futureIndex : Nat)
  | owner (account : LossReading.Contracts) (earlierIndex : Nat)
  deriving Repr, ToJson, FromJson

namespace YearForLoss

def companyRows (c : CompanyLoss) (i : Nat) : List EstimateLine :=
  let loss := ownLoss c
  let s := scheduled false c.earlier loss (c.foreignLosses.map expropriated).sum
  let usual := loss>0 && c.kind != .ric
  let taken := c.foreignLosses.filter (fun f => f.foreignGovernmentOrInstrumentality && f.byTaking)
  let ric := loss>0 && c.kind== .ric
  let l := ricFirstDay c.gainsIncludingOrdinaryCarry c.included1212a1
  let target := c.later[i]?
  let ricLater := target.any (fun y=>y.ricLaterLoss.isSome)
  let u := (forward 1 s.forwardShort c.later)[i]?
  let eligible := usual && u.isSome
  let b := baseLine usual
  let blocked := fun k=> [c.earlier.thirdPrior,c.earlier.secondPrior,c.earlier.previous].any (fun a => a.kind==k)
  let t := metTest
  [b loss,b s.shortLossBack.thirdPrior ++ b s.shortLossBack.secondPrior ++ b s.shortLossBack.previous,
   b (loss-s.forwardShort.foreign),b (c.earlier.map (backRoom false)).sum,
   baseLine (eligible && i<5) ((u.map (·.applied.ordinary)).getD 0),
   baseLine (eligible && i<10) ((u.map (·.applied.foreign)).getD 0),
   taxLine usual "Apply earliest first as short-term capital loss.",b (taken.map expropriated).sum,
   b (taken.map (·.directLossIncluded)).sum,b (taken.map (·.worthlessSecuritiesLoss165g1Included)).sum,
   b s.forwardShort.foreign,taxLine (usual && s.forwardShort.foreign>0) "Use foreign portion last.",
   t ric,t ric,baseLine ric l.short.toNat,baseLine ric l.long.toNat,t (usual && ricLater),
   baseLine ric c.included1212a1,baseLine (eligible && ricLater)
     ((target.map fun v=>ricCapacity v.gainBeforeThisAndLater (v.ricLaterLoss.getD 0)).getD 0),
   t (usual && (blocked .ric || blocked .reit)),t (usual && blocked .ric),t (usual && blocked .reit)]

def individualRows (a : LossReading.Contracts) (i : Nat) : List EstimateLine :=
  let q := a.base
  let loss := q.g.short+q.g.long<0
  let e := person false q
  let deducted := (-q.g.taxed q.filing).toNat
  let adjusted := q.basis+(deducted:Int)
  let available := nextYear q
  let election := backAllowed false q
  let n := e.backDollars.sum
  let h := [q.earlier.thirdPrior,q.earlier.secondPrior,q.earlier.previous][i]?
  let paid := [e.backDollars.thirdPrior,e.backDollars.secondPrior,e.backDollars.previous][i]?.getD 0
  let p := h.getD ⟨0,0,0⟩
  let chosen := election && h.isSome
  let remainder := LossReading.attribution a e
  let b := baseLine chosen
  let t := metTest
  [t loss,fractionLine loss e.nextFifths.short.toNat 5,fractionLine loss e.nextFifths.long.toNat 5,
   signedLine loss (History.absorbed q.filing q.g q.basis),baseLine loss deducted,signedLine loss adjusted,
   signedLine loss adjusted,baseLine loss deducted,baseLine loss q.deduction151OrInLieu,signedLine loss q.incomeBeforeFloor,
   t election,baseLine election n,b paid,fractionLine chosen (2*paid) 5,fractionLine chosen (3*paid) 5,
   baseLine election e.backDollars.thirdPrior,b (contractRoom p),b (min p.gain1256 p.totalGainNet),b p.roomBeforeNOL,
   baseLine loss (limitBack q),baseLine loss ((-q.contractNet-Capital.lossLimit q.filing).toNat),
   baseLine loss (available.short+available.long).toNat,t chosen,b (min p.gain1256 p.totalGainNet),b p.gain1256,
   b p.totalGainNet,taxLine chosen "Disregard current and later losses when computing prior gains.",
   baseLine election n,fractionLine election (2*n) 5,fractionLine election (3*n) 5,
   fractionLine (loss && !q.estateOrTrust && remainder.isSome) (a.traceableShortFifths+a.traceableLongFifths) 5
     ++ missingEstimate remainder.isNone "Excess attribution to contracts.",
   t election,numbers (q.contractNet != 0) 1256,t q.estateOrTrust]

def lines : YearForLoss → List EstimateLine
  | .corporate c i => companyRows c i ++ List.replicate 34 (metTest false)
  | .owner o i => List.replicate 22 (metTest false) ++ individualRows o i

end YearForLoss

def regulatedLoss : PersonLoss :=
  ⟨.single,⟨-10000,-15000⟩,90000,0,false,true,-25000,⟨⟨5100,2500,9000⟩,⟨8700,8700,7900⟩,⟨4500,7800,6300⟩⟩⟩
def threeContractYears := YearForLoss.owner ⟨regulatedLoss,5200,30300⟩ 1

def nextCapitalLoss (x : TaxableSales) (p : PersonLoss) : Option PersonEffect := do
  guard (!x.other.company && x.other.mfs==(p.filing== .mfs))
  let r ← x.totals
  return person false {p with g:=⟨(r.shortGain:Int)-r.shortLoss,(r.longGain:Int)-r.longLoss⟩}

theorem contract_back_and_next_years :
    (person false regulatedLoss).backDollars.sum=14900 ∧
    (person false regulatedLoss).nextFifths=⟨5*1040,5*6060⟩ ∧
    (person true regulatedLoss).nextFifths=⟨5*7000,5*15000⟩ ∧
    ((nextCapitalLoss (lossAfterTransfer 6000 3) {regulatedLoss with contractNet:=0}).map (·.nextFifths))=some ⟨0,5*3300⟩ := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
