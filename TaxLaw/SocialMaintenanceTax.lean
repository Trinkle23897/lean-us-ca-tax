import TaxLaw.TwoMaintenanceSheets
namespace TaxLaw.ReceiptsLaw
open Lean
open TaxCode.Individual
def filing (x : Divorce) (b : Bool) : Personal.Input :=
  let p := userFor x b
  let h := {California.Examples.worker with
     head:={age:=63},wages:=p.w2,unemployment:=p.statutoryUnemployment,socialSecurity:=Benefits.net p.social}
  {base := {California.Examples.owner with household:=h}, alimony:=some (forSpouse x b), lumpSum?:=p.lump}
structure Bill where
  federalSupport : Alimony.Effect
  stateSupport : Alimony.Effect
  taxableSocialSecurityUS : Int
  federalAGI : Int
  caAGI : Int
  federalTaxable : Int
  caTaxable : Int
  federalNet : Int
  stateNet : Int
  combined : Int
  deriving DecidableEq,Repr,ToJson
def computeOne (x : Divorce) (payer : Bool) : Bill :=
  let us := usAGI x payer
  let st := caAGI x payer
  let a := max 0 (us-15750)
  let b := max 0 (st-5706)
  let paid := C.line16Tax .single a
  let net := max 0 (California.regularTax .single b - 153)
  ⟨alimony x payer false,alimony x payer true,socialTax x payer,us,st,a,b,paid,net,paid+net⟩
def fromReturn (q : Personal.Output) : Option Bill :=
  let line := q.federal.line
  let ca := q.california
  q.events.alimony.map fun a =>
    ⟨a.federal,a.california,line.taxableSocialSecurity,line.agi,ca.worldAGI,line.taxableIncome,
      ca.worldTaxable,line.netTax,ca.netTax,q.netTax⟩
def checkedBill (x : Divorce) (b : Bool) :=
  (Personal.calculate (filing x b)).toOption.bind fromReturn
structure Report where
  payer : Bill
  payee : Bill
  sumOfSeparateNetTaxes : Int
  deriving DecidableEq,Repr,ToJson
def compareExes (x : Divorce) : Except String Report :=
  if !acceptedPair x then .error "Review agreements, receipts, prior elections, or circumstances outside these two returns"
  else let payer := computeOne x true
       let payee := computeOne x false
       if checkedBill x true != some payer || checkedBill x false != some payee then
         .error "The two returns and the 2025 worksheet disagree"
       else .ok ⟨payer,payee,payer.combined+payee.combined⟩
def HasBill (x : Divorce) (b : Bool) (v : Bill) :=
  ∃ r, Personal.calculate (filing x b) = .ok r ∧ fromReturn r = some v
theorem read_from_engine (x : Divorce) (b : Bool) (v : Bill) :
   checkedBill x b = some v ↔ HasBill x b v := by
  unfold checkedBill HasBill
  cases Personal.calculate (filing x b) <;> simp [Except.toOption]
theorem spouses_separately (x : Divorce) (v : Report) :
    compareExes x = .ok v ↔ acceptedPair x ∧
    HasBill x true v.payer ∧ HasBill x false v.payee ∧
    v.payer = computeOne x true ∧ v.payee = computeOne x false ∧
    v.sumOfSeparateNetTaxes = v.payer.combined + v.payee.combined := by
  simp only [← read_from_engine,compareExes]
  cases v;grind
theorem across_returns (x : Divorce) (v : Report) (h : compareExes x = .ok v) :
   v.payer.caAGI + v.payee.caAGI = x.payer.w2+x.payee.w2 ∧
   v.payer.federalAGI+v.payee.federalAGI =
     v.payer.caAGI+v.payee.caAGI+x.payer.statutoryUnemployment+x.payee.statutoryUnemployment+
       v.payer.taxableSocialSecurityUS+v.payee.taxableSocialSecurityUS := by
   obtain ⟨_,_,_,q,r,_⟩ := (spouses_separately x v).mp h
   have a := (both_opposite x false).2.2
   have b := (both_opposite x true).2.2
   simp only [q,r,computeOne,caAGI,usAGI,baseline,userFor,Bool.false_eq_true,↓reduceIte]
   omega
def signedJanuary : Divorce :=
   let x := onDivorce 2018
   {x with record:={x.record with instrument:={x.record.instrument with executed:=⟨2019,1,1⟩}}}
def amended (optIn : Bool) : Divorce :=
   let x := onDivorce 2018
   let change := Alimony.Revision.mk ⟨2019,1,1⟩ optIn false
   {x with record:={x.record with instrument:={x.record.instrument with revisions:=[change]}}}
end TaxLaw.ReceiptsLaw
