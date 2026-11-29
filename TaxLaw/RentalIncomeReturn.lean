import TaxLaw.LeasesHeldIn2025
namespace TaxLaw.BarrierLaw
open Lean
def pReturn (x : Landlords) (ca alt : Bool) := pooling ca (toPool x ca alt)
def effectiveAlternative (x : Landlords) :=
 pReturn x true (decide (x.receiptsForCAExclusion≥1000000))
def earnedAt (p : RentalLine) (suspended : Nat) :=
 p.nonpassive+p.pool.profitOrLossAfterPrior+suspended
def qbiEach (p : RentalLine) (suspended : Nat) :=
 QBI.asColumn (QBI.ordinary p.pool.key (earnedAt p suspended) 0)
-- Taxable income below the joint §199A(b) threshold. W-2 wages and
-- basis of qualified property have no effect. No SSTB activities.
def rentReturn (x : Landlords) (f c a b : Used) :=
 let qbi:QBI.Account:={QBI.empty with
    columns:=List.zipWith qbiEach f.rows f.pooled.suspendedByActivity}
 let p:Loss.PersonalYear:={Loss.zero with
    joint:=true,spouseAge:=some 42,
    wagesOneEarner:=x.wages,qbi? := some qbi,caAggregateGross:=x.receiptsForCAExclusion}
 let ret:=Loss.simpleReturn p f.entersReturn c.entersReturn a.entersReturn c.entersReturn
 let ca:=ret.base.california
 let biz:California.BusinessAMT:=⟨x.receiptsForCAExclusion,c.entersReturn,b.entersReturn-c.entersReturn⟩
 {ret with base:={ret.base with california:={ca with preferences:={business:=some biz}}}}
def inRange (x : Landlords) (v : Used) :=
 let agi:=(x.wages:Int)+v.entersReturn
 40000≤agi && agi≤250000
def postedToSchedules (x : Landlords) (f c : Used) (t : Personal.Output) :=
 t.federal.line.agi==(x.wages:Int)+f.entersReturn &&
 t.california.worldAGI==(x.wages:Int)+c.entersReturn &&
 t.netTax==t.federal.line.netTax+t.california.netTax
structure LandlordYear where
 proFederal : Bool
 federal : Used
 state : Used
 federalMinimum : Used
 stateMinimum : Used
 owner : Personal.Output
 deriving Repr,ToJson
def fileRent (x : Landlords) : Except String LandlordYear :=
 let f:=pReturn x false false
 let c:=pReturn x true false
 let a:=pReturn x false true
 let b:=effectiveAlternative x
 if continuingTrades x && [f,c,a,b].all (inRange x) then
 (Personal.calculate (rentReturn x f c a b)).bind fun t=>
   if postedToSchedules x f c t then .ok ⟨realtyPro x,f,c,a,b,t⟩
   else .error "Check both returns against the amounts after the four loss ledgers."
 else .error "Review separate prior losses, participation, recapture, minimum tax, qualified trades, wages, or MAGI."
def BothSchedules (x : Landlords) (z : LandlordYear) :=
 continuingTrades x ∧ z.proFederal=realtyPro x ∧
 z.federal=pReturn x false false ∧ z.state=pReturn x true false ∧
 z.federalMinimum=pReturn x false true ∧ z.stateMinimum=effectiveAlternative x ∧
 [z.federal,z.state,z.federalMinimum,z.stateMinimum].all (inRange x) ∧
 Personal.calculate (rentReturn x z.federal z.state z.federalMinimum z.stateMinimum)=.ok z.owner ∧
 postedToSchedules x z.federal z.state z.owner
theorem file_with_old_rents (x : Landlords) (v : LandlordYear) :
 fileRent x=.ok v ↔ BothSchedules x v := by
 constructor
 · intro h
   unfold fileRent at h
   dsimp only at h
   split at h <;>try contradiction
   rename_i s
   simp only [Bool.and_eq_true] at s
   cases p:Personal.calculate (rentReturn x (pReturn x false false) (pReturn x true false)
                   (pReturn x false true) (effectiveAlternative x)) <;>
    simp only [p,Except.bind] at h <;>try contradiction
   split at h <;>try contradiction
   cases Except.ok.inj h
   exact ⟨s.1,rfl,rfl,rfl,rfl,rfl,s.2,p,by assumption⟩
 · cases v;dsimp only [BothSchedules]
   rintro ⟨s,rfl,rfl,rfl,rfl,rfl,k,p,g⟩
   simp only [fileRent,s,k,Bool.true_and,ite_true,p,Except.bind,g]
def pairedPhase (minutes : Nat) : Landlords :=
 let x:=leaseSample minutes 125000
 {x with sites:=x.sites.map fun s=> if s.key==2 then
    {Passive.samplePlace (Passive.normal (-30000)) with key:=2,efforts:=s.efforts} else s}
-- A minimum-tax difference only: separate tax depreciation.
def positiveRent (receipts : Nat) : Landlords :=
 let x:=pairedPhase 45001
 {x with
   receiptsForCAExclusion:=receipts,
   sites:=[{Passive.samplePlace (Passive.normal 50000) with
             efforts:=Passive.work 45001 0,caAlt:=⟨Passive.normal 62000,0,true⟩}]}
end TaxLaw.BarrierLaw
