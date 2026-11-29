import TaxLaw.EmploymentAndLoss
namespace TaxLaw.CarryLaw
open Lean
open Loss
/-- One or two 42 year old US citizens, full year CA residents.
    Active non-SE K-1 ordinary loss and only short capital losses
    confirmed for this purpose in both systems. No other items,
    paid family leave, NOLs, dependents or separate AMT adjustments.
    No §199A deduction; any QBI carry must be calculated separately. -/
structure OperatingShares where
 items : BusinessBook
 regularAndAMTSameBothStates : Bool
 ordinaryK1AndSharesOnlyBesidesWages : Bool
 deriving Repr,ToJson,FromJson
def eligibleBook (q : OperatingShares) :=
 let x:=q.items
 q.regularAndAMTSameBothStates && q.ordinaryK1AndSharesOnlyBesidesWages &&
 x.ordinaryAfterEarlierLimits≤0 && x.totalNetCapital≤ -3000 &&
 x.totalNetCapital≤x.netCapitalFromBusiness && x.netCapitalFromBusiness≤0 &&
 x.priorCaliforniaExcess==0 && x.employeeNetExcluded+x.ordinaryAfterEarlierLimits≥43000
def activeReturn (x : BusinessBook) (us ca : BusinessUse) :=
 let p:PersonalYear:={zero with joint:=x.joint,spouseAge:=if x.joint then some 42 else none,
                                wagesOneEarner:=x.employeeNetExcluded.toNat}
 -- Add back only the disallowed amount. Schedule D includes the
 -- entire capital loss, including any business share, exactly once.
 let f:=x.ordinaryAfterEarlierLimits+us.currentNotAllowed
 let c:=x.ordinaryAfterEarlierLimits+ca.currentNotAllowed
 let q:=simpleReturn p f c f c
 {q with base:={q.base with household:={q.base.household with shortTermGains:=x.totalNetCapital}}}
def eachAGI (x : BusinessBook) (us ca : BusinessUse) (p : Personal.Output) :=
 let total:=x.employeeNetExcluded+x.ordinaryAfterEarlierLimits-3000
 p.federal.line.agi==total+us.currentNotAllowed &&
 p.california.worldAGI==total+ca.currentNotAllowed
structure ShareResult where
 excessUS : BusinessUse
 excessCA : BusinessUse
 owner : Personal.Output
 deriving Repr,ToJson
def activeLoss (q : OperatingShares) : Except String ShareResult :=
 let x:=q.items
 match eligibleBook q,checkExcess false x,checkExcess true x with
 | true,some a,some b=>(Personal.calculate (activeReturn x a b)).bind fun p=>
    if eachAGI x a b p then .ok ⟨a,b,p⟩ else .error "Business loss entered more than once."
 | _,_,_=>.error "Check K-1 basis, capital character and attribution under both systems, AMT, passive and wage assumptions."
def ExcessReturns (q : OperatingShares) (v : ShareResult) :=
 eligibleBook q ∧ checkExcess false q.items=some v.excessUS ∧
 checkExcess true q.items=some v.excessCA ∧
 Personal.calculate (activeReturn q.items v.excessUS v.excessCA)=.ok v.owner ∧
 eachAGI q.items v.excessUS v.excessCA v.owner
theorem two_states (q : OperatingShares) (v : ShareResult) :
 activeLoss q=.ok v ↔ ExcessReturns q v := by
 constructor
 · intro h
   unfold activeLoss at h
   dsimp only at h
   split at h
   · rename_i a b g u c
     cases t:Personal.calculate (activeReturn q.items a b) <;>simp only [t,Except.bind] at h <;>try contradiction
     split at h <;>try contradiction
     cases Except.ok.inj h
     exact ⟨g,u,c,t,by assumption⟩
   · contradiction
 · rintro ⟨g,u,c,t,k⟩;simp [activeLoss,g,u,c,t,k,Except.bind]
theorem only_disallowance (q : OperatingShares) (v : ShareResult) (ok : ExcessReturns q v) :
 let x:=q.items
 v.owner.california.worldAGI-v.owner.federal.line.agi=
    (v.excessCA.currentNotAllowed:Int)-v.excessUS.currentNotAllowed ∧
 v.excessUS.currentNotAllowed≤v.excessCA.currentNotAllowed ∧
 v.excessCA.currentNotAllowed≤v.excessUS.currentNotAllowed+(-max (-3000) x.netCapitalFromBusiness).toNat ∧
 v.excessUS.leavesAsNOL=v.excessUS.currentNotAllowed ∧ v.excessCA.leavesAsNOL=0 ∧
 v.excessCA.leavesAsExcess=v.excessCA.currentNotAllowed := by
 obtain ⟨g,u,c,_,r⟩:=ok
 obtain ⟨a,ha,la⟩:=(amount_to_carry _ _ _).mp u
 obtain ⟨b,hb,lb⟩:=(amount_to_carry _ _ _).mp c
 simp [eligibleBook] at g
 simp [eachAGI] at r
 simp [CapitalInTrade] at ha hb
 simp [Adjusted] at la lb
 omega
def mixedActivity (k : Int) : OperatingShares := ⟨lossAtWork k,true,true⟩
end TaxLaw.CarryLaw
