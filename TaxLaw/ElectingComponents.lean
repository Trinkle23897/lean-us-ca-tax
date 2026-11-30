import TaxLaw.ElectingTradeAndDuration
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (EdgeState merger largestDate electAudit terminate)

structure ExitEdge where
   electedMonth : Nat
   targetFirstOffMonth : Nat
   timelyOriginalTerminationsByAll : Bool
   allRequestedAtTimeAndInManner : Bool
   boardGoodCauseGrant : Bool
   solelyToAllowExpatriateContract10286 : Bool
   contractDuringTargetYear : Bool
   deriving Repr,ToJson,FromJson

def consentRequired (x : ExitEdge) :=
    x.targetFirstOffMonth<x.electedMonth+84 && x.allRequestedAtTimeAndInManner &&
      x.solelyToAllowExpatriateContract10286

def endTradeElection (x : ExitEdge) : Option (Bool × EdgeState) :=
   if x.targetFirstOffMonth<x.electedMonth then none else
   let required := consentRequired x
   some (required,terminate x.electedMonth x.targetFirstOffMonth x.timelyOriginalTerminationsByAll
     (required || (x.allRequestedAtTimeAndInManner && x.boardGoodCauseGrant))
     x.solelyToAllowExpatriateContract10286 x.contractDuringTargetYear)

def properEnd (x : ExitEdge) : Prop :=
   (x.electedMonth+84≤x.targetFirstOffMonth ∧ x.timelyOriginalTerminationsByAll) ∨
   (x.targetFirstOffMonth<x.electedMonth+84 ∧ x.allRequestedAtTimeAndInManner ∧
     ((x.solelyToAllowExpatriateContract10286 ∧ x.contractDuringTargetYear) ∨
      (¬x.solelyToAllowExpatriateContract10286 ∧ x.boardGoodCauseGrant)))
   deriving Decidable

theorem no_expiration_and_early_exit (x : ExitEdge) (v : Bool × EdgeState) :
    endTradeElection x=some v ↔ x.electedMonth≤x.targetFirstOffMonth ∧
     (v.1 ↔ x.targetFirstOffMonth<x.electedMonth+84 ∧ x.allRequestedAtTimeAndInManner ∧
         x.solelyToAllowExpatriateContract10286) ∧
     v.2=(if properEnd x then .voluntaryEnd x.targetFirstOffMonth else .current x.electedMonth) := by
    rcases v with ⟨b,s⟩
    simp [endTradeElection]
    rw [Bool.eq_iff_iff (b:=b)]
    by_cases early : x.electedMonth+84≤x.targetFirstOffMonth <;>
      simp [terminate,early,properEnd,consentRequired] <;> grind

/-- One list per component after aggregating steps of the transaction,
    using the components a stock acquisition would have formed. -/
structure BookAsset where
   netBookValue : Nat
   joinedThisGroup : Bool
   taxpayer : Bool
   memberStock : Bool
   usedOrWouldYieldBusinessIncome : Bool
   deriving Repr,ToJson,FromJson

def totalAssets (audit : Bool) (xs : List BookAsset) :=
   (xs.map fun f => if f.joinedThisGroup && (!audit || f.taxpayer) && !f.memberStock &&
     f.usedOrWouldYieldBusinessIncome then f.netBookValue else 0).sum

theorem taxpayer_only_for_audit (f : BookAsset) (xs : List BookAsset)
    (no : f.taxpayer=false) : totalAssets true (f::xs)=totalAssets true xs := by simp [totalAssets,no]

structure Attachment where
   assetsA : List BookAsset
   assetsB : List BookAsset
   left : EdgeState
   right : EdgeState
   deriving Repr,ToJson,FromJson

def newComponents (x : Attachment) :=
   merger (totalAssets false x.assetsA) (totalAssets false x.assetsB) x.left x.right

def equalAssets : EdgeState → EdgeState → EdgeState
   | .current a, .current b => .current (max a b)
   | .voluntaryEnd a, .voluntaryEnd b => .voluntaryEnd (max a b)
   | _,_ => .noElection

theorem net_book_controls (x : Attachment) (v : EdgeState) :
    some (newComponents x)=some v ↔
     (totalAssets false x.assetsA>totalAssets false x.assetsB ∧ v=x.left) ∨
     (totalAssets false x.assetsA<totalAssets false x.assetsB ∧ v=x.right) ∨
     (totalAssets false x.assetsA=totalAssets false x.assetsB ∧ v=equalAssets x.left x.right) := by
  cases a : x.left <;> cases b : x.right <;>
     simp [newComponents,merger,a,b,largestDate,equalAssets] <;> grind

structure AuditGroups where
  elected : List BookAsset
  omitted : List BookAsset
  monthElection : Nat
  properJoiningMonth : Nat
  determinationStands : Bool
  deriving Repr,ToJson,FromJson

def auditProvesGroup (x : AuditGroups) : Option (Bool × Nat) :=
  let found := electAudit (totalAssets true x.elected) (totalAssets true x.omitted)
                            x.monthElection (!x.determinationStands)
  found.map (fun s => if s=.current x.monthElection then (true,x.monthElection)
                      else (false,x.properJoiningMonth))

theorem withdrawn_cannot_deem (x : AuditGroups) (v : Option (Bool × Nat)) :
   some (auditProvesGroup x)=some v ↔
      (¬x.determinationStands ∧ v=none) ∨ (x.determinationStands ∧
      ((totalAssets true x.omitted<totalAssets true x.elected ∧ v=some (true,x.monthElection)) ∨
       (totalAssets true x.elected≤totalAssets true x.omitted ∧ v=some (false,x.properJoiningMonth)))) := by
   cases e : x.determinationStands <;>
      by_cases h : totalAssets true x.omitted<totalAssets true x.elected <;>
      simp [auditProvesGroup,electAudit,e,h,merger] <;> grind

def componentExample (right : EdgeState) : Attachment :=
   ⟨[⟨500,true,true,false,true⟩,⟨600,true,true,true,true⟩],
     [⟨500,true,true,false,true⟩],.current 10,right⟩

def discovered (taxable : Bool) : AuditGroups :=
   ⟨[⟨500,true,true,false,true⟩,⟨1,true,taxable,false,true⟩],
     [⟨500,true,true,false,true⟩],10,50,true⟩
end TaxLaw.CompanyGroupLaw
