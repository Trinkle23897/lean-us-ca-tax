import TaxLaw.FamilyGifts
namespace TaxLaw.Succession
open Lean SourceReading

structure PairGift where
  localKey : Nat
  giftsA : List (Wealth.Kind × Nat)
  giftsB : List (Wealth.Kind × Nat)
  deriving Repr, ToJson, FromJson
def giftSum (t : PairGift) (a after : Bool) :=
  Wealth.total ⟨t.localKey,.nonSpouse,if a then t.giftsA else t.giftsB⟩ after
def groupCents (half a after : Bool) (t : PairGift) :=
  if half then 50*(giftSum t true after+giftSum t false after) else 100*giftSum t a after
def netGroup (divide partA : Bool) (s : PairGift) :=
  annualNetCents (groupCents divide partA false s) (groupCents divide partA true s)
theorem assigned_once (k future : Bool) (x : PairGift) :
    groupCents k true future x + groupCents k false future x =
      100*(giftSum x true future +giftSum x false future) := by
  cases k <;> simp [groupCents] <;> omega

-- Form 709 Schedule A filing exceptions for an effective split.
def soleFiler (x : List PairGift) (a : Bool) :=
  let gave := fun z => giftSum z a false
  let other := fun z => giftSum z (!a) false
  x.any (fun z => gave z > 0) &&
    x.all (fun z => giftSum z true true == 0 && giftSum z false true == 0 && gave z ≤ 38000) &&
   (x.all (fun z => other z == 0) ||
      (x.any (fun z => gave z > 19000) &&
       x.all (fun z => other z == 0 || (other z ≤ 19000 && gave z == 0))))
structure TwoDonors where
  onlyGiftsToThirdPartiesWhileMarriedNoGSTOrSpecialPowers : Bool
  a : CreditGift
  b : CreditGift
  consent : Signatures
  allDonees : List PairGift
  deriving Repr, ToJson, FromJson
structure Bill where
  needsSeparateForm709 : Bool
  taxBaseCents : Nat
  creditAppliedCents : Nat
  giftTaxCents : Nat
  deriving Repr, DecidableEq, ToJson
def assignedBill (p : TwoDonors) (a : Bool) : Bill :=
  let v := if a then p.a else p.b
  let split := splitConsent p.consent
  let net := (p.allDonees.map (netGroup split a)).sum
  let tax := GST.giftDifference (100*v.taxableInPriorPeriods) net
  let credit := giftCredit v tax
  ⟨net > 0 || (split && !soleFiler p.allDonees (!a)),net,credit,tax-credit⟩
structure TwoBills where
  a : Bill
  b : Bill
  splitAndJointLiability : Bool
  californiaGiftCents : Nat
  owedOnceCents : Nat
  deriving DecidableEq, Repr, ToJson
def verifyAllowance (a : CreditGift) :=
  a.citizenOrDomiciled && a.usedReratedCents ≤ Wealth.tentativeCents a.taxableInPriorPeriods
def jointDonors (p : TwoDonors) : Except String TwoBills := do
  if !p.onlyGiftsToThirdPartiesWhileMarriedNoGSTOrSpecialPowers ||
     !verifyAllowance p.a || !verifyAllowance p.b ||
      (p.allDonees.map (·.localKey)).eraseDups.length != p.allDonees.length ||
      (splitConsent p.consent && p.allDonees.all
       (fun t => groupCents true true false t == 0 && groupCents true true true t == 0)) then
     throw "Use one entry per donee, two domestic donors, validated prior credit and exclusively qualifying outright or trust gifts to third parties. No GST, charity, special deductions or powers."
  let a := assignedBill p true
  let b := assignedBill p false
  return ⟨a,b,splitConsent p.consent,0,a.giftTaxCents+b.giftTaxCents⟩
def giftPair (amount : Nat) (split := true) (sameChild := false) (future := false) : TwoDonors :=
  let paidOut : CreditGift := ⟨true,0,554180000,0,13990000⟩
  let v := [(Wealth.Kind.present,15000)]
  ⟨true,paidOut,⟨true,0,0,0,0⟩,⟨true,split,true,true,false,false⟩,
    [⟨1,[(if future then .future else .present,amount),(.medicalDirect true,100000)],
        if sameChild then v else []⟩,⟨2,[],if sameChild then [] else v⟩]⟩
end TaxLaw.Succession
