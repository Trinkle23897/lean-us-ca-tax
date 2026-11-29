import TaxLaw.RentAndWagesApplied
namespace TaxLaw.StateCreditLaw
open Lean
open RetirementLaw (fromStep unlessError)

def PostedHome (x : HistoricOwner) (v : RestoredForms) :=
   let site := homeDetails x
   ∃ p, Gives .privateSite (.project site) (.project p) ∧
       Gives .preservation (.annual ⟨site.site,2025⟩) (.annual (v.usCreditCents,0)) ∧
       v.usCreditCents=0 ∧ v.caBasisReduction=p.reduceBasis ∧
       v.caCredit.used+v.caCredit.carried+v.caCredit.expired=p.claimed.earned ∧
       Personal.calculate (wagesB x.salary p.claimed.earned)=.ok v.owner

theorem applied_preservation (x : HistoricOwner) (v : RestoredForms)
   (ok : homeTax x=.ok v) : PostedHome x v := by
  unfold homeTax at ok
  obtain ⟨h,next⟩:=unlessError _ _ _ ok
  have us := owner_home_no_us_investment x (by simpa using h)
  cases ca : caHistory false false (homeDetails x) with
  | none => simp [ca] at next
  | some state =>
     simp only [ca] at next
     obtain ⟨forms,posted,after⟩:=fromStep _ _ next
     split at after
     · contradiction
     cases after
     refine ⟨state,?_,?_,?_,rfl,(conserved ..).1,posted⟩
     · rw [entered]
       change (caHistory false false (homeDetails x)).map Reply.project=some (Reply.project state)
       rw [ca];rfl
     · rw [entered]
       change some (Reply.annual (rehabAnnual _))=some (Reply.annual ((rehabAnnual _).1,0))
       simp only [us]
     · simp only [us]

def OneChannel (r : Incentives.Filed) :=
   (r.salesUsed=0 ∧ r.salesCash=0 ∧ r.salesUnclaimed=0) ∨
   (r.incomeUsed=0 ∧ r.periodic=none ∧ r.periodicRefundCents=0 ∧ r.incomeCarryRegular=0)

theorem separately_settled (x : Incentives.Show) (v : Incentives.Filed)
    (ok : Incentives.filing x=.ok v) : OneChannel v ∧ v.issued=x.production.certified := by
   unfold Incentives.filing at ok
   obtain ⟨_,next⟩ := unlessError _ _ _ ok
   cases h : x.route with
   | income =>
      simp only [h] at next
      cases next
      exact ⟨.inl ⟨rfl,rfl,rfl⟩,rfl⟩
   | sales =>
      simp only [h,Incentives.filmSales2025] at next
      cases next
      exact ⟨.inr ⟨rfl,rfl,rfl,rfl⟩,rfl⟩
   | periodic edition =>
      simp only [h] at next
      obtain ⟨_,a⟩:=unlessError _ _ _ next
      obtain ⟨_,b⟩:=unlessError _ _ _ a
      cases b
      exact ⟨.inl ⟨rfl,rfl,rfl⟩,rfl⟩

def PostedFilm (x : ScreenOwner) (v : ProductionForms) :=
    Gives .fourth (.production x.certificate) (.production v.election.issued) ∧
    Personal.calculate (productionInput x v.election)=.ok v.owner ∧
    OneChannel v.election ∧ v.owner.california.creditsUsed.belowTMT=v.election.incomeUsed ∧
    v.owner.california.otherRefundable=(v.election.periodicRefundCents+50)/100 ∧
    v.stateSalesAfterCashAndOffsets+v.election.salesUsed+v.election.salesCash=
      x.paidQualifiedSales+x.offsetQualifiedSales

theorem certificate_on_one_channel (x : ScreenOwner) (v : ProductionForms)
    (ok : filmOwner x=.ok v) : PostedFilm x v := by
   unfold filmOwner at ok
   obtain ⟨h,start⟩:=unlessError _ _ _ ok
   obtain ⟨old,_,after⟩:=fromStep _ _ start
   obtain ⟨b,rule,credited⟩:=fromStep _ _ after
   obtain ⟨form,posted,done⟩:=fromStep _ _ credited
   obtain ⟨bounds,result⟩:=unlessError _ _ _ done
   cases result
   obtain ⟨exclusive,id⟩:=separately_settled _ _ rule
   have certified : screenGrant .fourth x.certificate=some b.issued := by
      simp [isolatedOwner,electionAmount] at h id; grind
   simp [balancedElection] at bounds
   refine ⟨?_,posted,exclusive,?_,?_,?_⟩
   · rw [entered]
     change (screenGrant .fourth x.certificate).map Reply.production=some (Reply.production b.issued)
     rw [certified];rfl
   all_goals dsimp;grind
end TaxLaw.StateCreditLaw
