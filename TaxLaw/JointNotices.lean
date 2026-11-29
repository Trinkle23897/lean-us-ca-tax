import TaxLaw.ApplyConclusion
namespace TaxLaw.JointCondition
open Lean
def serviceCenter : Proposition :=
  ⟨.onlyIf,"Employment-related expenses described in subparagraph (A) which are incurred for services provided outside the taxpayer’s household by a dependent care center (as defined in subparagraph (D)) shall be taken into account",true,[17, 18]⟩

def separateCarer : Proposition :=
  ⟨.ifBefore,"such individual shall not be considered as married.",true,[38, 41]⟩

def custodial : Proposition :=
  ⟨.ifBefore,"in the case of any taxable year beginning in such calendar year, such child shall be treated as a qualifying individual described in subparagraph (A) or (B) of subsection (b)(1) (whichever is appropriate) with respect to the custodial parent (as defined in section 152(e)(4)(A)), and shall not be treated as a qualifying individual with respect to the noncustodial parent.",true,[44, 45]⟩

def careInformation : Proposition :=
  ⟨.unlessAfter,"No credit shall be allowed under subsection (a) for any amount paid to any person",false,[54, 55]⟩

def coupleSale : Proposition :=
  ⟨.ifAfter,"Paragraph (1) shall be applied by substituting “$500,000” for “$250,000”",true,[4, 5, 6]⟩

def incompleteHome : Proposition :=
  ⟨.ifAfter,"This subsection shall apply to any sale or exchange",true,[30, 33]⟩

def dependentID : Proposition :=
  ⟨.unlessAfter,"(ii) For taxable years beginning on or after January 1, 2018, a credit shall not be allowed under paragraph (1) with respect to any individual",false,[7, 8]⟩

def rental : Proposition :=
  ⟨.ifAndOnlyIf,"The rental to others of real property located in an empowerment zone shall be treated as a qualified business",true,[24, 25]⟩

def spinEligibility : Proposition :=
  ⟨.ifBefore,"then no gain or loss shall be recognized to (and no amount shall be includible in the income of) such shareholder or security holder on the receipt of such stock or securities.",true,[1, 5, 6, 7]⟩

def activeFive : Proposition :=
  ⟨.ifAndOnlyIf,"For purposes of paragraph (1), a corporation shall be treated as engaged in the active conduct of a trade or business",true,[30, 31, 32, 33]⟩

def courtPlan : Proposition :=
  ⟨.ifAndOnlyIf,"In applying paragraph (1)(G), a transfer of the assets of a corporation shall be treated as made in a title 11 or similar case",true,[38, 39]⟩

def byDeath : Proposition :=
  ⟨.ifAndOnlyIf,"For purposes of this section, an interest in property shall be considered as passing from the decedent to any person",false,[49, 50, 51, 52, 53, 54, 55]⟩

def vetContinuing : Proposition :=
  ⟨.unlessAfter,"(b) A claim for the disabled veterans’ property tax exemption filed by a qualified claimant, once granted, shall remain in continuous effect",false,[6, 7, 11, 12, 13]⟩

def nonprofitShop : Proposition :=
  ⟨.ifAfter,"(a) Any qualified organization is a consumer of, and shall not be considered a retailer of, tangible personal property",true,[1, 2, 3, 4]⟩

def boatOwned : Proposition :=
  ⟨.ifAfter,"(a) There are exempted from the taxes imposed by this part the gross receipts from the sale of and the storage, use, or other consumption in this state of watercraft and any sales of tangible personal property becoming a component part of that watercraft in the course of constructing, repairing, cleaning, altering, or improving the same, and charges made for labor and services rendered in respect to that constructing, repairing, cleaning, altering, or improving,",false,[1, 2, 3]⟩

def boatLeased : Proposition :=
  ⟨.ifAfter,"(a) There are exempted from the taxes imposed by this part, the gross receipts from the sale of and the storage, use, or other consumption in this state of watercraft which are leased, or are sold to persons for the purpose of leasing, and any sales of tangible personal property becoming a component part of such watercraft in the course of constructing, repairing, cleaning, altering, or improving the same, and charges made for labor and services rendered in respect to such constructing, repairing, cleaning, altering, or improving,",false,[1, 2, 3]⟩

def excisePaid : Proposition :=
  ⟨.ifAfter,"(b) A person is qualified for purposes of this section",true,[2, 3, 4]⟩
end TaxLaw.JointCondition
