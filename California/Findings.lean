import California.Punctuation
import California.Snapshot

namespace California.Code
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
theorem paren_0 : Imbalance snapshot (24, 19) 19 "RTC1603.20071951" (1) :=
  of_excess (text := "I certify (or declare) un" ++ "der penalty of perjury un" ++ "der the laws of the State" ++ " of California that the f" ++ "oregoing and all informat" ++ "ion hereon, including any" ++ " accompanying statements " ++ "or documents, is true, co" ++ "rrect, and complete to th" ++ "e best of my knowledge an" ++ "d belief and that I am (1" ++ ") the owner of the proper" ++ "ty or the person affected" ++ " (i.e., a person having a" ++ " direct economic interest" ++ " in the payment of the ta" ++ "xes on that property—“The" ++ " Applicant,” (2) an agent" ++ " authorized by the applic" ++ "ant under Item 2 of this " ++ "application, or (3) an at" ++ "torney licensed to practi" ++ "ce law in the State of Ca" ++ "lifornia, State Bar No. _" ++ "___, who has been retaine" ++ "d by the applicant and ha" ++ "s been authorized by that" ++ " person to file this appl" ++ "ication.") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
theorem paren_1 : Imbalance snapshot (38, 14) 2 "RTC17144.5.202523121" (4) :=
  of_excess (text := "(b) Section 108(h)(2) of " ++ "the Internal Revenue Code" ++ " is modified by substitut" ++ "ing the phrase “(within t" ++ "he meaning of section 163" ++ "(h)(3)(B), applied by sub" ++ "stituting ‘$800,000\n\t\t\t\t\t" ++ "\t($400,000’ for ‘$1,000,0" ++ "00 ($500,000’ in clause (" ++ "ii) thereof)” for the phr" ++ "ase “(within the meaning " ++ "of section 163(h)(3)(B), " ++ "applied by substituting ‘" ++ "$2,000,000 ($1,000,000’ f" ++ "or ‘$1,000,000 ($500,000’" ++ " in clause (ii) thereof)”" ++ " contained therein.") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
theorem paren_2 : Imbalance snapshot (80, 4) 2 "RTC19772.201686288" (2) :=
  of_excess (text := "(2) The penalty amounts i" ++ "n Section 6707A(b)(2)(A) " ++ "of the Internal Revenue C" ++ "ode are modified by subst" ++ "ituting “$30,000 ($15,000" ++ "” for “$200,000 ($100,000" ++ ".”") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
theorem paren_3 : Imbalance snapshot (80, 4) 3 "RTC19772.201686288" (2) :=
  of_excess (text := "(3) The penalty amounts i" ++ "n Section 6707A(b)(2)(B) " ++ "of the Internal Revenue C" ++ "ode are modified by subst" ++ "ituting “$15,000 ($5,000”" ++ " for “$50,000 ($10,000.”") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
theorem paren_4 : Imbalance snapshot (80, 4) 4 "RTC19772.201686288" (2) :=
  of_excess (text := "(4) The penalty amounts i" ++ "n Section 6707A(b)(3) of " ++ "the Internal Revenue Code" ++ ", relating to minimum pen" ++ "alty, are modified by sub" ++ "stituting “$2,500 ($1,250" ++ "” for “$10,000 ($5,000.”") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
theorem paren_5 : Imbalance snapshot (103, 8) 26 "RTC23663.2011296282" (1) :=
  of_excess (text := "(4) The Franchise Tax Boa" ++ "rd may issue any regulati" ++ "ons necessary to implemen" ++ "t the purposes of\n\t\t\t\t\t t" ++ "his section, including an" ++ "y regulations necessary t" ++ "o specify the treatment o" ++ "f any assignment that doe" ++ "s not comply with the req" ++ "uirements of this section" ++ " (including, for example," ++ " where the taxpayer and e" ++ "ligible assignee are not " ++ "properly treated as membe" ++ "rs of the same combined r" ++ "eporting group on any of " ++ "the dates specified in pa" ++ "ragraph (3) of subdivisio" ++ "n (b).") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
theorem paren_6 : Imbalance snapshot (108, 13) 1 "RTC24309.5.199832278" (1) :=
  of_excess (text := "(a) Section 110(b) of the" ++ " Internal Revenue Code is" ++ " modified by substituting" ++ " the phrase “(including f" ++ "or purposes of paragraph " ++ "(2) of subdivision (e) of" ++ " Section 24349)” for the " ++ "phrase “(including for pu" ++ "rposes of Section 168(i)(" ++ "8)(B).”") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
theorem paren_7 : Imbalance snapshot (110, 21) 8 "RTC24354.1.2000862135" (1) :=
  of_excess (text := "(2) For purposes of parag" ++ "raph (1), a building or s" ++ "tructure shall be conside" ++ "red to be residential ren" ++ "tal property for any taxa" ++ "ble year only if 80 perce" ++ "nt or more of the gross r" ++ "ental income from such bu" ++ "ilding or structure for s" ++ "uch year is rental income" ++ " from dwelling units (wit" ++ "hin the meaning of paragr" ++ "aph (3) of subdivision (c" ++ ") of Section 24354.2. For" ++ " purposes of the precedin" ++ "g sentence, if any portio" ++ "n of such building\n\t\t\t\t\t\t" ++ "or structure is occupied " ++ "by the taxpayer, the gros" ++ "s rental income from such" ++ " building or structure sh" ++ "all include the rental va" ++ "lue of the portion so occ" ++ "upied.") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
theorem paren_8 : Imbalance snapshot (118, 14) 0 "RTC24942.20023558" (1) :=
  of_excess (text := "(a) No gain or loss shall" ++ " be recognized to a corpo" ++ "ration on the receipt of " ++ "money or other property i" ++ "n exchange for stock (inc" ++ "luding treasury stock) of" ++ " that corporation. No gai" ++ "n or loss shall be recogn" ++ "ized by a corporation wit" ++ "h respect to any lapse or" ++ " acquisition of an option" ++ ", or with respect to a se" ++ "curities futures contract" ++ " (as defined in Section 1" ++ "234B of the Internal Reve" ++ "nue Code, to buy or sell " ++ "its stock (including trea" ++ "sury stock).") (by rfl) (by
    simp only [excess_append]
    decide +kernel)
end California.Code
