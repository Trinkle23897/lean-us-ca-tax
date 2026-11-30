import TaxLaw.SingleReferencePolicy

namespace TaxLaw.SingleDecisionsLaw
open Lean SectionRule
open CodeConstructionLaw (readPlan Plan Judgments)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

private def scope17062_3 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17062.3@RTC17062.3.20252319/0", "4f5724353b38ce2fcf48efa6262e0f9528f964d67f31bda81dd5c1bae22b89f5"⟩,
   ⟨"US:56A", "dd08bf77514b9991dc3980c6a97101cb7c53910a89db89be6ae9988deb2c3780"⟩,
   "Section 56A of the Internal Revenue Code, relating to adjusted financial statement income, shall not apply.",
   ⟨.inr "17062.3@RTC17062.3.20252319/0", ⟨"56A", []⟩, .california "" "adjusted financial statement income" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17062_5 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17062.5@RTC17062.5.199832215/0", "042bade9c1091b1ec52d2b1a8772c619c0e85fbdabe78463941c56978d7f60d4"⟩,
   ⟨"US:55/b/3", "b5e14a0ae6d6991ee3c409a6cfdf8bfc63d69f6025428b2f603f06cf67da6eb3"⟩,
   "Section 55(b)(3) of the Internal Revenue Code, relating to maximum rate of tax on net capital gain of noncorporate taxpayers, shall not apply.",
   ⟨.inr "17062.5@RTC17062.5.199832215/0", ⟨"55", [⟨"subsection", "b"⟩, ⟨"paragraph", "3"⟩]⟩, .california "" "maximum rate of tax on net capital gain of noncorporate taxpayers" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17083 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17083@RTC17083.199998714/0", "4b6c4c8748688cdb646619e096da18d3d66303c0f5f9d8f364ad72e9d10587ef"⟩,
   ⟨"US:85", "91bb166f12660b8bf344e734bd7c4f72ff6c10909a77304c3cf8aac1ce566132"⟩,
   "Section 85 of the Internal Revenue Code, relating to unemployment compensation, shall not apply.",
   ⟨.inr "17083@RTC17083.199998714/0", ⟨"85", []⟩, .california "" "unemployment compensation" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17131_5 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17131.5@RTC17131.5.20056917.6/0", "f3de2d3ef9bc707e1897e316e49da7687b9499ae9cf50d53df51bd68617ac275"⟩,
   ⟨"US:125/d/2/D", "c88422cbc7e25b6930eee0d16732258f4937452cfd3b535f66fb35ac3bc9b6e1"⟩,
   "Section 125(d)(2)(D) of the Internal Revenue Code, relating to the exception for health savings accounts, shall not apply.",
   ⟨.inr "17131.5@RTC17131.5.20056917.6/0", ⟨"125", [⟨"subsection", "d"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "D"⟩]⟩, .california "" "the exception for health savings accounts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17139_6 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17139.6@RTC17139.6.200569112/0", "ff6799fb5d97eca8d2d610550dcb93daf885988087aae30c97fe97cba3d04630"⟩,
   ⟨"US:139A", "7e8c72438d0db981c2e7b5dc853450584406b9686290d8335c64e69008c08850"⟩,
   "Section 139A of the Internal Revenue Code, relating to federal subsidies for prescription drug plans, shall not apply.",
   ⟨.inr "17139.6@RTC17139.6.200569112/0", ⟨"139A", []⟩, .california "" "federal subsidies for prescription drug plans" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17149_2 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17149.2@RTC17149.2.202523123/0", "e8f9fc6121c067945158f8ed134e3f6998d1ed05f49351af5ab0e6c7a7ece094"⟩,
   ⟨"US:132/g/2", "31fbbd54e922b0b58b36f6b1a7d5d9d5fb2e67362ecd7647bd54ec44adb9f377"⟩,
   "Section 132(g)(2) of the Internal Revenue Code, relating to qualified moving expense reimbursement suspension for taxable years 2018 to 2025, shall not apply.",
   ⟨.inr "17149.2@RTC17149.2.202523123/0", ⟨"132", [⟨"subsection", "g"⟩, ⟨"paragraph", "2"⟩]⟩, .california "" "qualified moving expense reimbursement suspension for taxable years 2018 to 2025" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17201_6 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17201.6@RTC17201.6.202523129/0", "45ff541685376af9070204b169d8e85313fd545c001ffa4e3b162e9521ad3d3c"⟩,
   ⟨"US:199A", "18b105451e9f710751c29b2c89afb08f27452393fbb5d1971d47eb89e851ae87"⟩,
   "Section 199A of the Internal Revenue Code, relating to qualified business income, shall not apply.",
   ⟨.inr "17201.6@RTC17201.6.202523129/0", ⟨"199A", []⟩, .california "" "qualified business income" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17215_1 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17215.1@RTC17215.1.200569126.5/0", "c4f323b790d4c23626f907405bafcb2e66c52778c8e17d86b1803675ce304a57"⟩,
   ⟨"US:220/f/5", "8f3d2725e65744cf01c30381d4c67884290b9fd12c8ad065ac4912ea67e51d60"⟩,
   "Section 220(f)(5) of the Internal Revenue Code, relating to rollover contributions, shall not apply.",
   ⟨.inr "17215.1@RTC17215.1.200569126.5/0", ⟨"220", [⟨"subsection", "f"⟩, ⟨"paragraph", "5"⟩]⟩, .california "" "rollover contributions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17250_2 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17250.2@RTC17250.2.202523138/0", "fa7b85bdda0c3b2793ecaa3a06500f99fbaac4c0c9deee9c78ca7bc40814551e"⟩,
   ⟨"US:170/p", "3986f2cf00318dc4e173f758751a6e9a62a40394c72c4b779be164289a2d0ddd"⟩,
   "Section 170(p) of the Internal Revenue Code, relating to special rule for taxpayers who do not elect to itemize deductions, shall not apply.",
   ⟨.inr "17250.2@RTC17250.2.202523138/0", ⟨"170", [⟨"subsection", "p"⟩]⟩, .california "" "special rule for taxpayers who do not elect to itemize deductions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17275_2 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17275.2@RTC17275.2.20101425/0", "e7ad54a20361ed979fcad7aa62dd1665e89411c413abab3358580038d28406b4"⟩,
   ⟨"US:170/e/3/C", "ea914a6519c21c8da9d17843a228a3d4d8069271903e8ee1065fb5058ff51f0c"⟩,
   "Section 170(e)(3)(C) of the Internal Revenue Code, relating to special rule for contributions of food inventory, shall not apply.",
   ⟨.inr "17275.2@RTC17275.2.20101425/0", ⟨"170", [⟨"subsection", "e"⟩, ⟨"paragraph", "3"⟩, ⟨"subparagraph", "C"⟩]⟩, .california "" "special rule for contributions of food inventory" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17553 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17553@RTC17553.199998740/0", "ce1a3f3a9589ffc34c0c3887737f438c86476836ca0b3624e22e74912d0e76b2"⟩,
   ⟨"US:454/c", "8958c169398df0216e1b04b28da4ce6db5ee9b2ab0e5b08c2df33e7ea4b0e02a"⟩,
   "Section 454(c) of the Internal Revenue Code, relating to matured United States Savings Bonds, shall not apply.",
   ⟨.inr "17553@RTC17553.199998740/0", ⟨"454", [⟨"subsection", "c"⟩]⟩, .california "" "matured United States Savings Bonds" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17732 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17732@RTC17732.199998746/0", "a0934b561adf71dd256b80377c96d8b3942c7c03226846edceac8d68ec6f1399"⟩,
   ⟨"US:642/b", "3fe3b810999182326d8feef8985cf40721da2c611682d5a4bf8ae73147da3282"⟩,
   "Section 642(b) of the Internal Revenue Code, relating to deduction for personal exemption, shall not apply.",
   ⟨.inr "17732@RTC17732.199998746/0", ⟨"642", [⟨"subsection", "b"⟩]⟩, .california "" "deduction for personal exemption" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17734_6 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17734.6@RTC17734.6.200569137.6/0", "678930dacb8dc647954690ecca4af016fc404ee088a46c69566c6722d5c2fc94"⟩,
   ⟨"US:646", "862fb2f8f4c0fc021b8b641bc1cec6c5318cd108583d57f2dfb68026f5156e4a"⟩,
   "Section 646 of the Internal Revenue Code, relating to tax treatment of electing Alaska Native Settlement Trusts, shall not apply.",
   ⟨.inr "17734.6@RTC17734.6.200569137.6/0", ⟨"646", []⟩, .california "" "tax treatment of electing Alaska Native Settlement Trusts" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17760 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17760@RTC17760.200569138/0", "f5fc374e7f4fadbadf92be757b94cb338a943cbc8ec8f4b7c152f9694dec619c"⟩,
   ⟨"US:684", "0f6f99691d451d9eec62edd486822e210cce652e81d1913e8ddbf5389d93a140"⟩,
   "Section 684 of the Internal Revenue Code, relating to recognition of gain on certain transfers to certain foreign trusts and estates, shall not apply.",
   ⟨.inr "17760@RTC17760.200569138/0", ⟨"684", []⟩, .california "" "recognition of gain on certain transfers to certain foreign trusts and estates" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17856 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17856@RTC17856.200318514/0", "ac95d7194653870906d4a384a6858f8bd9a3d4de682ef5f34cce97a8ff89686d"⟩,
   ⟨"US:751/d/3", "c06c9d03f8d0a3058e6a8bb5ea471ae0ff8dc81dbae242486d448a5fedcaa45a"⟩,
   "Section 751(d)(3) of the Internal Revenue Code, relating to appreciated inventory items subject to tax as a gain on foreign investment company stock, does not apply.",
   ⟨.inr "17856@RTC17856.200318514/0", ⟨"751", [⟨"subsection", "d"⟩, ⟨"paragraph", "3"⟩]⟩, .california "" "appreciated inventory items subject to tax as a gain on foreign investment company stock" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17857 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:17857@RTC17857.199998750/0", "725443371819dc051fc48526dffd4653b3053741a80c3333b7ea4d3fc4c9fd68"⟩,
   ⟨"US:751/e", "0b7f844199884b4325c6be384cb8ca377c8b02bbe2035642d2a795032fb4d050"⟩,
   "Section 751(e) of the Internal Revenue Code, relating to the limitation on tax attributable to deemed sales of Section 1248 stock, shall not apply.",
   ⟨.inr "17857@RTC17857.199998750/0", ⟨"751", [⟨"subsection", "e"⟩]⟩, .california "" "the limitation on tax attributable to deemed sales of Section 1248 stock" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope18038 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:18038@RTC18038.200318520/0", "6570552b05bf2ae8f0b06377f373469d7b3a3c3290f0cf9fed5155e9d357a471"⟩,
   ⟨"US:1040", "b3ec5a08047110fc49a3c8fcdc1ab60c822c8c9f33bbabde2923b16e9dec79db"⟩,
   "Section 1040 of the Internal Revenue Code, relating to transfer of certain real property, does not apply.",
   ⟨.inr "18038@RTC18038.200318520/0", ⟨"1040", []⟩, .california "" "transfer of certain real property" true, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope18045 : Incorporation.Directive := .deny .individual
  ⟨⟨"CA:18045@RTC18045.202523161/0", "8e45298912767f62d225b6ad5b9c4d0ba46dddba3ed463c03c305be00907f22a"⟩,
   ⟨"US:1061", "f38c140416de8c42245216e66d64e32dcc581d80e3e6cb8f97f80ded72510923"⟩,
   "Section 1061 of the Internal Revenue Code, relating to partnership interests held in connection with performance of services, shall not apply.",
   ⟨.inr "18045@RTC18045.202523161/0", ⟨"1061", []⟩, .california "" "partnership interests held in connection with performance of services" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope23456_5 : Incorporation.Directive := .deny .corporation
  ⟨⟨"CA:23456.5@RTC23456.5.202523182/0", "60d267e7a9d378921e81c8fd819d208d9c3d27b503b87ad043410e130d45f254"⟩,
   ⟨"US:56A", "dd08bf77514b9991dc3980c6a97101cb7c53910a89db89be6ae9988deb2c3780"⟩,
   "Section 56A of the Internal Revenue Code, relating to adjusted financial statement income, shall not apply.",
   ⟨.inr "23456.5@RTC23456.5.202523182/0", ⟨"56A", []⟩, .california "" "adjusted financial statement income" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope24343_7 : Incorporation.Directive := .deny .corporation
  ⟨⟨"CA:24343.7@RTC24343.7.20023548/0", "ada4b007f68aa6c96451b73809aaa47678303e94c30c83ba8181c9139ca094a0"⟩,
   ⟨"US:162/k/2/A/ii", "42fff6db888c1cc12f419a134d7e7612487bbcdb975c44b5fd2cfa44d4f59414"⟩,
   "Section 162(k)(2)(A)(ii) of the Internal Revenue Code shall not apply.",
   ⟨.inr "24343.7@RTC24343.7.20023548/0", ⟨"162", [⟨"subsection", "k"⟩, ⟨"paragraph", "2"⟩, ⟨"subparagraph", "A"⟩, ⟨"clause", "ii"⟩]⟩, .california "" "" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope24661_6 : Incorporation.Directive := .deny .corporation
  ⟨⟨"CA:24661.6@RTC24661.6.2025231112/0", "9e92a9b69f9aa3d5fc7d951054f6464f26243379465d9aee78d2b8d2e1823490"⟩,
   ⟨"US:451/k", "c7d74406b54daeb52a8667fa8be5de1b54278a112cf65145c3f21d7a425d9329"⟩,
   "Section 451(k) of the Internal Revenue Code, relating to special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy, shall not apply.",
   ⟨.inr "24661.6@RTC24661.6.2025231112/0", ⟨"451", [⟨"subsection", "k"⟩]⟩, .california "" "special rule for sales or dispositions to implement Federal Energy Regulatory Commission or state electric restructuring policy" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope24873 : Incorporation.Directive := .deny .corporation
  ⟨⟨"CA:24873@RTC24873.199269826/0", "994249337aa957da30efc93472c4d7e8e0033448f595bade039486526a83d455"⟩,
   ⟨"US:860F/a", "1aaaffc331f2b31c3c2dcfa90000121c8cfb45d993532e3298c9179903c38aff"⟩,
   "Section 860F(a) of the Internal Revenue Code, relating to the 100 percent tax on prohibited transactions, shall not apply.",
   ⟨.inr "24873@RTC24873.199269826/0", ⟨"860F", [⟨"subsection", "a"⟩]⟩, .california "" "the 100 percent tax on prohibited transactions" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope24954_1 : Incorporation.Directive := .deny .corporation
  ⟨⟨"CA:24954.1@RTC24954.1.1998322101/0", "190ab7e060ff1e29343aa95c58acb91a7fa511c696c883b5777470f4a9410a18"⟩,
   ⟨"US:1042/g", "2440c1d0f0159ffb0e9f4ae0129cb4d20cce0b6821627c45e3806b511d765036"⟩,
   "Section 1042(g) of the Internal Revenue Code, relating to application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives, shall not apply.",
   ⟨.inr "24954.1@RTC24954.1.1998322101/0", ⟨"1042", [⟨"subsection", "g"⟩]⟩, .california "" "application of section to sales of stock in agricultural refiners and processors to eligible farm cooperatives" false, "", ""⟩,
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private def scope17020_13 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17020.13@RTC17020.13.19938776/0", "d82777f2109f45495792d3f3316cb5ae74da8c29f334f6877192612c242fd32a"⟩, .individual, ⟨"", .specific "7701" ["k"] none, "treatment of certain amounts paid to charity", false⟩,
   "Section 7701(k) of the Internal Revenue Code, relating to treatment of certain amounts paid to charity, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17020_7 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17020.7@RTC17020.7.19938772/0", "0151bf7c652339049737c976d431e14b8a7d5ca2250aa1d0385e8607cb0761c6"⟩, .individual, ⟨"", .specific "7701" ["a", "46"] none, "determination of whether there is a collective bargaining agreement", false⟩,
   "Section 7701(a)(46) of the Internal Revenue Code, relating to determination of whether there is a collective bargaining agreement, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17020_8 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17020.8@RTC17020.8.19938773/0", "30d6007d22202addf277dc67fac05e7a37220b52f28f580315d89eab52224883"⟩, .individual, ⟨"", .specific "7701" ["e"] none, "treatment of certain contracts for providing services, etc.", false⟩,
   "Section 7701(e) of the Internal Revenue Code, relating to treatment of certain contracts for providing services, etc., shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17021_5 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17021.5@RTC17021.5.19938777/0", "8fa561fc5c68ecedd9ac491b7f7d4a8cc081ee9642e30e1126baf3e75d1b1845"⟩, .individual, ⟨"", .specific "7703" [] none, "determination of marital status", false⟩,
   "Section 7703 of the Internal Revenue Code, relating to determination of marital status, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17062_1 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17062.1@RTC17062.1.20252316/0", "db39322ce115764596542b0f745046b47214fb5223fdd74460eaaa81455d00cf"⟩, .individual, ⟨"For the purposes of this chapter, ", .branch "A" "VI", "alternative minimum tax", true⟩,
   "For the purposes of this chapter, Part VI of Subchapter A of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to alternative minimum tax, as it read on January 1, 2015, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17071 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17071@RTC17071.19999877/0", "a94c0117cbc0348decc88efcb8fedc79a78047e574e87fc5f093fe04190a9b94"⟩, .individual, ⟨"", .specific "61" [] none, "gross income defined", false⟩,
   "Section 61 of the Internal Revenue Code, relating to gross income defined, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17074 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17074@RTC17074.19999879/0", "82b2cd01e0737df39f19058a9414aca8de7c8df0059a16541236f91629adffd9"⟩, .individual, ⟨"", .specific "64" [] none, "ordinary income defined", false⟩,
   "Section 64 of the Internal Revenue Code, relating to ordinary income defined, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17075 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17075@RTC17075.199998710/0", "98d8dd06d48e4c0d1b37178f1e0d184c8fa585d37f8edf5d7a64331f919f5b0c"⟩, .individual, ⟨"", .specific "65" [] none, "ordinary loss defined", false⟩,
   "Section 65 of the Internal Revenue Code, relating to ordinary loss defined, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17081 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17081@RTC17081.19938735/0", "a6c9989a082469e267c0ae4ca5037a5940d500d82bf0fdf15c62e88ea92b33b3"⟩, .individual, ⟨"", .branch "B" "II", "items that are specifically included in gross income", false⟩,
   "Part II of Subchapter B of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to items that are specifically included in gross income, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17131 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17131@RTC17131.20056917/0", "0c9248e2a75d57f1eefee70e072ec2622037f6edfa459ddef5ac57ced18c9ee8"⟩, .individual, ⟨"", .branch "B" "III", "items that are specifically excluded from gross income", false⟩,
   "Part III of Subchapter B of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to items that are specifically excluded from gross income, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17671 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17671@RTC17671.199998745/0", "38217f50d0cf3fa7be666fd697b54c97c14a1c982649059f0eb530b58a565ac5"⟩, .individual, ⟨"", .specific "584" [] none, "common trust funds", false⟩,
   "Section 584 of the Internal Revenue Code, relating to common trust funds, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope17851 : Incorporation.Directive := .adopt
  ⟨⟨"CA:17851@RTC17851.199998747/0", "4ddbc3ed27d2fa9f8e3f2463a2b26e9a1a8c9c5e4ff66e932646b73a1593291a"⟩, .individual, ⟨"", .branch "K" "", "partners and partnerships", false⟩,
   "Subchapter K of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to partners and partnerships, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope18031 : Incorporation.Directive := .adopt
  ⟨⟨"CA:18031@RTC18031.199387327/0", "b1d9e4efd6691e15cb784253de4afbacafa3c7cb7f1e4ae5c6fae4a9e9c55fce"⟩, .individual, ⟨"", .branch "O" "", "gain or loss on disposition of property", false⟩,
   "Subchapter O of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to gain or loss on disposition of property, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope18151 : Incorporation.Directive := .adopt
  ⟨⟨"CA:18151@RTC18151.199387329/0", "d2d33e0a6a316fd237fc5561e21f2d0a6c903ea03679c9cda7101f504e91622b"⟩, .individual, ⟨"", .branch "P" "", "capital gains and losses", false⟩,
   "Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to capital gains and losses, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope23046 : Incorporation.Directive := .adopt
  ⟨⟨"CA:23046@RTC23046.199387734/0", "2b5003150e2c964d7384c9a5d89bc21906359ba36bd146e4dab26108616a2759"⟩, .corporation, ⟨"", .specific "7701" ["a", "46"] none, "determination of whether there is a collective bargaining agreement", false⟩,
   "Section 7701(a)(46) of the Internal Revenue Code, relating to determination of whether there is a collective bargaining agreement, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope23047 : Incorporation.Directive := .adopt
  ⟨⟨"CA:23047@RTC23047.199387735/0", "f78a47685e74d07e684fc125fe64b3a4bfacf03c30943b9c6d998e7bd78eadf3"⟩, .corporation, ⟨"", .specific "7701" ["e"] none, "treatment of certain contracts for providing services, etc.", false⟩,
   "Section 7701(e) of the Internal Revenue Code, relating to treatment of certain contracts for providing services, etc., shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope23049 : Incorporation.Directive := .adopt
  ⟨⟨"CA:23049@RTC23049.199387736/0", "a48ba9f504a42b7663fe48469d0fe8381d626dbee31947fe4ddb7103419464d4"⟩, .corporation, ⟨"", .specific "7701" ["h"] none, "motor vehicle operating leases", false⟩,
   "Section 7701(h) of the Internal Revenue Code, relating to motor vehicle operating leases, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope23800 : Incorporation.Directive := .adopt
  ⟨⟨"CA:23800@RTC23800.20032684/0", "3e8fc11955df66239749e49da511d2531e4aea26e6dc5fad433a59adfd766ae3"⟩, .corporation, ⟨"", .branch "S" "", "the tax treatment of “S corporations” and their shareholders", false⟩,
   "Subchapter S of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to the tax treatment of “S corporations” and their shareholders, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24329 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24329@RTC24329.20101466/0", "8fe5e06e95b076b13d706cece25967a3fc4c3b1a095c5df2b7b161bd39c63a8a"⟩, .corporation, ⟨"", .specific "139" [] none, "disaster relief payments", false⟩,
   "Section 139 of the Internal Revenue Code, relating to disaster relief payments, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24355 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24355@RTC24355.199761183/0", "0082377f9fae2f94f169557eb1a55f6db6305b5887c5019e5cb1ecfae5d85634"⟩, .corporation, ⟨"", .specific "167" ["f"] none, "treatment of property excluded from Section 197", false⟩,
   "Section 167(f) of the Internal Revenue Code, relating to treatment of property excluded from Section 197, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24369 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24369@RTC24369.199387749/0", "e565dc6e7cd68fd06753a8a9269c50a2c91f5889f889567b313b8ebcf83136d6"⟩, .corporation, ⟨"", .specific "175" [] none, "soil and water conservation expenditures", false⟩,
   "Section 175 of the Internal Revenue Code, relating to soil and water conservation expenditures, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24379 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24379@RTC24379.199387752/0", "f2cac94909dea4444e3200d04150edc27fc3cdd3b4f24930a77fa0c754a3d665"⟩, .corporation, ⟨"", .specific "83" [] none, "property transferred in connection with performance of services", false⟩,
   "Section 83 of the Internal Revenue Code, relating to property transferred in connection with performance of services, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24424 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24424@RTC24424.20023552/0", "7c93c23a664954279ffa079faf541a7a4888b4b129f71d640dcdcbd26437c3e2"⟩, .corporation, ⟨"", .specific "264" [] none, "certain amounts paid in connection with insurance contracts", false⟩,
   "Section 264 of the Internal Revenue Code, relating to certain amounts paid in connection with insurance contracts, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24427 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24427@RTC24427.201535932/0", "d356557bf4ae7f0cad2a9b196459d6b3a3ae2ecef23d936b18ff25f186189b29"⟩, .corporation, ⟨"", .specific "267" [] none, "losses, expenses, and interest with respect to transactions between related taxpayers", false⟩,
   "Section 267 of the Internal Revenue Code, relating to losses, expenses, and interest with respect to transactions between related taxpayers, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24429 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24429@RTC24429.199761189/0", "0d3adc10cdc4773b2fb3bcdf3e0a5f2ae36df27a72687563085d2f80d55aa24e"⟩, .corporation, ⟨"", .specific "276" [] none, "certain indirect contributions to political parties", false⟩,
   "Section 276 of the Internal Revenue Code, relating to certain indirect contributions to political parties, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24437 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24437@RTC24437.199387758/0", "23e109b0ab46694da3a1ff9eff776450c9a8e494f5c98722b727d0eaa847657c"⟩, .corporation, ⟨"", .specific "277" [] none, "deductions incurred by certain membership organizations in transactions with members", false⟩,
   "Section 277 of the Internal Revenue Code, relating to deductions incurred by certain membership organizations in transactions with members, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24443 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24443@RTC24443.20023553/0", "234e624123f0020b6d2bd9c39c28f1f0f1d70071a05292377a6e4587e2b8337e"⟩, .corporation, ⟨"", .specific "274" [] none, "the disallowance of certain entertainment, gift, travel, etc., expenses", false⟩,
   "Section 274 of the Internal Revenue Code, relating to the disallowance of certain entertainment, gift, travel, etc., expenses, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24661 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24661@RTC24661.1994124366/0", "e2ab56bfef81cb41ceb48decd6e0da3249cb5516b4293bd5d57fada99b0a7124"⟩, .corporation, ⟨"", .specific "451" [] none, "the general rule for taxable year of inclusion", false⟩,
   "Section 451 of the Internal Revenue Code, relating to the general rule for taxable year of inclusion, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24681 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24681@RTC24681.199387768/0", "ece7e3910768c48485caa0bae86adbcace9c2548cfc8a159a0cfb5ad1be5b9fb"⟩, .corporation, ⟨"", .specific "461" [] none, "the general rule for taxable year of deduction", false⟩,
   "Section 461 of the Internal Revenue Code, relating to the general rule for taxable year of deduction, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24682 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24682@RTC24682.199387769/0", "13d121c81cc6df6dbc4a4d34d1ee3e24ffda711a1d534baca75e7c7ce81961df"⟩, .corporation, ⟨"", .specific "464" [] none, "limitations on deductions for certain farming expenses", false⟩,
   "Section 464 of the Internal Revenue Code, relating to limitations on deductions for certain farming expenses, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24689 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24689@RTC24689.199387771/0", "c6f1ddaecbc90b970e410c1b2f8889b2e5b361db2b9d9fb5573bd7dde68f6879"⟩, .corporation, ⟨"", .specific "468" [] none, "special rules for mining and solid waste reclamation and closing costs", false⟩,
   "Section 468 of the Internal Revenue Code, relating to special rules for mining and solid waste reclamation and closing costs, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24726 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24726@RTC24726.199387777/0", "335ce3ddcf87ed7db06163d8fd8f872baf50547208e215afa005303b318ecddd"⟩, .corporation, ⟨"", .specific "483" [] none, "interest on certain deferred payments", false⟩,
   "Section 483 of the Internal Revenue Code, relating to interest on certain deferred payments, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24941 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24941@RTC24941.199387781/0", "943364a520130aa736661c3b71e60465b438996ef5ee34b35f0d551d72865101"⟩, .corporation, ⟨"", .specific "1031" [] none, "exchange of property held for productive use or investment", false⟩,
   "Section 1031 of the Internal Revenue Code, relating to exchange of property held for productive use or investment, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24950 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24950@RTC24950.199387782/0", "6c67784f46a4bec9c33ff858992cdcc646100293f57059384e65d1cadfee2cab"⟩, .corporation, ⟨"", .specific "1035" [] none, "certain exchanges of insurance policies", false⟩,
   "Section 1035 of the Internal Revenue Code, relating to certain exchanges of insurance policies, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24951 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24951@RTC24951.199387783/0", "e685ee38496003bcb81190d43ce50813f5b665cd71e40a0730a389464c037c34"⟩, .corporation, ⟨"", .specific "1036" [] none, "stock for stock of same corporation", false⟩,
   "Section 1036 of the Internal Revenue Code, relating to stock for stock of same corporation, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24966_1 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24966.1@RTC24966.1.199387785/0", "9f4de5298c3118758d861ba5eaf7063f1c4f09243c9f675cc81a641a5391f4b1"⟩, .corporation, ⟨"", .specific "1059A" [] none, "limitation on taxpayer’s basis or inventory cost in property imported from related persons", false⟩,
   "Section 1059A of the Internal Revenue Code, relating to limitation on taxpayer’s basis or inventory cost in property imported from related persons, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24966_2 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24966.2@RTC24966.2.199387786/0", "b65ceb3d96ed042f9ba9c449b8683d6dc911775fc48af86081d479639ec7737f"⟩, .corporation, ⟨"", .specific "1060" [] none, "special allocation rules for certain asset acquisitions", false⟩,
   "Section 1060 of the Internal Revenue Code, relating to special allocation rules for certain asset acquisitions, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

private def scope24990 : Incorporation.Directive := .adopt
  ⟨⟨"CA:24990@RTC24990.199387347/0", "86290922b14f38373e3d01eb580c4bdd7e2683159a4dc80385b1cb86df370d16"⟩, .corporation, ⟨"", .branch "P" "", "capital gains and losses", false⟩,
   "Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to capital gains and losses, shall apply, except as otherwise provided.", by decide +kernel, by decide⟩

inductive LocalPolicy where
  | scope6051 (facts : TaxLaw.StateLiability.Transaction)
  | scope6201 (facts : TaxLaw.StateLiability.Transaction)
  | scope6091 (facts : TaxLaw.StateLiability.EvidenceOfSale)
  | scope6241 (facts : TaxLaw.StateLiability.EvidenceOfSale)
  | scope60 (facts : TaxLaw.Realty.Transfer)
  | scope6092 (facts : TaxLaw.Retail.Certificate)
  | scope6093 (facts : TaxLaw.Retail.Certificate)
  | scope6242 (facts : TaxLaw.Retail.Certificate)
  | scope6243 (facts : TaxLaw.Retail.Certificate)
  | scope6401 (facts : TaxLaw.LocalReading.Use)
  | scope17062_3 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17062_5 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17083 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17131_5 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17139_6 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17149_2 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17201_6 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17215_1 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17250_2 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17275_2 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17553 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17732 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17734_6 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17760 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17856 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17857 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope18038 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope18045 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope23456_5 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24343_7 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24661_6 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24873 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24954_1 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17020_13 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17020_7 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17020_8 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17021_5 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17062_1 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17071 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17074 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17075 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17081 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17131 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17671 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope17851 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope18031 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope18151 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope23046 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope23047 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope23049 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope23800 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24329 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24355 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24369 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24379 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24424 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24427 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24429 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24437 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24443 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24661 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24681 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24682 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24689 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24726 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24941 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24950 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24951 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24966_1 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24966_2 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  | scope24990 (facts : TaxLaw.SingleDecisionsLaw.ReferenceFacts)
  deriving Repr, ToJson, FromJson

def localPolicyPlan : LocalPolicy → Plan LocalResult
  | .scope6051 x => ⟨"6051",[singleArticle (StateLiability.model .retailBase) .baseMillionthsOfCent
      (fun _ => asserted _) (fun _ => asserted _) x]⟩
  | .scope6201 x => ⟨"6201",[singleArticle (StateLiability.model .useBase) .baseMillionthsOfCent
      (fun _ => asserted _) (fun _ => asserted _) x]⟩
  | .scope6091 x => ⟨"6091",[singleArticle (StateLiability.model .salesProof) .burden
      (fun _ => asserted _) (fun _ => eitherTest _ _) x]⟩
  | .scope6241 x => ⟨"6241",[singleArticle (StateLiability.model .useProof) .burden
      (fun _ => asserted _) (fun _ => eitherTest _ _) x]⟩
  | .scope60 x => ⟨"60",[singleArticle (LocalReading.model (.ownership)) .qualifies
      (fun _ => asserted _) (fun _ => different _ _) x]⟩
  | .scope6092 x => ⟨"6092",[singleArticle (LocalReading.model (.credentials false)) .qualifies
      (fun _ => asserted _) (fun _ => denied _) x]⟩
  | .scope6093 x => ⟨"6093",[singleArticle (LocalReading.model (.form false)) .qualifies
      (fun _ => asserted _) (fun _ => denied _) x]⟩
  | .scope6242 x => ⟨"6242",[singleArticle (LocalReading.model (.credentials true)) .qualifies
      (fun _ => asserted _) (fun _ => denied _) x]⟩
  | .scope6243 x => ⟨"6243",[singleArticle (LocalReading.model (.form true)) .qualifies
      (fun _ => asserted _) (fun _ => denied _) x]⟩
  | .scope6401 x => ⟨"6401",[singleArticle (LocalReading.model (.taxedSale)) .qualifies
      (fun _ => bothTests _ _) (fun _ => asserted _) x]⟩
  | .scope17062_3 x => ⟨"17062.3",[singleArticle (directiveReading scope17062_3) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17062_3)]⟩
  | .scope17062_5 x => ⟨"17062.5",[singleArticle (directiveReading scope17062_5) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17062_5)]⟩
  | .scope17083 x => ⟨"17083",[singleArticle (directiveReading scope17083) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17083)]⟩
  | .scope17131_5 x => ⟨"17131.5",[singleArticle (directiveReading scope17131_5) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17131_5)]⟩
  | .scope17139_6 x => ⟨"17139.6",[singleArticle (directiveReading scope17139_6) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17139_6)]⟩
  | .scope17149_2 x => ⟨"17149.2",[singleArticle (directiveReading scope17149_2) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17149_2)]⟩
  | .scope17201_6 x => ⟨"17201.6",[singleArticle (directiveReading scope17201_6) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17201_6)]⟩
  | .scope17215_1 x => ⟨"17215.1",[singleArticle (directiveReading scope17215_1) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17215_1)]⟩
  | .scope17250_2 x => ⟨"17250.2",[singleArticle (directiveReading scope17250_2) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17250_2)]⟩
  | .scope17275_2 x => ⟨"17275.2",[singleArticle (directiveReading scope17275_2) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17275_2)]⟩
  | .scope17553 x => ⟨"17553",[singleArticle (directiveReading scope17553) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17553)]⟩
  | .scope17732 x => ⟨"17732",[singleArticle (directiveReading scope17732) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17732)]⟩
  | .scope17734_6 x => ⟨"17734.6",[singleArticle (directiveReading scope17734_6) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17734_6)]⟩
  | .scope17760 x => ⟨"17760",[singleArticle (directiveReading scope17760) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17760)]⟩
  | .scope17856 x => ⟨"17856",[singleArticle (directiveReading scope17856) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17856)]⟩
  | .scope17857 x => ⟨"17857",[singleArticle (directiveReading scope17857) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17857)]⟩
  | .scope18038 x => ⟨"18038",[singleArticle (directiveReading scope18038) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope18038)]⟩
  | .scope18045 x => ⟨"18045",[singleArticle (directiveReading scope18045) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope18045)]⟩
  | .scope23456_5 x => ⟨"23456.5",[singleArticle (directiveReading scope23456_5) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope23456_5)]⟩
  | .scope24343_7 x => ⟨"24343.7",[singleArticle (directiveReading scope24343_7) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24343_7)]⟩
  | .scope24661_6 x => ⟨"24661.6",[singleArticle (directiveReading scope24661_6) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24661_6)]⟩
  | .scope24873 x => ⟨"24873",[singleArticle (directiveReading scope24873) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24873)]⟩
  | .scope24954_1 x => ⟨"24954.1",[singleArticle (directiveReading scope24954_1) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24954_1)]⟩
  | .scope17020_13 x => ⟨"17020.13",[singleArticle (directiveReading scope17020_13) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17020_13)]⟩
  | .scope17020_7 x => ⟨"17020.7",[singleArticle (directiveReading scope17020_7) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17020_7)]⟩
  | .scope17020_8 x => ⟨"17020.8",[singleArticle (directiveReading scope17020_8) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17020_8)]⟩
  | .scope17021_5 x => ⟨"17021.5",[singleArticle (directiveReading scope17021_5) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17021_5)]⟩
  | .scope17062_1 x => ⟨"17062.1",[singleArticle (directiveReading scope17062_1) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17062_1)]⟩
  | .scope17071 x => ⟨"17071",[singleArticle (directiveReading scope17071) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17071)]⟩
  | .scope17074 x => ⟨"17074",[singleArticle (directiveReading scope17074) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17074)]⟩
  | .scope17075 x => ⟨"17075",[singleArticle (directiveReading scope17075) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17075)]⟩
  | .scope17081 x => ⟨"17081",[singleArticle (directiveReading scope17081) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17081)]⟩
  | .scope17131 x => ⟨"17131",[singleArticle (directiveReading scope17131) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17131)]⟩
  | .scope17671 x => ⟨"17671",[singleArticle (directiveReading scope17671) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17671)]⟩
  | .scope17851 x => ⟨"17851",[singleArticle (directiveReading scope17851) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope17851)]⟩
  | .scope18031 x => ⟨"18031",[singleArticle (directiveReading scope18031) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope18031)]⟩
  | .scope18151 x => ⟨"18151",[singleArticle (directiveReading scope18151) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope18151)]⟩
  | .scope23046 x => ⟨"23046",[singleArticle (directiveReading scope23046) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope23046)]⟩
  | .scope23047 x => ⟨"23047",[singleArticle (directiveReading scope23047) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope23047)]⟩
  | .scope23049 x => ⟨"23049",[singleArticle (directiveReading scope23049) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope23049)]⟩
  | .scope23800 x => ⟨"23800",[singleArticle (directiveReading scope23800) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope23800)]⟩
  | .scope24329 x => ⟨"24329",[singleArticle (directiveReading scope24329) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24329)]⟩
  | .scope24355 x => ⟨"24355",[singleArticle (directiveReading scope24355) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24355)]⟩
  | .scope24369 x => ⟨"24369",[singleArticle (directiveReading scope24369) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24369)]⟩
  | .scope24379 x => ⟨"24379",[singleArticle (directiveReading scope24379) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24379)]⟩
  | .scope24424 x => ⟨"24424",[singleArticle (directiveReading scope24424) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24424)]⟩
  | .scope24427 x => ⟨"24427",[singleArticle (directiveReading scope24427) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24427)]⟩
  | .scope24429 x => ⟨"24429",[singleArticle (directiveReading scope24429) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24429)]⟩
  | .scope24437 x => ⟨"24437",[singleArticle (directiveReading scope24437) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24437)]⟩
  | .scope24443 x => ⟨"24443",[singleArticle (directiveReading scope24443) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24443)]⟩
  | .scope24661 x => ⟨"24661",[singleArticle (directiveReading scope24661) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24661)]⟩
  | .scope24681 x => ⟨"24681",[singleArticle (directiveReading scope24681) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24681)]⟩
  | .scope24682 x => ⟨"24682",[singleArticle (directiveReading scope24682) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24682)]⟩
  | .scope24689 x => ⟨"24689",[singleArticle (directiveReading scope24689) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24689)]⟩
  | .scope24726 x => ⟨"24726",[singleArticle (directiveReading scope24726) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24726)]⟩
  | .scope24941 x => ⟨"24941",[singleArticle (directiveReading scope24941) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24941)]⟩
  | .scope24950 x => ⟨"24950",[singleArticle (directiveReading scope24950) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24950)]⟩
  | .scope24951 x => ⟨"24951",[singleArticle (directiveReading scope24951) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24951)]⟩
  | .scope24966_1 x => ⟨"24966.1",[singleArticle (directiveReading scope24966_1) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24966_1)]⟩
  | .scope24966_2 x => ⟨"24966.2",[singleArticle (directiveReading scope24966_2) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24966_2)]⟩
  | .scope24990 x => ⟨"24990",[singleArticle (directiveReading scope24990) .reference
      (fun _ => asserted _) (fun _ => asserted _) (x.context scope24990)]⟩

def exactPolicyRule := readPlan localPolicyPlan
theorem exactPolicy_cases (key : String) (x : LocalPolicy) (r : Judgments LocalResult) :
    resolve (exactPolicyRule key) x = some r ↔ permits (exactPolicyRule key) x r :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
