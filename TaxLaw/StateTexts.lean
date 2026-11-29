import TaxLaw.Collection
import TaxLaw.ManagedAudit

/-! Section-by-section assignments. Only identical lines share a literal.
    The whole ordered sequence and each version are independently checked. -/
namespace TaxLaw.StateTexts

private def p30458u0 := "The board shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part."
def ca_30458 := Procedure.bind "CA:30458" (Procedure.administer)
  ⟨"CA:30458@RTC30458.19924386", "9ce73067789e6761711c95d8c0487618f0e1807bbd106db1d3d776c51ea59be6"⟩
  [("CA:30458@RTC30458.19924386/0", p30458u0)]

def ca_32460 := Procedure.bind "CA:32460" (Procedure.administer)
  ⟨"CA:32460@RTC32460.19924388", "47e798c768d10d0c060b9d0829ccfbe6db74f108588701f1a7c0b55027f46638"⟩
  [("CA:32460@RTC32460.19924388/0", p30458u0)]

def ca_40200 := Procedure.bind "CA:40200" (Procedure.administer)
  ⟨"CA:40200@RTC40200.19924389", "8d1d0ecf3dea010ac4e557c6e036fe52d702f55201cef095c7cdb68ced47f627"⟩
  [("CA:40200@RTC40200.19924389/0", p30458u0)]

def ca_41160 := Procedure.bind "CA:41160" (Procedure.administer)
  ⟨"CA:41160@RTC41160.2021432138", "c94e45622da04c7b7e379a55fb082babf11d4ff3239f06fa6e9253b74954d019"⟩
  [("CA:41160@RTC41160.2021432138/0", "The department shall administer this article. Unless the context indicates otherwise, the provisions of this article shall apply to this part.")]

def ca_43511 := Procedure.bind "CA:43511" (Procedure.administer)
  ⟨"CA:43511@RTC43511.199243812", "83a4da8ab432057a8743d96e682ab0752a17c52139e2a9bb76e00caa4012c3d8"⟩
  [("CA:43511@RTC43511.199243812/0", p30458u0)]

def ca_45856 := Procedure.bind "CA:45856" (Procedure.administer)
  ⟨"CA:45856@RTC45856.199243814", "2343511a8cf14717a3b12f8255d89579a7e9230ccc79bc6a613c5a88c6fffc3a"⟩
  [("CA:45856@RTC45856.199243814/0", p30458u0)]

def ca_46611 := Procedure.bind "CA:46611" (Procedure.administer)
  ⟨"CA:46611@RTC46611.199549733", "4c846a41f8b665038f75bfb5a7665f0c2a05709c1576c4d692a9a1b5954686a5"⟩
  [("CA:46611@RTC46611.199549733/0", p30458u0)]

def ca_50156 := Procedure.bind "CA:50156" (Procedure.administer)
  ⟨"CA:50156@RTC50156.199243816", "a25431baa799bb5418e569ad99f22b906fb04f0d7acb9ee344a27c2b210a702c"⟩
  [("CA:50156@RTC50156.199243816/0", p30458u0)]

def ca_55321 := Procedure.bind "CA:55321" (Procedure.administer)
  ⟨"CA:55321@RTC55321.19924071", "8f357c88b0eb057e260c5475418f557e7968adba7f367ed129241f0e22b534f2"⟩
  [("CA:55321@RTC55321.19924071/0", p30458u0)]

def ca_60621 := Procedure.bind "CA:60621" (Procedure.administer)
  ⟨"CA:60621@RTC60621.199491217", "757ef05fcf616ab9747ea2ba5cf4658f95f3ea20b970b2b06811f7f66df3699d"⟩
  [("CA:60621@RTC60621.199491217/0", p30458u0)]

def ca_7082 := Procedure.bind "CA:7082" (Procedure.administer)
  ⟨"CA:7082@RTC7082.198815741", "31edbe310bd6a7204feff80a2046df2e1981da7eda8518510f0afcd317a0e8ad"⟩
  [("CA:7082@RTC7082.198815741/0", p30458u0)]

def ca_8260 := Procedure.bind "CA:8260" (Procedure.administer)
  ⟨"CA:8260@RTC8260.19924382", "29315aa6dfc51a509f2b45d89d6b25003db35ca45071ced129eba7b104dbd480"⟩
  [("CA:8260@RTC8260.19924382/0", p30458u0)]

def ca_9260 := Procedure.bind "CA:9260" (Procedure.administer)
  ⟨"CA:9260@RTC9260.19924384", "9cd092fbc5a8c61fd8371fa79d0575478f1453f2ae55f9ef4da8b144edcf2904"⟩
  [("CA:9260@RTC9260.19924384/0", p30458u0)]

private def p11502u0 := "The board may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The board, and not the court, shall approve the fees for publication in a newspaper."
def ca_11502 := Procedure.bind "CA:11502" (Procedure.advanceCosts)
  ⟨"CA:11502@RTC11502.1996872148", "65015021462cc267bdabd9cd43d2e80d77f5643b8f0223be6c8fce692baedeb2"⟩
  [("CA:11502@RTC11502.1996872148/0", p11502u0)]

private def p13616u0 := "The Controller may pay or advance to the sheriff or marshal, the same fees, commissions, and expenses for his or her services as are provided by law for similar services pursuant to a writ of execution. The Controller, and not the court, shall approve the fees for publication in a newspaper."
def ca_13616 := Procedure.bind "CA:13616" (Procedure.advanceCosts)
  ⟨"CA:13616@RTC13616.1996872150", "7109e63a297d742b85f93d0369589aab810baf57b45ab3eb8fe8eec6c736f8e0"⟩
  [("CA:13616@RTC13616.1996872150/0", p13616u0)]

def ca_32366 := Procedure.bind "CA:32366" (Procedure.advanceCosts)
  ⟨"CA:32366@RTC32366.1996872156", "7b21cb9f1bf6be848df6210ef457fddc20fc40269efb6f8f4c990eba49091a58"⟩
  [("CA:32366@RTC32366.1996872156/0", p11502u0)]

def ca_38542 := Procedure.bind "CA:38542" (Procedure.advanceCosts)
  ⟨"CA:38542@RTC38542.1996872158", "f8fcd988f3d0f6cae534c6ad0cb215431ffe72204e380d6a55044b1b7e85dc93"⟩
  [("CA:38542@RTC38542.1996872158/0", p11502u0)]

def ca_60452 := Procedure.bind "CA:60452" (Procedure.advanceCosts)
  ⟨"CA:60452@RTC60452.1996872174", "39ef05783fbb846fbb005e8e4877ecd690635666f6d27170300dfab7f94e152f"⟩
  [("CA:60452@RTC60452.1996872174/0", p11502u0)]

def ca_7883 := Procedure.bind "CA:7883" (Procedure.advanceCosts)
  ⟨"CA:7883@RTC7883.1996872144", "bd9c15592dde56f70c20f523c1d789b26e604cae65454461781bb45eb1c5ef48"⟩
  [("CA:7883@RTC7883.1996872144/0", p13616u0)]

def ca_9002 := Procedure.bind "CA:9002" (Procedure.advanceCosts)
  ⟨"CA:9002@RTC9002.1996872146", "df47f9e992c46d7b6a45277868b6ab7bc261207593e11f189e06bc09fa52cd13"⟩
  [("CA:9002@RTC9002.1996872146/0", p11502u0)]

private def p30458_1u0 := "(a) The board shall establish the position of the Taxpayers’ Rights Advocate. The advocate or his or her designee shall be responsible for facilitating resolution of taxpayer complaints and problems, including any taxpayer complaints regarding unsatisfactory treatment of taxpayers by board employees, and staying actions where taxpayers have suffered or will suffer irreparable loss as the result of those actions. Applicable statutes of limitation shall be tolled during the pendency of a stay. Any penalties and interest that would otherwise accrue shall not be affected by the granting of a stay."
private def p30458_1u1 := "(b) The advocate shall report directly to the executive officer of the board."
def ca_30458_1 := Procedure.bind "CA:30458.1" (Procedure.advocate)
  ⟨"CA:30458.1@RTC30458.1.19924386", "6de13f191fc395206a9d9081cd0acf5f37312315ea5856e662ef0642df3e262a"⟩
  [("CA:30458.1@RTC30458.1.19924386/0", p30458_1u0),
   ("CA:30458.1@RTC30458.1.19924386/1", p30458_1u1)]

def ca_32461 := Procedure.bind "CA:32461" (Procedure.advocate)
  ⟨"CA:32461@RTC32461.19924388", "ae83608874d3ad89d76339d4349bb5a89e3da151f3f35489dfea4010e0b427f5"⟩
  [("CA:32461@RTC32461.19924388/0", p30458_1u0),
   ("CA:32461@RTC32461.19924388/1", p30458_1u1)]

def ca_40201 := Procedure.bind "CA:40201" (Procedure.advocate)
  ⟨"CA:40201@RTC40201.19924389", "4fc1003c59c731072ada78e78aa51d1181942343359f48c2323af5e55d810bcf"⟩
  [("CA:40201@RTC40201.19924389/0", p30458_1u0),
   ("CA:40201@RTC40201.19924389/1", p30458_1u1)]

def ca_43512 := Procedure.bind "CA:43512" (Procedure.advocate)
  ⟨"CA:43512@RTC43512.199243812", "9872babda0c5e84a128a1c6a0be0dfd43ee3ca9e4d7236763ebd1617102616e6"⟩
  [("CA:43512@RTC43512.199243812/0", p30458_1u0),
   ("CA:43512@RTC43512.199243812/1", p30458_1u1)]

def ca_55322 := Procedure.bind "CA:55322" (Procedure.advocate)
  ⟨"CA:55322@RTC55322.19924071", "985dab94298e61c440399edc2a415df1ff472d1f1c588b8d9f9057cf50a1df5e"⟩
  [("CA:55322@RTC55322.19924071/0", p30458_1u0),
   ("CA:55322@RTC55322.19924071/1", p30458_1u1)]

def ca_60622 := Procedure.bind "CA:60622" (Procedure.advocate)
  ⟨"CA:60622@RTC60622.199491217", "eb1ffdec10a1e6e7d8eaae943b8671c17f9f609269c8c16c45fa0cd62eec0c34"⟩
  [("CA:60622@RTC60622.199491217/0", p30458_1u0),
   ("CA:60622@RTC60622.199491217/1", p30458_1u1)]

def ca_8261 := Procedure.bind "CA:8261" (Procedure.advocate)
  ⟨"CA:8261@RTC8261.19924382", "57b262387bcfc8d9f9c0a42ccde468fbce9320f47946b14edfce008dc7067272"⟩
  [("CA:8261@RTC8261.19924382/0", p30458_1u0),
   ("CA:8261@RTC8261.19924382/1", p30458_1u1)]

def ca_9261 := Procedure.bind "CA:9261" (Procedure.advocate)
  ⟨"CA:9261@RTC9261.19924384", "0a2bbfb18e9418cc62641d32441cb879b8cb7214388ff8906b43050a78ed6f82"⟩
  [("CA:9261@RTC9261.19924384/0", p30458_1u0),
   ("CA:9261@RTC9261.19924384/1", p30458_1u1)]

private def p32413u0 := "Within 90 days after the mailing of the notice of the board’s action upon a claim for refund or credit, the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in the County of Sacramento for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."
def ca_32413 := Procedure.bind "CA:32413" (Procedure.afterDenial)
  ⟨"CA:32413@RTC32413.19551842", "857b2c514d485b72ff772e877a596a3fffd835d6b3e65b97c2534696787563a9"⟩
  [("CA:32413@RTC32413.19551842/0", p32413u0)]

def ca_43473 := Procedure.bind "CA:43473" (Procedure.afterDenial)
  ⟨"CA:43473@RTC43473.19817563", "78a28d2e95e07fc063fb9d13a4c0a27d50d285eaf45be24375890568d63350ef"⟩
  [("CA:43473@RTC43473.19817563/0", p32413u0)]

def ca_45703 := Procedure.bind "CA:45703" (Procedure.afterDenial)
  ⟨"CA:45703@RTC45703.198713196", "5c14b918e177f2b08d2e56b5e5b071c5bdbc38df9d7b2899ed6aac8f6a381df3"⟩
  [("CA:45703@RTC45703.198713196/0", p32413u0)]

def ca_46523 := Procedure.bind "CA:46523" (Procedure.afterDenial)
  ⟨"CA:46523@RTC46523.19913006", "982688bc812ad92e6829404cde4efc9cb50b253a7ca67eb1b4a44b7136f24b23"⟩
  [("CA:46523@RTC46523.19913006/0", p32413u0)]

def ca_55243 := Procedure.bind "CA:55243" (Procedure.afterDenial)
  ⟨"CA:55243@RTC55243.19924071", "77febed6e12cf3ddcfd88f5f7cb936fcfa2a6fb684bcb3ce34a6ecbdce0c9032"⟩
  [("CA:55243@RTC55243.19924071/0", p32413u0)]

def ca_60543 := Procedure.bind "CA:60543" (Procedure.afterDenial)
  ⟨"CA:60543@RTC60543.199491217", "8a532d000b39706db1c253804435a00ccf0d36f8e03d3f7bf8b8efe73c231cc4"⟩
  [("CA:60543@RTC60543.199491217/0", p32413u0)]

def ca_9173 := Procedure.bind "CA:9173" (Procedure.afterDenial)
  ⟨"CA:9173@RTC9173.19572129", "a88392c9025d40d9029b07a89f18e9e46dd6923b12eeb0bfff93f9f64f24a703"⟩
  [("CA:9173@RTC9173.19572129/0", p32413u0)]

private def p60132u0 := "Applications shall be made on forms prescribed, prepared, and furnished by the board."
def ca_60132 := Procedure.bind "CA:60132" (Procedure.applicationForm)
  ⟨"CA:60132@RTC60132.199491217", "24139bbaff6e93c49e5a3c5eecbddef67f4382c6f3d5193edc8801b7a959760f"⟩
  [("CA:60132@RTC60132.199491217/0", p60132u0)]

def ca_60152 := Procedure.bind "CA:60152" (Procedure.applicationForm)
  ⟨"CA:60152@RTC60152.199491217", "f86e2dcce8cb81f2006533f8f20836b5f1b0e0101c8223e36f333255a7cebae5"⟩
  [("CA:60152@RTC60152.199491217/0", p60132u0)]

def ca_60162 := Procedure.bind "CA:60162" (Procedure.applicationForm)
  ⟨"CA:60162@RTC60162.199491217", "fab6e45c51ab4565862e5e6dcbc01c2bd1c53b90275c402f678af306312a7998"⟩
  [("CA:60162@RTC60162.199491217/0", p60132u0)]

private def p11473u0 := "In the action a writ of attachment may be issued in the manner provided by Chapter 5 (commencing with Section 485.010) of Title 6.5 of Part 2 of the Code of Civil Procedure without the showing required by Section 485.010 of the Code of Civil Procedure."
def ca_11473 := Procedure.bind "CA:11473" (Procedure.attachment)
  ⟨"CA:11473@RTC11473.19986959", "9f9aab83eeb86f4bc890ada9ad91480a5b6162d6df29cc054adaa31118f79aee"⟩
  [("CA:11473@RTC11473.19986959/0", p11473u0)]

def ca_19373 := Procedure.bind "CA:19373" (Procedure.attachment)
  ⟨"CA:19373@RTC19373.19933126", "6ab4659f2e408791156e839315bd6eca8b10d74cf1dcdbc32c0ce8fc57eb09f0"⟩
  [("CA:19373@RTC19373.19933126/0", p11473u0)]

def ca_30302 := Procedure.bind "CA:30302" (Procedure.attachment)
  ⟨"CA:30302@RTC30302.19741516", "91b00b19f0657fcebc4a1299355d722f55c99163bcd08f8c1b80217f52ee2fae"⟩
  [("CA:30302@RTC30302.19741516/0", p11473u0)]

def ca_60422 := Procedure.bind "CA:60422" (Procedure.attachment)
  ⟨"CA:60422@RTC60422.199491217", "55e61f20fa7736abfcacda3881e74275c7391c7f316d67de7c1a147640e50975"⟩
  [("CA:60422@RTC60422.199491217/0", p11473u0)]

def ca_6713 := Procedure.bind "CA:6713" (Procedure.attachment)
  ⟨"CA:6713@RTC6713.19741516", "38236d352b9730c726dc990271286882aeaaff9ca821e4fea07c91486185c77d"⟩
  [("CA:6713@RTC6713.19741516/0", p11473u0)]

def ca_7864 := Procedure.bind "CA:7864" (Procedure.attachment)
  ⟨"CA:7864@RTC7864.19741516", "84488d8bde7faead06dd7de18c0905267c125bd049b336482222984c2ed281e1"⟩
  [("CA:7864@RTC7864.19741516/0", p11473u0)]

def ca_8972 := Procedure.bind "CA:8972" (Procedure.attachment)
  ⟨"CA:8972@RTC8972.19741516", "e611fe32e6a5dd487ab226e954853e65840950ab2f55ac009cae42047f89529f"⟩
  [("CA:8972@RTC8972.19741516/0", p11473u0)]

private def p30457_2u0 := "(a) If the board selects a taxpayer’s account for a managed audit, all of the following apply:"
private def p30457_2u4 := "(C) The specific procedures that the taxpayer is to follow in determining any liability."
private def p30457_2u6 := "(E) The manner in which the types of transactions are to be scheduled for review."
private def p30457_2u8 := "(G) The time period for the payment of the liability and interest."
private def p30457_2u9 := "(H) Any other criteria that the board may require for completion of the managed audit."
private def p30457_2u11 := "(A) Examine its books, papers, records, and equipment to determine if it has any unreported tax liability for the audit period."
private def p30457_2u12 := "(B) Make available to the board for verification all computations and books, papers, records, and equipment examined pursuant to subparagraph (A)."
private def p30457_2u13 := "(b) The information provided by the taxpayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."
def ca_30457_2 := Procedure.bind "CA:30457.2" (Procedure.auditDuties false [.books,.papers,.records,.equipment])
  ⟨"CA:30457.2@RTC30457.2.201410513", "955e0e530151bcf488b88c0c63154799fbab506f826827d555bed720aff7c6e2"⟩
  [("CA:30457.2@RTC30457.2.201410513/0", p30457_2u0),
   ("CA:30457.2@RTC30457.2.201410513/1", "(1) The board shall identify all of the following:"),
   ("CA:30457.2@RTC30457.2.201410513/2", "(A) The audit period covered by the managed audit."),
   ("CA:30457.2@RTC30457.2.201410513/3", "(B) The types of transactions covered by the managed audit."),
   ("CA:30457.2@RTC30457.2.201410513/4", p30457_2u4),
   ("CA:30457.2@RTC30457.2.201410513/5", "(D) The records to be reviewed by the taxpayer."),
   ("CA:30457.2@RTC30457.2.201410513/6", p30457_2u6),
   ("CA:30457.2@RTC30457.2.201410513/7", "(F) The time period for completion of the managed audit."),
   ("CA:30457.2@RTC30457.2.201410513/8", p30457_2u8),
   ("CA:30457.2@RTC30457.2.201410513/9", p30457_2u9),
   ("CA:30457.2@RTC30457.2.201410513/10", "(2) The taxpayer shall:"),
   ("CA:30457.2@RTC30457.2.201410513/11", p30457_2u11),
   ("CA:30457.2@RTC30457.2.201410513/12", p30457_2u12),
   ("CA:30457.2@RTC30457.2.201410513/13", p30457_2u13)]

private def p32458_2u11 := "(A) Examine its books and records to determine if it has any unreported tax liability for the audit period."
private def p32458_2u12 := "(B) Make available to the board for verification all computations and books and records examined pursuant to subparagraph (A)."
def ca_32458_2 := Procedure.bind "CA:32458.2" (Procedure.auditDuties false [.books,.records])
  ⟨"CA:32458.2@RTC32458.2.201410518", "f33aa88200f741c02b315c4d6bcfe7334da8c82d3b9e739e3dbad6fe34dca7a7"⟩
  [("CA:32458.2@RTC32458.2.201410518/0", p30457_2u0),
   ("CA:32458.2@RTC32458.2.201410518/1", "(1) The board shall identify all of the following:"),
   ("CA:32458.2@RTC32458.2.201410518/2", "(A) The audit period covered by the managed audit."),
   ("CA:32458.2@RTC32458.2.201410518/3", "(B) The types of transactions covered by the managed audit."),
   ("CA:32458.2@RTC32458.2.201410518/4", p30457_2u4),
   ("CA:32458.2@RTC32458.2.201410518/5", "(D) The records to be reviewed by the taxpayer."),
   ("CA:32458.2@RTC32458.2.201410518/6", p30457_2u6),
   ("CA:32458.2@RTC32458.2.201410518/7", "(F) The time period for completion of the managed audit."),
   ("CA:32458.2@RTC32458.2.201410518/8", p30457_2u8),
   ("CA:32458.2@RTC32458.2.201410518/9", p30457_2u9),
   ("CA:32458.2@RTC32458.2.201410518/10", "(2) The taxpayer shall:"),
   ("CA:32458.2@RTC32458.2.201410518/11", p32458_2u11),
   ("CA:32458.2@RTC32458.2.201410518/12", p32458_2u12),
   ("CA:32458.2@RTC32458.2.201410518/13", p30457_2u13)]

def ca_40177_2 := Procedure.bind "CA:40177.2" (Procedure.auditDuties false [.records,.meters,.equipment])
  ⟨"CA:40177.2@RTC40177.2.201410523", "205a4d4cb595546f47bec31c1217458ae1708668d24b64dc4a242f9d4b7c33bd"⟩
  [("CA:40177.2@RTC40177.2.201410523/0", "(a) If the board selects an electric utility’s account for a managed audit, all of the following apply:"),
   ("CA:40177.2@RTC40177.2.201410523/1", "(1) The board shall identify all of the following:"),
   ("CA:40177.2@RTC40177.2.201410523/2", "(A) The audit period covered by the managed audit."),
   ("CA:40177.2@RTC40177.2.201410523/3", "(B) The types of transactions covered by the managed audit."),
   ("CA:40177.2@RTC40177.2.201410523/4", "(C) The specific procedures that the electric utility is to follow in determining any liability."),
   ("CA:40177.2@RTC40177.2.201410523/5", "(D) The records to be reviewed by the electric utility."),
   ("CA:40177.2@RTC40177.2.201410523/6", p30457_2u6),
   ("CA:40177.2@RTC40177.2.201410523/7", "(F) The time period for completion of the managed audit."),
   ("CA:40177.2@RTC40177.2.201410523/8", p30457_2u8),
   ("CA:40177.2@RTC40177.2.201410523/9", p30457_2u9),
   ("CA:40177.2@RTC40177.2.201410523/10", "(2) The electric utility shall:"),
   ("CA:40177.2@RTC40177.2.201410523/11", "(A) Examine its records, meters, and equipment to determine if it has any unreported tax liability for the audit period."),
   ("CA:40177.2@RTC40177.2.201410523/12", "(B) Make available to the board for verification all computations and records, meters, and equipment examined pursuant to subparagraph (A)."),
   ("CA:40177.2@RTC40177.2.201410523/13", "(b) The information provided by the electric utility pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct.")]

def ca_41133_2 := Procedure.bind "CA:41133.2" (Procedure.auditDuties false [.records,.returns])
  ⟨"CA:41133.2@RTC41133.2.2021432132", "c14e0f53a7464d01312d72a8cce061e748797f2515ac88f160cbb22d27ee09ab"⟩
  [("CA:41133.2@RTC41133.2.2021432132/0", "(a) If the department selects a service supplier’s or seller’s account for a managed audit, all of the following apply:"),
   ("CA:41133.2@RTC41133.2.2021432132/1", "(1) The department shall identify all of the following:"),
   ("CA:41133.2@RTC41133.2.2021432132/2", "(A) The audit period covered by the managed audit."),
   ("CA:41133.2@RTC41133.2.2021432132/3", "(B) The types of transactions covered by the managed audit."),
   ("CA:41133.2@RTC41133.2.2021432132/4", "(C) The specific procedures that the service supplier or seller is to follow in determining any liability."),
   ("CA:41133.2@RTC41133.2.2021432132/5", "(D) The records to be reviewed by the service supplier or seller."),
   ("CA:41133.2@RTC41133.2.2021432132/6", p30457_2u6),
   ("CA:41133.2@RTC41133.2.2021432132/7", "(F) The time period for completion of the managed audit."),
   ("CA:41133.2@RTC41133.2.2021432132/8", p30457_2u8),
   ("CA:41133.2@RTC41133.2.2021432132/9", "(H) Any other criteria that the department may require for completion of the managed audit."),
   ("CA:41133.2@RTC41133.2.2021432132/10", "(2) The service supplier or seller shall:"),
   ("CA:41133.2@RTC41133.2.2021432132/11", "(A) Examine its records and returns to determine if it has any unreported surcharge liability for the audit period."),
   ("CA:41133.2@RTC41133.2.2021432132/12", "(B) Make available to the department for verification all computations and records and returns examined pursuant to subparagraph (A)."),
   ("CA:41133.2@RTC41133.2.2021432132/13", "(b) The information provided by the service supplier or seller pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the department may conduct.")]

private def p43507_2u3 := "(B) The types of transactions or activities covered by the managed audit."
private def p43507_2u6 := "(E) The manner in which the types of transactions or activities are to be scheduled for review."
private def p43507_2u11 := "(A) Examine its books and records to determine if it has any unreported liability for the audit period."
def ca_43507_2 := Procedure.bind "CA:43507.2" (Procedure.auditDuties true [.books,.records])
  ⟨"CA:43507.2@RTC43507.2.201410533", "6c370d376efc56bb9ead9a682070b81e7a38225930f2f099dfd80b80b494df36"⟩
  [("CA:43507.2@RTC43507.2.201410533/0", p30457_2u0),
   ("CA:43507.2@RTC43507.2.201410533/1", "(1) The board shall identify all of the following:"),
   ("CA:43507.2@RTC43507.2.201410533/2", "(A) The audit period covered by the managed audit."),
   ("CA:43507.2@RTC43507.2.201410533/3", p43507_2u3),
   ("CA:43507.2@RTC43507.2.201410533/4", p30457_2u4),
   ("CA:43507.2@RTC43507.2.201410533/5", "(D) The records to be reviewed by the taxpayer."),
   ("CA:43507.2@RTC43507.2.201410533/6", p43507_2u6),
   ("CA:43507.2@RTC43507.2.201410533/7", "(F) The time period for completion of the managed audit."),
   ("CA:43507.2@RTC43507.2.201410533/8", p30457_2u8),
   ("CA:43507.2@RTC43507.2.201410533/9", p30457_2u9),
   ("CA:43507.2@RTC43507.2.201410533/10", "(2) The taxpayer shall:"),
   ("CA:43507.2@RTC43507.2.201410533/11", p43507_2u11),
   ("CA:43507.2@RTC43507.2.201410533/12", p32458_2u12),
   ("CA:43507.2@RTC43507.2.201410533/13", p30457_2u13)]

private def p45855_6_2u0 := "(a) If the board selects a feepayer’s account for a managed audit, all of the following apply:"
private def p45855_6_2u4 := "(C) The specific procedures that the feepayer is to follow in determining any liability."
private def p45855_6_2u13 := "(b) The information provided by the feepayer pursuant to paragraph (2) of subdivision (a) is the same information that is required for the completion of any other audit that the board may conduct."
def ca_45855_6_2 := Procedure.bind "CA:45855.6.2" (Procedure.auditDuties true [.books,.records])
  ⟨"CA:45855.6.2@RTC45855.6.2.201410538", "d01a37f360911c86ae82922dddc91cae5488bda708f3f3505919c9bd59d35d7e"⟩
  [("CA:45855.6.2@RTC45855.6.2.201410538/0", p45855_6_2u0),
   ("CA:45855.6.2@RTC45855.6.2.201410538/1", "(1) The board shall identify all of the following:"),
   ("CA:45855.6.2@RTC45855.6.2.201410538/2", "(A) The audit period covered by the managed audit."),
   ("CA:45855.6.2@RTC45855.6.2.201410538/3", p43507_2u3),
   ("CA:45855.6.2@RTC45855.6.2.201410538/4", p45855_6_2u4),
   ("CA:45855.6.2@RTC45855.6.2.201410538/5", "(D) The records to be reviewed by the feepayer."),
   ("CA:45855.6.2@RTC45855.6.2.201410538/6", p43507_2u6),
   ("CA:45855.6.2@RTC45855.6.2.201410538/7", "(F) The time period for completion of the managed audit."),
   ("CA:45855.6.2@RTC45855.6.2.201410538/8", p30457_2u8),
   ("CA:45855.6.2@RTC45855.6.2.201410538/9", p30457_2u9),
   ("CA:45855.6.2@RTC45855.6.2.201410538/10", "(2) The feepayer shall:"),
   ("CA:45855.6.2@RTC45855.6.2.201410538/11", p43507_2u11),
   ("CA:45855.6.2@RTC45855.6.2.201410538/12", p32458_2u12),
   ("CA:45855.6.2@RTC45855.6.2.201410538/13", p45855_6_2u13)]

def ca_46607_2 := Procedure.bind "CA:46607.2" (Procedure.auditDuties true [.books,.records])
  ⟨"CA:46607.2@RTC46607.2.201410543", "41b114de2a1f2db2d8000ba6c01c2e08d74d22c12d076cb35f7c6c77829e7ab3"⟩
  [("CA:46607.2@RTC46607.2.201410543/0", p45855_6_2u0),
   ("CA:46607.2@RTC46607.2.201410543/1", "(1) The board shall identify all of the following:"),
   ("CA:46607.2@RTC46607.2.201410543/2", "(A) The audit period covered by the managed audit."),
   ("CA:46607.2@RTC46607.2.201410543/3", p43507_2u3),
   ("CA:46607.2@RTC46607.2.201410543/4", p45855_6_2u4),
   ("CA:46607.2@RTC46607.2.201410543/5", "(D) The records to be reviewed by the feepayer."),
   ("CA:46607.2@RTC46607.2.201410543/6", p43507_2u6),
   ("CA:46607.2@RTC46607.2.201410543/7", "(F) The time period for completion of the managed audit."),
   ("CA:46607.2@RTC46607.2.201410543/8", p30457_2u8),
   ("CA:46607.2@RTC46607.2.201410543/9", p30457_2u9),
   ("CA:46607.2@RTC46607.2.201410543/10", "(2) The feepayer shall:"),
   ("CA:46607.2@RTC46607.2.201410543/11", p43507_2u11),
   ("CA:46607.2@RTC46607.2.201410543/12", p32458_2u12),
   ("CA:46607.2@RTC46607.2.201410543/13", p45855_6_2u13)]

def ca_50155_6_2 := Procedure.bind "CA:50155.6.2" (Procedure.auditDuties true [.books,.records])
  ⟨"CA:50155.6.2@RTC50155.6.2.201410548", "4ccd2fa5e62e25811481a23e9fcb44717760d107df33c4ac895da985b978fe44"⟩
  [("CA:50155.6.2@RTC50155.6.2.201410548/0", p45855_6_2u0),
   ("CA:50155.6.2@RTC50155.6.2.201410548/1", "(1) The board shall identify all of the following:"),
   ("CA:50155.6.2@RTC50155.6.2.201410548/2", "(A) The audit period covered by the managed audit."),
   ("CA:50155.6.2@RTC50155.6.2.201410548/3", p43507_2u3),
   ("CA:50155.6.2@RTC50155.6.2.201410548/4", p45855_6_2u4),
   ("CA:50155.6.2@RTC50155.6.2.201410548/5", "(D) The records to be reviewed by the feepayer."),
   ("CA:50155.6.2@RTC50155.6.2.201410548/6", p43507_2u6),
   ("CA:50155.6.2@RTC50155.6.2.201410548/7", "(F) The time period for completion of the managed audit."),
   ("CA:50155.6.2@RTC50155.6.2.201410548/8", p30457_2u8),
   ("CA:50155.6.2@RTC50155.6.2.201410548/9", p30457_2u9),
   ("CA:50155.6.2@RTC50155.6.2.201410548/10", "(2) The feepayer shall:"),
   ("CA:50155.6.2@RTC50155.6.2.201410548/11", p43507_2u11),
   ("CA:50155.6.2@RTC50155.6.2.201410548/12", p32458_2u12),
   ("CA:50155.6.2@RTC50155.6.2.201410548/13", p45855_6_2u13)]

def ca_55306_2 := Procedure.bind "CA:55306.2" (Procedure.auditDuties true [.books,.records])
  ⟨"CA:55306.2@RTC55306.2.201410553", "e9ed9f55629e0592d64fc8e5895af46d18df3a6f73906a2a3062c98778b6ef7d"⟩
  [("CA:55306.2@RTC55306.2.201410553/0", p45855_6_2u0),
   ("CA:55306.2@RTC55306.2.201410553/1", "(1) The board shall identify all of the following:"),
   ("CA:55306.2@RTC55306.2.201410553/2", "(A) The audit period covered by the managed audit."),
   ("CA:55306.2@RTC55306.2.201410553/3", p43507_2u3),
   ("CA:55306.2@RTC55306.2.201410553/4", p45855_6_2u4),
   ("CA:55306.2@RTC55306.2.201410553/5", "(D) The records to be reviewed by the feepayer."),
   ("CA:55306.2@RTC55306.2.201410553/6", p43507_2u6),
   ("CA:55306.2@RTC55306.2.201410553/7", "(F) The time period for completion of the managed audit."),
   ("CA:55306.2@RTC55306.2.201410553/8", p30457_2u8),
   ("CA:55306.2@RTC55306.2.201410553/9", p30457_2u9),
   ("CA:55306.2@RTC55306.2.201410553/10", "(2) The feepayer shall:"),
   ("CA:55306.2@RTC55306.2.201410553/11", p43507_2u11),
   ("CA:55306.2@RTC55306.2.201410553/12", "(B) Make available to the board for verification all computations books and records examined pursuant to subparagraph (A)."),
   ("CA:55306.2@RTC55306.2.201410553/13", p45855_6_2u13)]

private def p60611_2u11 := "(A) Examine its books, records, and equipment to determine if it has any unreported tax liability for the audit period."
def ca_60611_2 := Procedure.bind "CA:60611.2" (Procedure.auditDuties false [.books,.records,.equipment])
  ⟨"CA:60611.2@RTC60611.2.201410558", "ab2d14633664aa7946801a42778ce632a06779618486e4e612ed8ca0aec9a109"⟩
  [("CA:60611.2@RTC60611.2.201410558/0", p30457_2u0),
   ("CA:60611.2@RTC60611.2.201410558/1", "(1) The board shall identify all of the following:"),
   ("CA:60611.2@RTC60611.2.201410558/2", "(A) The audit period covered by the managed audit."),
   ("CA:60611.2@RTC60611.2.201410558/3", "(B) The types of transactions covered by the managed audit."),
   ("CA:60611.2@RTC60611.2.201410558/4", p30457_2u4),
   ("CA:60611.2@RTC60611.2.201410558/5", "(D) The records to be reviewed by the taxpayer."),
   ("CA:60611.2@RTC60611.2.201410558/6", p30457_2u6),
   ("CA:60611.2@RTC60611.2.201410558/7", "(F) The time period for completion of the managed audit."),
   ("CA:60611.2@RTC60611.2.201410558/8", p30457_2u8),
   ("CA:60611.2@RTC60611.2.201410558/9", p30457_2u9),
   ("CA:60611.2@RTC60611.2.201410558/10", "(2) The taxpayer shall:"),
   ("CA:60611.2@RTC60611.2.201410558/11", p60611_2u11),
   ("CA:60611.2@RTC60611.2.201410558/12", "(B) Make available to the board for verification all computations and books, records, and equipment examined pursuant to subparagraph (A)."),
   ("CA:60611.2@RTC60611.2.201410558/13", p30457_2u13)]

def ca_7076_2 := Procedure.bind "CA:7076.2" (Procedure.auditDuties false [.books,.records,.equipment])
  ⟨"CA:7076.2@RTC7076.2.2003871", "6b543e0e0169a1be6e13b241f6fdb9e2b354d7f51e00ef9f47e76e1cecef35fe"⟩
  [("CA:7076.2@RTC7076.2.2003871/0", p30457_2u0),
   ("CA:7076.2@RTC7076.2.2003871/1", "(1) The board shall identify all of the following:"),
   ("CA:7076.2@RTC7076.2.2003871/2", "(A) The audit period covered by the managed audit."),
   ("CA:7076.2@RTC7076.2.2003871/3", "(B) The types of transactions covered by the managed audit."),
   ("CA:7076.2@RTC7076.2.2003871/4", p30457_2u4),
   ("CA:7076.2@RTC7076.2.2003871/5", "(D) The records to be reviewed by the taxpayer."),
   ("CA:7076.2@RTC7076.2.2003871/6", p30457_2u6),
   ("CA:7076.2@RTC7076.2.2003871/7", "(F) The time period for completion of the managed audit."),
   ("CA:7076.2@RTC7076.2.2003871/8", p30457_2u8),
   ("CA:7076.2@RTC7076.2.2003871/9", p30457_2u9),
   ("CA:7076.2@RTC7076.2.2003871/10", "(2) The taxpayer shall:"),
   ("CA:7076.2@RTC7076.2.2003871/11", p60611_2u11),
   ("CA:7076.2@RTC7076.2.2003871/12", "(B) Make available to the board for verification all computations, books, records, and equipment examined pursuant to subparagraph (A)."),
   ("CA:7076.2@RTC7076.2.2003871/13", p30457_2u13)]

def ca_8258_2 := Procedure.bind "CA:8258.2" (Procedure.auditDuties false [.books,.records])
  ⟨"CA:8258.2@RTC8258.2.20141053", "8cff5822d8226ed8cf730d2e409968ec3444ee7c41de200e6ed771d925e44188"⟩
  [("CA:8258.2@RTC8258.2.20141053/0", p30457_2u0),
   ("CA:8258.2@RTC8258.2.20141053/1", "(1) The board shall identify all of the following:"),
   ("CA:8258.2@RTC8258.2.20141053/2", "(A) The audit period covered by the managed audit."),
   ("CA:8258.2@RTC8258.2.20141053/3", "(B) The types of transactions covered by the managed audit."),
   ("CA:8258.2@RTC8258.2.20141053/4", p30457_2u4),
   ("CA:8258.2@RTC8258.2.20141053/5", "(D) The records to be reviewed by the taxpayer."),
   ("CA:8258.2@RTC8258.2.20141053/6", p30457_2u6),
   ("CA:8258.2@RTC8258.2.20141053/7", "(F) The time period for completion of the managed audit."),
   ("CA:8258.2@RTC8258.2.20141053/8", p30457_2u8),
   ("CA:8258.2@RTC8258.2.20141053/9", p30457_2u9),
   ("CA:8258.2@RTC8258.2.20141053/10", "(2) The taxpayer shall:"),
   ("CA:8258.2@RTC8258.2.20141053/11", p32458_2u11),
   ("CA:8258.2@RTC8258.2.20141053/12", p32458_2u12),
   ("CA:8258.2@RTC8258.2.20141053/13", p30457_2u13)]

def ca_9259_2 := Procedure.bind "CA:9259.2" (Procedure.auditDuties false [.books,.papers,.records,.equipment])
  ⟨"CA:9259.2@RTC9259.2.20141058", "f49af4f3ceac58abf07417cb727dcf9d8525dfe139d0dfc8dddbd35b078f0fb7"⟩
  [("CA:9259.2@RTC9259.2.20141058/0", p30457_2u0),
   ("CA:9259.2@RTC9259.2.20141058/1", "(1) The board shall identify all of the following:"),
   ("CA:9259.2@RTC9259.2.20141058/2", "(A) The audit period covered by the managed audit."),
   ("CA:9259.2@RTC9259.2.20141058/3", "(B) The types of transactions covered by the managed audit."),
   ("CA:9259.2@RTC9259.2.20141058/4", p30457_2u4),
   ("CA:9259.2@RTC9259.2.20141058/5", "(D) The records to be reviewed by the taxpayer."),
   ("CA:9259.2@RTC9259.2.20141058/6", p30457_2u6),
   ("CA:9259.2@RTC9259.2.20141058/7", "(F) The time period for completion of the managed audit."),
   ("CA:9259.2@RTC9259.2.20141058/8", p30457_2u8),
   ("CA:9259.2@RTC9259.2.20141058/9", p30457_2u9),
   ("CA:9259.2@RTC9259.2.20141058/10", "(2) The taxpayer shall:"),
   ("CA:9259.2@RTC9259.2.20141058/11", p30457_2u11),
   ("CA:9259.2@RTC9259.2.20141058/12", p30457_2u12),
   ("CA:9259.2@RTC9259.2.20141058/13", p30457_2u13)]

private def p30457_4u0 := "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the taxpayer in a manner to be determined by the board under law."
def ca_30457_4 := Procedure.bind "CA:30457.4" (Procedure.auditEnd)
  ⟨"CA:30457.4@RTC30457.4.201410515", "b9a3d95cf0f31452e63d6c8f255a21a673a0cac42b13b2148a731655d62155e9"⟩
  [("CA:30457.4@RTC30457.4.201410515/0", p30457_4u0)]

def ca_32458_4 := Procedure.bind "CA:32458.4" (Procedure.auditEnd)
  ⟨"CA:32458.4@RTC32458.4.201410520", "ead8134166ee03d71bf4c1899b383279909a716d7d16c123f01ab06336771304"⟩
  [("CA:32458.4@RTC32458.4.201410520/0", p30457_4u0)]

def ca_40177_4 := Procedure.bind "CA:40177.4" (Procedure.auditEnd)
  ⟨"CA:40177.4@RTC40177.4.201410525", "b380fc88d977f4f8dfd67212b470d900de5e50d93f49cdce2b835ccf16b6b779"⟩
  [("CA:40177.4@RTC40177.4.201410525/0", "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the electric utility in a manner to be determined by the board under law.")]

def ca_41133_4 := Procedure.bind "CA:41133.4" (Procedure.auditEnd)
  ⟨"CA:41133.4@RTC41133.4.2021432134", "6abb9d09ed40c5c9b3b361bf6ef9fb55fe3fa1aea10a3724c42996547ce942ab"⟩
  [("CA:41133.4@RTC41133.4.2021432134/0", "Upon completion of the managed audit and verification by the department, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the department. If the requirements for the managed audit are not satisfied, the department may proceed to examine the records of the service supplier or seller in a manner to be determined by the department under law.")]

def ca_43507_4 := Procedure.bind "CA:43507.4" (Procedure.auditEnd)
  ⟨"CA:43507.4@RTC43507.4.201410535", "6c6551e21e7168c4a6f26f9d7fe22ac99609169ad73a633875e2fb6de0ec2d51"⟩
  [("CA:43507.4@RTC43507.4.201410535/0", p30457_4u0)]

private def p45855_6_4u0 := "Upon completion of the managed audit and verification by the board, interest on any unpaid liability shall be computed at one-half the rate that would otherwise be imposed for liabilities covered by the audit period. Payment of the liabilities and interest shall be made within the time period specified by the board. If the requirements for the managed audit are not satisfied, the board may proceed to examine the records of the feepayer in a manner to be determined by the board under law."
def ca_45855_6_4 := Procedure.bind "CA:45855.6.4" (Procedure.auditEnd)
  ⟨"CA:45855.6.4@RTC45855.6.4.201410540", "f17b2ba19cad82ef8f35382b3bea1ac0f4506afb2496d02fe66f688c05f99e76"⟩
  [("CA:45855.6.4@RTC45855.6.4.201410540/0", p45855_6_4u0)]

def ca_46607_4 := Procedure.bind "CA:46607.4" (Procedure.auditEnd)
  ⟨"CA:46607.4@RTC46607.4.201410545", "71c21cabb2dd0236c894480394b3f3245e935f4fcd16ee965128caa0c1d7d566"⟩
  [("CA:46607.4@RTC46607.4.201410545/0", p45855_6_4u0)]

def ca_50155_6_4 := Procedure.bind "CA:50155.6.4" (Procedure.auditEnd)
  ⟨"CA:50155.6.4@RTC50155.6.4.201410550", "9319fb7964567c5f725f01b7fbea1e9befd1674672989cf8e05f8c697892a809"⟩
  [("CA:50155.6.4@RTC50155.6.4.201410550/0", p45855_6_4u0)]

def ca_55306_4 := Procedure.bind "CA:55306.4" (Procedure.auditEnd)
  ⟨"CA:55306.4@RTC55306.4.201410555", "c836b3784145824f092f7199b887a156684370cf64b8d42e87f748bebf6bc569"⟩
  [("CA:55306.4@RTC55306.4.201410555/0", p45855_6_4u0)]

def ca_60611_4 := Procedure.bind "CA:60611.4" (Procedure.auditEnd)
  ⟨"CA:60611.4@RTC60611.4.201410560", "3c738b566a746d74275d2a17522da0d3ad0b673bdd384ead8677d51983b6bfea"⟩
  [("CA:60611.4@RTC60611.4.201410560/0", p30457_4u0)]

def ca_7076_4 := Procedure.bind "CA:7076.4" (Procedure.auditEnd)
  ⟨"CA:7076.4@RTC7076.4.2003871", "df318fb5c0e1fc70019aeaf750d851f5e6a398a9660596c5ca8c9b7c1aa4814d"⟩
  [("CA:7076.4@RTC7076.4.2003871/0", p30457_4u0)]

def ca_8258_4 := Procedure.bind "CA:8258.4" (Procedure.auditEnd)
  ⟨"CA:8258.4@RTC8258.4.20141055", "cd6fb7ab7395368e42cdecb961dbdaa3bd00b5618c5bcb40d8f51d76a4cef536"⟩
  [("CA:8258.4@RTC8258.4.20141055/0", p30457_4u0)]

def ca_9259_4 := Procedure.bind "CA:9259.4" (Procedure.auditEnd)
  ⟨"CA:9259.4@RTC9259.4.201410510", "ed48ccf72c1af3074bcdf41c57bd7215519f254957762ac3a9a325b759767ba7"⟩
  [("CA:9259.4@RTC9259.4.201410510/0", p30457_4u0)]

def ca_13106 := Procedure.bind "CA:13106" (Procedure.award true)
  ⟨"CA:13106@RTC13106.1961740", "cbf196b425f53cb4a56e0cc9047a6a62941739cab107af97b99dd40f65f1bba4"⟩
  [("CA:13106@RTC13106.1961740/0", "If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any taxes due and payable from the plaintiff. The balance of the judgment shall be refunded to the plaintiff.")]

private def p32416u0 := "If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any taxes due from the plaintiff, and the balance shall be refunded to the plaintiff."
def ca_32416 := Procedure.bind "CA:32416" (Procedure.award false)
  ⟨"CA:32416@RTC32416.19551842", "c962edf8cc8f3a504928499f62d46b5a55ff3dd35f8d7c0ecdcf82ab24028f6b"⟩
  [("CA:32416@RTC32416.19551842/0", p32416u0)]

private def p40129u0 := "If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any surcharge due and payable from the plaintiff. The balance of the judgment shall be refunded to the plaintiff."
def ca_40129 := Procedure.bind "CA:40129" (Procedure.award true)
  ⟨"CA:40129@RTC40129.1974991", "d216aa7ab1d1e7f542de755f9e1450716288a3b3f4a8e392b3dcf8f46437b525"⟩
  [("CA:40129@RTC40129.1974991/0", p40129u0)]

def ca_41112 := Procedure.bind "CA:41112" (Procedure.award true)
  ⟨"CA:41112@RTC41112.1976443", "e8db25c2e0a472a77723831bc0c5c0fe96552d909b3c92ac90e1ed622f7da4ce"⟩
  [("CA:41112@RTC41112.1976443/0", p40129u0)]

def ca_43476 := Procedure.bind "CA:43476" (Procedure.award false)
  ⟨"CA:43476@RTC43476.19817563", "ead760f5d458aa9ad1338009aa6fdffd6ddc4c1f5aa9d934b43bd91f36169736"⟩
  [("CA:43476@RTC43476.19817563/0", p32416u0)]

private def p45706u0 := "If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any fees due from the plaintiff, and the balance shall be refunded to the plaintiff."
def ca_45706 := Procedure.bind "CA:45706" (Procedure.award false)
  ⟨"CA:45706@RTC45706.198713196", "e656642a6f865dadf5739268e3abcdb47f8ae00951b7e484320d7b25082fa140"⟩
  [("CA:45706@RTC45706.198713196/0", p45706u0)]

def ca_46526 := Procedure.bind "CA:46526" (Procedure.award false)
  ⟨"CA:46526@RTC46526.19913006", "14c25573d37367f0ae845fda36559e2a61dda67fb87039f78c746c93c1029c69"⟩
  [("CA:46526@RTC46526.19913006/0", p45706u0)]

def ca_55246 := Procedure.bind "CA:55246" (Procedure.award false)
  ⟨"CA:55246@RTC55246.19924071", "8307adbcc5e088b234bf24ae650c50bbdb423dad112f277425da2b9b2aa26d35"⟩
  [("CA:55246@RTC55246.19924071/0", "If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any fee due from the plaintiff, and the balance shall be refunded to the plaintiff.")]

def ca_6935 := Procedure.bind "CA:6935" (Procedure.award true)
  ⟨"CA:6935@RTC6935.1945926", "1f8bdc35eeec5b58356cb6effeca1c9660280b6e438fcf602fb2ccd74bb70cbb"⟩
  [("CA:6935@RTC6935.1945926/0", "If judgment is rendered for the plaintiff, the amount of the judgment shall first be credited on any sales or use tax or amount of use tax due and payable from the plaintiff. The balance of the judgment shall be refunded to the plaintiff.")]

private def p30459_4u0 := "(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in a form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:"
private def p30459_4u1 := "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by board error."
private def p30459_4u2 := "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the board and provided the board with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the board for reasonable cause."
private def p30459_4u3 := "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the board shall respond to the claim. If the board denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim."
def ca_30459_4 := Procedure.bind "CA:30459.4" (Procedure.bankRefund)
  ⟨"CA:30459.4@RTC30459.4.20132533", "bc6ab9d023d5cef68c6aed5d6a3ec3e7e08021cfd800900b26524be47eebcff8"⟩
  [("CA:30459.4@RTC30459.4.20132533/0", p30459_4u0),
   ("CA:30459.4@RTC30459.4.20132533/1", p30459_4u1),
   ("CA:30459.4@RTC30459.4.20132533/2", p30459_4u2),
   ("CA:30459.4@RTC30459.4.20132533/3", p30459_4u3)]

def ca_32474 := Procedure.bind "CA:32474" (Procedure.bankRefund)
  ⟨"CA:32474@RTC32474.20132534", "90409c003b09d786808212ac3d6178fb80d273a0df7ef7e2d26e6969e3dd83a5"⟩
  [("CA:32474@RTC32474.20132534/0", p30459_4u0),
   ("CA:32474@RTC32474.20132534/1", p30459_4u1),
   ("CA:32474@RTC32474.20132534/2", p30459_4u2),
   ("CA:32474@RTC32474.20132534/3", p30459_4u3)]

def ca_40214 := Procedure.bind "CA:40214" (Procedure.bankRefund)
  ⟨"CA:40214@RTC40214.20132535", "12b055e94605e03dce787693fe0a53addc269ce70a764cd35962cbadb1a6d0ad"⟩
  [("CA:40214@RTC40214.20132535/0", p30459_4u0),
   ("CA:40214@RTC40214.20132535/1", p30459_4u1),
   ("CA:40214@RTC40214.20132535/2", p30459_4u2),
   ("CA:40214@RTC40214.20132535/3", p30459_4u3)]

def ca_41174 := Procedure.bind "CA:41174" (Procedure.bankRefund)
  ⟨"CA:41174@RTC41174.2021432150", "ac5d8dfbff612e587be65cfeb4ccf41bb4587f152569e27396905c21efaab662"⟩
  [("CA:41174@RTC41174.2021432150/0", "(a) A taxpayer may file a claim with the department for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the department. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the department that shall be in a form as may be prescribed by the department. In order for the department to grant a claim, the department shall determine that both of the following conditions have been satisfied:"),
   ("CA:41174@RTC41174.2021432150/1", "(1) The erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action was caused by department error."),
   ("CA:41174@RTC41174.2021432150/2", "(2) Prior to the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action, the taxpayer responded to all contacts by the department and provided the department with any requested information or documentation sufficient to establish the taxpayer’s position. This provision may be waived by the department for reasonable cause."),
   ("CA:41174@RTC41174.2021432150/3", "(b) Claims pursuant to this section shall be filed within 90 days from the date the bank and third-party charges were incurred by the taxpayer. Within 30 days from the date the claim is received, the department shall respond to the claim. If the department denies the claim, the taxpayer shall be notified in writing of the reason or reasons for the denial of the claim.")]

def ca_43525 := Procedure.bind "CA:43525" (Procedure.bankRefund)
  ⟨"CA:43525@RTC43525.20132537", "067f2590cda99a8f150d17e15c3b0fb70d315c1a6cfcb1836d0dad725b7371da"⟩
  [("CA:43525@RTC43525.20132537/0", p30459_4u0),
   ("CA:43525@RTC43525.20132537/1", p30459_4u1),
   ("CA:43525@RTC43525.20132537/2", p30459_4u2),
   ("CA:43525@RTC43525.20132537/3", p30459_4u3)]

def ca_55335 := Procedure.bind "CA:55335" (Procedure.bankRefund)
  ⟨"CA:55335@RTC55335.201325311", "b8f45472efd4ee597389ae128bf2091a17da824e64982d1967a36d2d6fe412e3"⟩
  [("CA:55335@RTC55335.201325311/0", p30459_4u0),
   ("CA:55335@RTC55335.201325311/1", p30459_4u1),
   ("CA:55335@RTC55335.201325311/2", p30459_4u2),
   ("CA:55335@RTC55335.201325311/3", p30459_4u3)]

def ca_60633_1 := Procedure.bind "CA:60633.1" (Procedure.bankRefund)
  ⟨"CA:60633.1@RTC60633.1.201325312", "e60cb0b449d4a256cef72faf4e0a437e57c08aee810c8c34ac2e578c503b7e86"⟩
  [("CA:60633.1@RTC60633.1.201325312/0", p30459_4u0),
   ("CA:60633.1@RTC60633.1.201325312/1", p30459_4u1),
   ("CA:60633.1@RTC60633.1.201325312/2", p30459_4u2),
   ("CA:60633.1@RTC60633.1.201325312/3", p30459_4u3)]

def ca_7096 := Procedure.bind "CA:7096" (Procedure.bankRefund)
  ⟨"CA:7096@RTC7096.20132531", "c6cbff3731da0dd0edd13d37040406fca45158300d60a8fb1af0d82d4c6934b4"⟩
  [("CA:7096@RTC7096.20132531/0", "(a) A taxpayer may file a claim with the board for reimbursement of bank charges and any other reasonable third-party check charge fees incurred by the taxpayer as the direct result of an erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action by the board. Bank and third-party charges include a financial institution’s or third party’s customary charge for complying with the levy or notice to withhold instructions and reasonable charges for overdrafts that are a direct consequence of the erroneous levy or notice to withhold, erroneous processing action, or erroneous collection action. The charges are those paid by the taxpayer and not waived or reimbursed by the financial institution or third party. Each claimant applying for reimbursement shall file a claim with the board that shall be in the form as may be prescribed by the board. In order for the board to grant a claim, the board shall determine that both of the following conditions have been satisfied:"),
   ("CA:7096@RTC7096.20132531/1", p30459_4u1),
   ("CA:7096@RTC7096.20132531/2", p30459_4u2),
   ("CA:7096@RTC7096.20132531/3", p30459_4u3)]

def ca_9274 := Procedure.bind "CA:9274" (Procedure.bankRefund)
  ⟨"CA:9274@RTC9274.20132532", "8b5f5eca0803b90de9445977bd47ddce29b502b5b22389afe86482ab1426cc77"⟩
  [("CA:9274@RTC9274.20132532/0", p30459_4u0),
   ("CA:9274@RTC9274.20132532/1", p30459_4u1),
   ("CA:9274@RTC9274.20132532/2", p30459_4u2),
   ("CA:9274@RTC9274.20132532/3", p30459_4u3)]

def ca_6903 := Procedure.bind "CA:6903" (Procedure.barVendorClaim)
  ⟨"CA:6903@RTC6903.19897685", "e764fa9b8f9460b9d80d71190fb2f26ea7a5d88df240d07bc4e35d4b3a8fe474"⟩
  [("CA:6903@RTC6903.19897685/0", "(a) No credit or refund of any amount paid pursuant to Chapter 3 (commencing with Section 6201) shall be allowed to any person on the ground that the storage, use, or other consumption of the property is exempted under Section 6401 unless the person establishes to the satisfaction of the board that his or her vendor has paid the sales tax to the state with respect to the sale of the property."),
   ("CA:6903@RTC6903.19897685/1", "(b) For purposes of this section, “amount paid pursuant to Chapter 3 (commencing with Section 6201)” does not include any payment or payments made pursuant to a determination made by the board under Articles 2 (commencing with Section 6481) and 3 (commencing with Section 6511) of Chapter 5.")]

private def p38631u0 := "If any amount has been illegally determined either by the person filing the return or by the department, the department shall set forth that fact in its records, certify the amount determined to be in excess of the amount legally due and the person against whom the determination was made, and authorize the cancellation of the amount upon the records of the department. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination."
def ca_38631 := Procedure.bind "CA:38631" (Procedure.cancelIllegal)
  ⟨"CA:38631@RTC38631.202247449", "c89564ba1fc8690ef2cceeddd9fda1a7aa9d0373e8c18c6ce8d013740a47ba6d"⟩
  [("CA:38631@RTC38631.202247449/0", p38631u0)]

def ca_40121 := Procedure.bind "CA:40121" (Procedure.cancelIllegal)
  ⟨"CA:40121@RTC40121.202247454", "ed9a15b7fdf11289dc39ea85126c9313f6aa43e5726f0566cbd86e31485e0826"⟩
  [("CA:40121@RTC40121.202247454/0", p38631u0)]

def ca_41107 := Procedure.bind "CA:41107" (Procedure.cancelIllegal)
  ⟨"CA:41107@RTC41107.202247462", "b51ed7b00e5fad283cf15a53be3fa1fdc0e3a8af7bd5588acf9366b6d7451a1b"⟩
  [("CA:41107@RTC41107.202247462/0", p38631u0)]

def ca_6981 := Procedure.bind "CA:6981" (Procedure.cancelIllegal)
  ⟨"CA:6981@RTC6981.20224749", "b3e53eb3775a4771fdbdfbdd428b6285035dda094c0719385302b26affc92516"⟩
  [("CA:6981@RTC6981.20224749/0", p38631u0)]

def ca_9196 := Procedure.bind "CA:9196" (Procedure.cancelIllegal)
  ⟨"CA:9196@RTC9196.202247423", "f5b85e8142e21edef1470035d0f1735692290acb4c7565d99b52c7c56539da69"⟩
  [("CA:9196@RTC9196.202247423/0", p38631u0)]

private def p38613u1 := "Failure to bring action within the time specified constitutes a waiver of any demand against the state on account of alleged overpayments."
def ca_38613 := Procedure.bind "CA:38613" (Procedure.cityAction)
  ⟨"CA:38613@RTC38613.198749835", "7a9a53d5fa7500753d372d68fadc0bb540a20f9d57eca552641c01369fb9984e"⟩
  [("CA:38613@RTC38613.198749835/0", "Within 90 days after the mailing of the notice of the board’s action upon a claim filed pursuant to Article 1 (commencing with Section 38601), the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."),
   ("CA:38613@RTC38613.198749835/1", p38613u1)]

def ca_6933 := Procedure.bind "CA:6933" (Procedure.cityAction)
  ⟨"CA:6933@RTC6933.1984144192", "0083a6e8a5d47a28968b38e06f87744b817f2f137a196f3ff0fddea80f8ee519"⟩
  [("CA:6933@RTC6933.1984144192/0", "Within 90 days after the mailing of the notice of the board’s action upon a claim filed pursuant to Article 1 (commencing with Section 6901), the claimant may bring an action against the board on the grounds set forth in the claim in a court of competent jurisdiction in any city or city and county of this state in which the Attorney General has an office for the recovery of the whole or any part of the amount with respect to which the claim has been disallowed."),
   ("CA:6933@RTC6933.1984144192/1", p38613u1)]

private def p11554u0 := "The claim shall be in writing and shall state the specific grounds upon which it is founded."
def ca_11554 := Procedure.bind "CA:11554" (Procedure.claimGrounds)
  ⟨"CA:11554@RTC11554.194141", "89847be5b6e5cd30b9693d5a5ba944c9391b9d872cec08e5317e5d17c6148128"⟩
  [("CA:11554@RTC11554.194141/0", p11554u0)]

private def p38603u0 := "Every claim shall be in writing and shall state the specific grounds upon which the claim is founded."
def ca_38603 := Procedure.bind "CA:38603" (Procedure.claimGrounds)
  ⟨"CA:38603@RTC38603.1976176", "f639abb1b6373bd2ff849ab63cbaeadd9ba90585cea5259abccea423e7f4a688"⟩
  [("CA:38603@RTC38603.1976176/0", p38603u0)]

def ca_40113 := Procedure.bind "CA:40113" (Procedure.claimGrounds)
  ⟨"CA:40113@RTC40113.1974991", "6891cbeeaf8bd0ef1737864a10d6d8d939d0a13cdb1a2bd6dc66ca7c51efd9de"⟩
  [("CA:40113@RTC40113.1974991/0", p38603u0)]

def ca_41102 := Procedure.bind "CA:41102" (Procedure.claimGrounds)
  ⟨"CA:41102@RTC41102.1976443", "5f6f56da98762f24266ed9cd2a252ef35377b0678c08ba815fd5ce2eb8627e1c"⟩
  [("CA:41102@RTC41102.1976443/0", p38603u0)]

def ca_60523 := Procedure.bind "CA:60523" (Procedure.claimGrounds)
  ⟨"CA:60523@RTC60523.199491217", "3d0ab09ee09e683b86fdcdb40ccabfa1d2f80feb2f6f85fd7a6ab69696e3d0ac"⟩
  [("CA:60523@RTC60523.199491217/0", p11554u0)]

def ca_8129 := Procedure.bind "CA:8129" (Procedure.claimGrounds)
  ⟨"CA:8129@RTC8129.194137", "671728bb26c989f5f1eef3ed199ee877b4aa105ebab234e5a0f36cf0df804f1c"⟩
  [("CA:8129@RTC8129.194137/0", p11554u0)]

def ca_9153 := Procedure.bind "CA:9153" (Procedure.claimGrounds)
  ⟨"CA:9153@RTC9153.194138", "d8249c99bc05f98015c8a03795407bdb2f694b294264a03dac57a8c183608a9a"⟩
  [("CA:9153@RTC9153.194138/0", p11554u0)]

def ca_6904 := Procedure.bind "CA:6904" (Procedure.classFiling)
  ⟨"CA:6904@RTC6904.1987385", "bc0dcfafe8fca0e5964af3374fddb1d19fe415196961446366666e79dfa7a2b0"⟩
  [("CA:6904@RTC6904.1987385/0", "(a) Every claim shall be in writing and shall state the specific grounds upon which the claim is founded."),
   ("CA:6904@RTC6904.1987385/1", "(b) A claim filed for or on behalf of a class of taxpayers shall do all of the following:"),
   ("CA:6904@RTC6904.1987385/2", "(1) Be accompanied by written authorization from each taxpayer sought to be included in the class."),
   ("CA:6904@RTC6904.1987385/3", "(2) Be signed by each taxpayer or taxpayer’s authorized representative."),
   ("CA:6904@RTC6904.1987385/4", "(3) State the specific grounds on which the claim is founded.")]

private def p30458_6u0 := "The board shall develop and implement a program that will evaluate an individual employee’s or officer’s performance with respect to his or her contact with taxpayers. The development and implementation of the program shall be coordinated with the Taxpayers’ Rights Advocate."
def ca_30458_6 := Procedure.bind "CA:30458.6" (Procedure.contactReview)
  ⟨"CA:30458.6@RTC30458.6.19924386", "fea268ee51773e622d52f19337235e130c33e0c6f31153efd21221bdb932f36b"⟩
  [("CA:30458.6@RTC30458.6.19924386/0", p30458_6u0)]

def ca_32466 := Procedure.bind "CA:32466" (Procedure.contactReview)
  ⟨"CA:32466@RTC32466.19924388", "464de9240135c81c87ab6589ca1d913db627a218f24321a115666f320c296033"⟩
  [("CA:32466@RTC32466.19924388/0", p30458_6u0)]

def ca_40206 := Procedure.bind "CA:40206" (Procedure.contactReview)
  ⟨"CA:40206@RTC40206.19924389", "6ff4843f68e4c079f3bd62cf974e163e987c2f0f0cc33b053f4e04028643e4aa"⟩
  [("CA:40206@RTC40206.19924389/0", p30458_6u0)]

def ca_43517 := Procedure.bind "CA:43517" (Procedure.contactReview)
  ⟨"CA:43517@RTC43517.199243812", "846ba0ed7f0119af40bcf27c6bea455c2295ecbdc919d6f48f47288d6cc52763"⟩
  [("CA:43517@RTC43517.199243812/0", p30458_6u0)]

def ca_55327 := Procedure.bind "CA:55327" (Procedure.contactReview)
  ⟨"CA:55327@RTC55327.19924071", "f832b8c2ff16baa952adf01b377d14206c098bb81d8677c5790e5f0ad76433ba"⟩
  [("CA:55327@RTC55327.19924071/0", p30458_6u0)]

def ca_60627 := Procedure.bind "CA:60627" (Procedure.contactReview)
  ⟨"CA:60627@RTC60627.199491217", "5f1af93144e98f9be7f15937f59cec46abd99ce8ff5e1ef1086dd9a1b7b0d9db"⟩
  [("CA:60627@RTC60627.199491217/0", p30458_6u0)]

def ca_8266 := Procedure.bind "CA:8266" (Procedure.contactReview)
  ⟨"CA:8266@RTC8266.19924382", "a7638627eb774aaa0c43300c12ab85552e946d9ef3ad857dd0c61213f211e010"⟩
  [("CA:8266@RTC8266.19924382/0", p30458_6u0)]

def ca_9266 := Procedure.bind "CA:9266" (Procedure.contactReview)
  ⟨"CA:9266@RTC9266.19924384", "f6099e5ba24ef9006c79b37b1ad2b45be5622ab267ca88e550a9bd5980e7dd74"⟩
  [("CA:9266@RTC9266.19924384/0", p30458_6u0)]

private def p17028u0 := "The provisions of this code insofar as they are substantially the same as existing statutory provisions relating to the same subject matter shall be construed as restatements and continuations thereof, and not as new enactments."
def ca_17028 := Procedure.bind "CA:17028" (Procedure.continuation)
  ⟨"CA:17028@RTC17028.1955939", "e274a7d6a52ab00e83a89252fd18f1479107e91835161f7ba3b1f2bdd0357e5f"⟩
  [("CA:17028@RTC17028.1955939/0", p17028u0)]

def ca_23052 := Procedure.bind "CA:23052" (Procedure.continuation)
  ⟨"CA:23052@RTC23052.1955938", "4053e7ecfa429605d2408e1e094138a8c5a08a9136fbeebc8dea26d3b45fae6d"⟩
  [("CA:23052@RTC23052.1955938/0", p17028u0)]

private def p32006u0 := "The provisions of this part insofar as they are substantially the same as existing provisions of law relating to the same subject matter shall be construed as restatements and continuations and not as new enactments."
def ca_32006 := Procedure.bind "CA:32006" (Procedure.continuation)
  ⟨"CA:32006@RTC32006.19551842", "04ee43fdd017a82f82904789cd921275f838234de07571a4aa69233ca7ccdbc6"⟩
  [("CA:32006@RTC32006.19551842/0", p32006u0)]

def ca_43004 := Procedure.bind "CA:43004" (Procedure.continuation)
  ⟨"CA:43004@RTC43004.19817563", "9743a73650c2aa9607ac113d0aba332f9c75f3156a512aec862998cecd3d90b0"⟩
  [("CA:43004@RTC43004.19817563/0", p32006u0)]

private def p45004u0 := "The provisions of this part, insofar as they are substantially the same as existing provisions of law relating to the same subject matter, shall be construed as restatements and continuations and not as new enactments."
def ca_45004 := Procedure.bind "CA:45004" (Procedure.continuation)
  ⟨"CA:45004@RTC45004.198713196", "f5bb62d0bef66a086d97069aac2c861911edb4124ce3208829229e10a6414cb8"⟩
  [("CA:45004@RTC45004.198713196/0", p45004u0)]

def ca_46004 := Procedure.bind "CA:46004" (Procedure.continuation)
  ⟨"CA:46004@RTC46004.19913006", "ef441b883839c77828638199cff868f911a1facd6e0019e0fcc2bc1b3a0f0a0e"⟩
  [("CA:46004@RTC46004.19913006/0", p45004u0)]

def ca_50104 := Procedure.bind "CA:50104" (Procedure.continuation)
  ⟨"CA:50104@RTC50104.198914426", "2b99108619fb385966d650d6d7f07c36795219e2d02b28dd54b2c05653a1c02a"⟩
  [("CA:50104@RTC50104.198914426/0", p45004u0)]

def ca_19251 := Procedure.bind "CA:19251" (Procedure.cumulative)
  ⟨"CA:19251@RTC19251.19933126", "d4770c74fd2a7034e460109d3f3ca5c2d1a4ffa0e981631ea1bc92526ab1a38f"⟩
  [("CA:19251@RTC19251.19933126/0", "The remedies of the state provided for in this chapter are cumulative, and no action taken by the Franchise Tax Board constitutes an election by the state to pursue any remedy to the exclusion of any other remedy for which provision is made in this part.")]

def ca_30214 := Procedure.bind "CA:30214" (Procedure.cumulative)
  ⟨"CA:30214@RTC30214.200389010", "d022b40e3c353245ffabc486c05a316c9e9e7ad644e4746599afc32ab408d2b1"⟩
  [("CA:30214@RTC30214.200389010/0", "The foregoing remedies of the state are cumulative.")]

private def p45606u0 := "The remedies of the state provided for in this chapter are cumulative, and no action taken by the board or by the Attorney General constitutes an election by the state or any of its officers to pursue any remedy to the exclusion of any other remedy for which provision is made in this part."
def ca_45606 := Procedure.bind "CA:45606" (Procedure.cumulative)
  ⟨"CA:45606@RTC45606.198713196", "4457b6488d4d7b8f87659aa921b11b5ade0796524538ca67d8304b10118f6b13"⟩
  [("CA:45606@RTC45606.198713196/0", p45606u0)]

def ca_50137 := Procedure.bind "CA:50137" (Procedure.cumulative)
  ⟨"CA:50137@RTC50137.198914426", "1f326f3ae542eb6952a75a4905bdef585058147c2dc60136815253292173cd6f"⟩
  [("CA:50137@RTC50137.198914426/0", p45606u0)]

def ca_55206 := Procedure.bind "CA:55206" (Procedure.cumulative)
  ⟨"CA:55206@RTC55206.19924071", "5b77defbacfe1a4aa1c2383c3a46878e9ccc1968a718901ea7802a2ad866f2e1"⟩
  [("CA:55206@RTC55206.19924071/0", p45606u0)]

def ca_60365 := Procedure.bind "CA:60365" (Procedure.cumulative)
  ⟨"CA:60365@RTC60365.199491217", "af7d9460e38c00d0e4ef9a60c6ae6f762bd66bab514ac642341a9d16bdd27cb9"⟩
  [("CA:60365@RTC60365.199491217/0", "The foregoing remedies of the state are cumulative.")]

def ca_60491 := Procedure.bind "CA:60491" (Procedure.cumulative)
  ⟨"CA:60491@RTC60491.199491217", "d2766d61883bce55f03ace93391f46246bc53f3053ba2c07c58ae6e062b77788"⟩
  [("CA:60491@RTC60491.199491217/0", "The remedies of the state provided for in this chapter are cumulative, and no action taken by the board constitutes an election by the state to pursue any remedy to the exclusion of any other remedy for which provision is made in this part.")]

def ca_7731 := Procedure.bind "CA:7731" (Procedure.cumulative)
  ⟨"CA:7731@RTC7731.2000105312", "477271b7d7468e22afdc0e7dee1109a18246bd08adfc614118c7981ec7662a61"⟩
  [("CA:7731@RTC7731.2000105312/0", "The foregoing remedies of the state are cumulative.")]

private def p30207_1u0 := "In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof."
def ca_30207_1 := Procedure.bind "CA:30207.1" (Procedure.deathNotice)
  ⟨"CA:30207.1@RTC30207.1.202449936", "8726a2a4ac010108d7079a34c9a50cc3388259d7de5c80e2f87e913a3e36063b"⟩
  [("CA:30207.1@RTC30207.1.202449936/0", p30207_1u0)]

def ca_32272_1 := Procedure.bind "CA:32272.1" (Procedure.deathNotice)
  ⟨"CA:32272.1@RTC32272.1.202449947", "9da01a123d45aced7edf6adc4d062fcdc393fd0f15888d9d1f8a6033b1be5a43"⟩
  [("CA:32272.1@RTC32272.1.202449947/0", "In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the board, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof.")]

def ca_38418 := Procedure.bind "CA:38418" (Procedure.deathNotice)
  ⟨"CA:38418@RTC38418.202449957", "590c1d4fc67b54b1b1bfd15a0bfd7a591d4700ffd78ece630bf65834522e9a00"⟩
  [("CA:38418@RTC38418.202449957/0", p30207_1u0)]

private def p40078u0 := "In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the surcharge or any portion thereof."
def ca_40078 := Procedure.bind "CA:40078" (Procedure.deathNotice)
  ⟨"CA:40078@RTC40078.202449967", "bc7f40a4ef490583b7995141ac2b1bb771ddc6f425e202451bb1281b8167571b"⟩
  [("CA:40078@RTC40078.202449967/0", p40078u0)]

def ca_41077 := Procedure.bind "CA:41077" (Procedure.deathNotice)
  ⟨"CA:41077@RTC41077.202449973", "17d75c910b54bf33e6f7f950af26aa1a339b3bfe1d6b86a6d2863c3d768b78dc"⟩
  [("CA:41077@RTC41077.202449973/0", p40078u0)]

def ca_43203 := Procedure.bind "CA:43203" (Procedure.deathNotice)
  ⟨"CA:43203@RTC43203.202449982", "87b27d978f457eb6f11f7e1158c2f017653614ab864c128c0f1bdeb5f2d880b0"⟩
  [("CA:43203@RTC43203.202449982/0", "In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the California Department of Tax and Fee Administration, by the fiduciary of the estate or trust or by any other person liable for the tax or any portion thereof.")]

private def p46204u0 := "In the case of a deficiency arising under this part during the lifetime of a decedent, a notice of deficiency determination shall be served within four months after written request therefor, in the form required by the department, by the fiduciary of the estate or trust or by any other person liable for the fee or any portion thereof."
def ca_46204 := Procedure.bind "CA:46204" (Procedure.deathNotice)
  ⟨"CA:46204@RTC46204.202449998", "5656ab2355d2b7565e2a6bd790bced008d8ecb56004e3ae5e3da3113307ff148"⟩
  [("CA:46204@RTC46204.202449998/0", p46204u0)]

def ca_55063 := Procedure.bind "CA:55063" (Procedure.deathNotice)
  ⟨"CA:55063@RTC55063.2024499113", "15fb17e3e61846f3853396783e0ffd8c9c675c9dfab9c2882391ab79e0e96a7a"⟩
  [("CA:55063@RTC55063.2024499113/0", p46204u0)]

def ca_60316 := Procedure.bind "CA:60316" (Procedure.deathNotice)
  ⟨"CA:60316@RTC60316.2024499121", "1d7b215ab899e2eea0d9a1f73bcea412d01fcb4a48b1383cf299f45d6d2af174"⟩
  [("CA:60316@RTC60316.2024499121/0", p30207_1u0)]

def ca_6487_1 := Procedure.bind "CA:6487.1" (Procedure.deathNotice)
  ⟨"CA:6487.1@RTC6487.1.20244996", "5f8c5898af8f0238e0563bbf3fffab7a897f20a7dc5824c51f20e8aedd449624"⟩
  [("CA:6487.1@RTC6487.1.20244996/0", p30207_1u0)]

def ca_7675_1 := Procedure.bind "CA:7675.1" (Procedure.deathNotice)
  ⟨"CA:7675.1@RTC7675.1.202449919", "a298be1416c4a122c7048a02564ada077a01fdb8ddb2339ac1b711bb5e55ab82"⟩
  [("CA:7675.1@RTC7675.1.202449919/0", p30207_1u0)]

def ca_8782_1 := Procedure.bind "CA:8782.1" (Procedure.deathNotice)
  ⟨"CA:8782.1@RTC8782.1.202449924", "ad5a51cfe81b1f3b5cc27dc2f266875e63d5ae2ac87aa85596958d0b6290089f"⟩
  [("CA:8782.1@RTC8782.1.202449924/0", p30207_1u0)]

private def p45604u0 := "If, during the effective period of the notice to withhold, any person so notified makes any transfer or disposition of the property or debts required to be withheld, to the extent of the value of the property or the amount of the debts thus transferred or paid, he or she shall be liable to the state for any indebtedness due under this part from the person with respect to whose obligation the notice was given, if solely by reason of that transfer or disposition, the state is unable to recover the indebtedness of the person with respect to whose obligation the notice was given."
def ca_45604 := Procedure.bind "CA:45604" (Procedure.debtorWithheld)
  ⟨"CA:45604@RTC45604.198713196", "db3850cc097f23713adadbdf8152f495b791201db78da48e8d6b9ea9759abd8f"⟩
  [("CA:45604@RTC45604.198713196/0", p45604u0)]

def ca_46405 := Procedure.bind "CA:46405" (Procedure.debtorWithheld)
  ⟨"CA:46405@RTC46405.19913006", "a2fbd8cbdc44e44c59a8b4ef30918b25b5cda4ffad84b8be0ae8f96d52658c8c"⟩
  [("CA:46405@RTC46405.19913006/0", p45604u0)]

def ca_55204 := Procedure.bind "CA:55204" (Procedure.debtorWithheld)
  ⟨"CA:55204@RTC55204.19924071", "2d0dc368fc912d110ca92e13de2ef1b0f35d0696e7857baf1020bb11d4c44986"⟩
  [("CA:55204@RTC55204.19924071/0", p45604u0)]

private def p11574u0 := "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."
def ca_11574 := Procedure.bind "CA:11574" (Procedure.deemedDenied)
  ⟨"CA:11574@RTC11574.1957808", "610514d63e05a3856576a7cc7b67241942d6440869ff94f91a97237c1fcf373f"⟩
  [("CA:11574@RTC11574.1957808/0", p11574u0)]

def ca_32414 := Procedure.bind "CA:32414" (Procedure.deemedDenied)
  ⟨"CA:32414@RTC32414.19551842", "e79c701b3942b6f55db39c8f6475cb702ab819df299ba766d754d7fd97b9dc78"⟩
  [("CA:32414@RTC32414.19551842/0", p11574u0)]

private def p38614u0 := "If the board fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the board of its action on the claim, consider the claim disallowed and bring an action against the board on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment."
def ca_38614 := Procedure.bind "CA:38614" (Procedure.deemedDenied)
  ⟨"CA:38614@RTC38614.1976176", "6872232790c065eaf6408d98ec9c589fddaabdcc141a1f2c2138b4172e0a438f"⟩
  [("CA:38614@RTC38614.1976176/0", p38614u0)]

def ca_40128 := Procedure.bind "CA:40128" (Procedure.deemedDenied)
  ⟨"CA:40128@RTC40128.1974991", "742650506ab6d8b8dc0f4d7cc393be51bfd9a13b0bf8713761ceec74a883b14a"⟩
  [("CA:40128@RTC40128.1974991/0", p38614u0)]

def ca_41111 := Procedure.bind "CA:41111" (Procedure.deemedDenied)
  ⟨"CA:41111@RTC41111.2021432109", "18283b200885295e5e0bf4c462569f1107e366bceb96b3d4649502e3a95a78f7"⟩
  [("CA:41111@RTC41111.2021432109/0", "If the department fails to mail notice of action on a claim within six months after the claim is filed, the claimant may, prior to the mailing of notice by the department of its action on the claim, consider the claim disallowed and bring an action against the department on the grounds set forth in the claim for the recovery of the whole or any part of the amount claimed as an overpayment.")]

def ca_43474 := Procedure.bind "CA:43474" (Procedure.deemedDenied)
  ⟨"CA:43474@RTC43474.19817563", "aec53a21ea8c34eab0a7b7f87ccfcf4de1f9d94dc64c633599902120d4107846"⟩
  [("CA:43474@RTC43474.19817563/0", p11574u0)]

def ca_45704 := Procedure.bind "CA:45704" (Procedure.deemedDenied)
  ⟨"CA:45704@RTC45704.198713196", "4cc6ca9834609a1ede1c997374d05efffa0b468e80005269db6ac9630a3eef4c"⟩
  [("CA:45704@RTC45704.198713196/0", p11574u0)]

def ca_46524 := Procedure.bind "CA:46524" (Procedure.deemedDenied)
  ⟨"CA:46524@RTC46524.19913006", "393e7e9b1ba5d59b29ee849d75086c8bd94780c3492e728998321d3fd673177e"⟩
  [("CA:46524@RTC46524.19913006/0", p11574u0)]

def ca_55244 := Procedure.bind "CA:55244" (Procedure.deemedDenied)
  ⟨"CA:55244@RTC55244.19924071", "ebfcef8566a9f58d2c5110ef0bce816d3ae8eca28d2d0f5a32e1778f5165371b"⟩
  [("CA:55244@RTC55244.19924071/0", p11574u0)]

def ca_6934 := Procedure.bind "CA:6934" (Procedure.deemedDenied)
  ⟨"CA:6934@RTC6934.194136", "8ddb0742780053ba912cde48f4bc3f11df130269c8389891438f03de843a0916"⟩
  [("CA:6934@RTC6934.194136/0", p38614u0)]

def ca_9173_5 := Procedure.bind "CA:9173.5" (Procedure.deemedDenied)
  ⟨"CA:9173.5@RTC9173.5.19572129", "957e5e54c6271f47ce03db73be07123c5e322c804b52f4557c02fee7cbbf3353"⟩
  [("CA:9173.5@RTC9173.5.19572129/0", p11574u0)]

private def p11202u0 := "Except where the context otherwise requires, the definitions given in this chapter govern the construction of this part."
def ca_11202 := Procedure.bind "CA:11202" (Procedure.definitions)
  ⟨"CA:11202@RTC11202.194141", "2ddcca2fd005f21cced72d32d06cb84861f4fa48ef424185ba2f9e55edf4a329"⟩
  [("CA:11202@RTC11202.194141/0", p11202u0)]

def ca_16701 := Procedure.bind "CA:16701" (Procedure.definitions)
  ⟨"CA:16701@RTC16701.19771079", "f193be022ce014fe3c3b24db58ca92b38f23cc237b5188186462d094953f402a"⟩
  [("CA:16701@RTC16701.19771079/0", p11202u0)]

def ca_17002 := Procedure.bind "CA:17002" (Procedure.definitions)
  ⟨"CA:17002@RTC17002.1955939", "1b48df466d172681e2428db9df0783a2cd22ab4c85e5563c6a977677b98d891e"⟩
  [("CA:17002@RTC17002.1955939/0", p11202u0)]

def ca_23030 := Procedure.bind "CA:23030" (Procedure.definitions)
  ⟨"CA:23030@RTC23030.1949557", "053ad89ddb13ffaf10ad03ea6f20f2d2c74fb13affacefa3c36a1a90db0bec37"⟩
  [("CA:23030@RTC23030.1949557/0", p11202u0)]

def ca_30002 := Procedure.bind "CA:30002" (Procedure.definitions)
  ⟨"CA:30002@RTC30002.19591040", "4ef2ab0faa50e6b280974b89dd4d1998645f937942153dfd54a389db75a2f5b0"⟩
  [("CA:30002@RTC30002.19591040/0", p11202u0)]

def ca_40002 := Procedure.bind "CA:40002" (Procedure.definitions)
  ⟨"CA:40002@RTC40002.1974991", "2b5be76443bfc2f369aab04537ff8f24d1c4b100ba817309f5266464bbfb69c0"⟩
  [("CA:40002@RTC40002.1974991/0", p11202u0)]

def ca_41002 := Procedure.bind "CA:41002" (Procedure.definitions)
  ⟨"CA:41002@RTC41002.1976443", "ca5034c50c29e40bbe956fcd5d820cf117ab99524735f5677e7910e7f85f9d74"⟩
  [("CA:41002@RTC41002.1976443/0", p11202u0)]

def ca_5302 := Procedure.bind "CA:5302" (Procedure.definitions)
  ⟨"CA:5302@RTC5302.19611703", "e6ccb98c36a6a82bbfecf0e58bd2578cafdb6821b7d177e008dfb97243137367"⟩
  [("CA:5302@RTC5302.19611703/0", p11202u0)]

def ca_5702 := Procedure.bind "CA:5702" (Procedure.definitions)
  ⟨"CA:5702@RTC5702.19711759", "05e02099987f94bbb6f7b95f2f09195097c8124551544b0531a4b936f940ef0b"⟩
  [("CA:5702@RTC5702.19711759/0", p11202u0)]

def ca_6002 := Procedure.bind "CA:6002" (Procedure.definitions)
  ⟨"CA:6002@RTC6002.194136", "cf7f233f0accabd50f43de1525565657198dd2a7ebdcc30f9f8e85630bda7236"⟩
  [("CA:6002@RTC6002.194136/0", p11202u0)]

def ca_7302 := Procedure.bind "CA:7302" (Procedure.definitions)
  ⟨"CA:7302@RTC7302.200010532", "ddb4b72d25e5836903cf438c20fe43c0efb81124bf95bad4c42b7e2b924a8f8e"⟩
  [("CA:7302@RTC7302.200010532/0", p11202u0)]

def ca_8602 := Procedure.bind "CA:8602" (Procedure.definitions)
  ⟨"CA:8602@RTC8602.194138", "4f56a59063b703a2d42891c8796b446110402f98a5f931a9fc830344a70ed13d"⟩
  [("CA:8602@RTC8602.194138/0", p11202u0)]

private def p30283_5u0 := "(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay tax is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity."
private def p30283_5u1 := "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the taxpayer."
private def p30283_5u2 := "(c) Any person seeking relief under this section shall file with the board a statement under penalty of perjury setting forth the facts on which the claim for relief is based and any other information which the board may require."
private def p30283_5u3 := "(d) The board may grant relief only for interest imposed on tax liabilities that arise during taxable periods commencing on or after January 1, 2000."
def ca_30283_5 := Procedure.bind "CA:30283.5" (Procedure.delayInterest)
  ⟨"CA:30283.5@RTC30283.5.200125123", "38cdff877af32deeedb6c65cd7284f266e15312f82618d59ca13e5bf3a76aeb9"⟩
  [("CA:30283.5@RTC30283.5.200125123/0", p30283_5u0),
   ("CA:30283.5@RTC30283.5.200125123/1", p30283_5u1),
   ("CA:30283.5@RTC30283.5.200125123/2", p30283_5u2),
   ("CA:30283.5@RTC30283.5.200125123/3", p30283_5u3)]

def ca_32256_5 := Procedure.bind "CA:32256.5" (Procedure.delayInterest)
  ⟨"CA:32256.5@RTC32256.5.200125126", "5fc8bd002df416d8b0974dae843aff69949e55864866f13b7c384e43e2a2ae85"⟩
  [("CA:32256.5@RTC32256.5.200125126/0", p30283_5u0),
   ("CA:32256.5@RTC32256.5.200125126/1", p30283_5u1),
   ("CA:32256.5@RTC32256.5.200125126/2", p30283_5u2),
   ("CA:32256.5@RTC32256.5.200125126/3", p30283_5u3)]

private def p43158_5u0 := "(a) The board, in its discretion, may relieve all or any part of the interest imposed on a person by this part where the failure to pay fees is due in whole or in part to an unreasonable error or delay by an employee of the board acting in his or her official capacity."
def ca_43158_5 := Procedure.bind "CA:43158.5" (Procedure.delayInterest)
  ⟨"CA:43158.5@RTC43158.5.200125131", "563ce4fae294a95140b38e08e02a041549aac1e11f3c3ff7a61524e36a2cda91"⟩
  [("CA:43158.5@RTC43158.5.200125131/0", p43158_5u0),
   ("CA:43158.5@RTC43158.5.200125131/1", p30283_5u1),
   ("CA:43158.5@RTC43158.5.200125131/2", p30283_5u2),
   ("CA:43158.5@RTC43158.5.200125131/3", p30283_5u3)]

private def p45156_5u1 := "(b) For purposes of this section, an error or delay shall be deemed to have occurred only if no significant aspect of the error or delay is attributable to an act of, or a failure to act by, the feepayer."
private def p45156_5u3 := "(d) The board may grant relief only for interest imposed on fee liabilities that arise during taxable periods commencing on or after January 1, 2000."
def ca_45156_5 := Procedure.bind "CA:45156.5" (Procedure.delayInterest)
  ⟨"CA:45156.5@RTC45156.5.200125132", "d0af18bf7b918c8a7a6499db3f84bde376293d7d0afd481b953324b5e985a2e0"⟩
  [("CA:45156.5@RTC45156.5.200125132/0", p43158_5u0),
   ("CA:45156.5@RTC45156.5.200125132/1", p45156_5u1),
   ("CA:45156.5@RTC45156.5.200125132/2", p30283_5u2),
   ("CA:45156.5@RTC45156.5.200125132/3", p45156_5u3)]

def ca_50112_4 := Procedure.bind "CA:50112.4" (Procedure.delayInterest)
  ⟨"CA:50112.4@RTC50112.4.200125134", "aed2cc91b5d4686369a80025dddb847e19218a49bd0a5a0b4ee777619c98ccba"⟩
  [("CA:50112.4@RTC50112.4.200125134/0", p43158_5u0),
   ("CA:50112.4@RTC50112.4.200125134/1", p45156_5u1),
   ("CA:50112.4@RTC50112.4.200125134/2", p30283_5u2),
   ("CA:50112.4@RTC50112.4.200125134/3", p45156_5u3)]

def ca_55046 := Procedure.bind "CA:55046" (Procedure.delayInterest)
  ⟨"CA:55046@RTC55046.200125135", "65af5436e43677f1e0461782592c8bd61f3475419323fe5ae84c8c59d8779a64"⟩
  [("CA:55046@RTC55046.200125135/0", p43158_5u0),
   ("CA:55046@RTC55046.200125135/1", p45156_5u1),
   ("CA:55046@RTC55046.200125135/2", p30283_5u2),
   ("CA:55046@RTC55046.200125135/3", p45156_5u3)]

def ca_60212 := Procedure.bind "CA:60212" (Procedure.delayInterest)
  ⟨"CA:60212@RTC60212.200125136", "039536a61557e2259bf88f69732b1c202e585b5de1483afc6f49dd1964530ff7"⟩
  [("CA:60212@RTC60212.200125136/0", p30283_5u0),
   ("CA:60212@RTC60212.200125136/1", p30283_5u1),
   ("CA:60212@RTC60212.200125136/2", p30283_5u2),
   ("CA:60212@RTC60212.200125136/3", p30283_5u3)]

def ca_8878_5 := Procedure.bind "CA:8878.5" (Procedure.delayInterest)
  ⟨"CA:8878.5@RTC8878.5.200125115", "1d54611528259405dfdf57a7aa9f06c4a11ac6778c886c8bc033293afac851ea"⟩
  [("CA:8878.5@RTC8878.5.200125115/0", p30283_5u0),
   ("CA:8878.5@RTC8878.5.200125115/1", p30283_5u1),
   ("CA:8878.5@RTC8878.5.200125115/2", p30283_5u2),
   ("CA:8878.5@RTC8878.5.200125115/3", p30283_5u3)]

def ca_6514 := Procedure.bind "CA:6514" (Procedure.delinquentFraud)
  ⟨"CA:6514@RTC6514.1941247", "9e08aba5efec274d4473cf3b685b60d5f10383b9439c48161ac8b2eb31e4de47"⟩
  [("CA:6514@RTC6514.1941247/0", "If the failure of any person to file a return is due to fraud or an intent to evade this part or rules and regulations, a penalty of 25 per cent of the amount required to be paid by the person, exclusive of penalties, shall be added thereto in addition to the 10 per cent penalty provided in Section 6511.")]

private def p38605u0 := "Within 30 days after disallowing any claim in whole or in part the board shall serve notice of its action on the claimant in the manner prescribed for service of notice of a deficiency determination."
def ca_38605 := Procedure.bind "CA:38605" (Procedure.disallowedNotice "deficiency notice method")
  ⟨"CA:38605@RTC38605.1976176", "94b0ce55850444d32f196c6a177224e585641f964b104f23624840af2f9284bc"⟩
  [("CA:38605@RTC38605.1976176/0", p38605u0)]

def ca_40115 := Procedure.bind "CA:40115" (Procedure.disallowedNotice "deficiency notice method")
  ⟨"CA:40115@RTC40115.1974991", "65bc7fa3d983580842fecfb2bebcffe62ffeb9675a60157937b0b3169e16e5ac"⟩
  [("CA:40115@RTC40115.1974991/0", "Within 30 days after disallowing any claim in whole or in part the board shall give notice of its action to the claimant in the manner prescribed for service of notice of a deficiency determination.")]

def ca_41104 := Procedure.bind "CA:41104" (Procedure.disallowedNotice "deficiency notice method")
  ⟨"CA:41104@RTC41104.2021432104", "51fb9c7c1943361ce9235e9e9f832fdf4749ccf2b2e01c1962c1a8097bce4fc6"⟩
  [("CA:41104@RTC41104.2021432104/0", "Within 30 days after disallowing any claim in whole or in part the department shall give notice of its action to the claimant in the manner prescribed for service of notice of a deficiency determination.")]

def ca_45654 := Procedure.bind "CA:45654" (Procedure.disallowedNotice "written under §45201")
  ⟨"CA:45654@RTC45654.198713196", "63f192f64f4bc625c78d1579922dbe528746918e444e73f483aacce9ddefe698"⟩
  [("CA:45654@RTC45654.198713196/0", "Within 30 days after disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant pursuant to Section 45201.")]

def ca_50142 := Procedure.bind "CA:50142" (Procedure.disallowedNotice "written under §50113")
  ⟨"CA:50142@RTC50142.198914426", "d25b5833e595ba13fdbcf69055a72a19aa0ac5593183b9a88ce539cc4154aecd"⟩
  [("CA:50142@RTC50142.198914426/0", "Within 30 days after disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant pursuant to Section 50113.")]

def ca_55224 := Procedure.bind "CA:55224" (Procedure.disallowedNotice "written under §55061")
  ⟨"CA:55224@RTC55224.19924071", "ce6762b60ae63dfcbf18d416be187e1429a8d8a2f3e4ff3977f8fc697624bafe"⟩
  [("CA:55224@RTC55224.19924071/0", "Within 30 days after disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant pursuant to Section 55061.")]

def ca_6906 := Procedure.bind "CA:6906" (Procedure.disallowedNotice "deficiency notice method")
  ⟨"CA:6906@RTC6906.194136", "94f8b0374231781c99f378a8de9082436c69253ac6c29b806aa5c13509ff63a1"⟩
  [("CA:6906@RTC6906.194136/0", p38605u0)]

def ca_6901 := Procedure.bind "CA:6901" (Procedure.dutyToRepay)
  ⟨"CA:6901@RTC6901.20224748", "09cf4ef4787e4bf48711deb3e98cdbe4abe9e1516ece7d6156e6e7fb8ddabfeb"⟩
  [("CA:6901@RTC6901.20224748/0", "(a) If the department determines that any amount, penalty, or interest has been paid more than once or has been erroneously or illegally collected or computed, the department shall set forth that fact in the records of the department and shall certify the amount collected in excess of the amount legally due and the person from whom it was collected or by whom paid. The excess amount collected or paid shall be credited by the department on any amounts then due and payable from the person from whom the excess amount was collected or by whom it was paid under this part, and the balance shall be refunded to the person, or the person’s successors, administrators, or executors, if a determination by the department is made in any of the following cases:"),
   ("CA:6901@RTC6901.20224748/1", "(1) Any amount of tax, interest, or penalty was not required to be paid."),
   ("CA:6901@RTC6901.20224748/2", "(2) Any amount of prepayment of sales tax, interest, or penalty paid pursuant to Article 1.5 (commencing with Section 6480) of Chapter 5 was not required to be paid."),
   ("CA:6901@RTC6901.20224748/3", "(3) Any amount that is approved as a settlement pursuant to Section 7093.5."),
   ("CA:6901@RTC6901.20224748/4", "(b) Any overpayment of the use tax by a purchaser to a retailer who is required to collect the tax and who gives the purchaser a receipt therefor pursuant to Article 1 (commencing with Section 6201) of Chapter 3 shall be credited or refunded by the state to the purchaser. Any determination by the department pursuant to this section with respect to an amount in excess of fifty thousand dollars ($50,000) shall be available as a public record for at least 10 days after the effective date of that determination.")]

def ca_30191 := Procedure.bind "CA:30191" (Procedure.eftPenalty "30190(e)")
  ⟨"CA:30191@RTC30191.200092316", "04595ae9d47bc42bc1564d0b086b6767bb9b907b5c24291f3a47676c508e9386"⟩
  [("CA:30191@RTC30191.200092316/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 30190. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_32261 := Procedure.bind "CA:32261" (Procedure.eftPenalty "32260(e)")
  ⟨"CA:32261@RTC32261.200092325", "042c20589bc6187f8bc23f4081a2c1f2f22116c09715a656bdfe8ad12484fff2"⟩
  [("CA:32261@RTC32261.200092325/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 32260. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_40068 := Procedure.bind "CA:40068" (Procedure.eftPenalty "40067(e)")
  ⟨"CA:40068@RTC40068.200092329", "726a9b9396fd7a25e6a69fd5ac718757115402f420c93458dcae5ee48538d27e"⟩
  [("CA:40068@RTC40068.200092329/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 40067. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_43171 := Procedure.bind "CA:43171" (Procedure.eftPenalty "43170(e)")
  ⟨"CA:43171@RTC43171.200092345", "73e2a6e73b75c3a77db9654e6ac1308b3ce62c5a3febb5d19e9a7a502281e7af"⟩
  [("CA:43171@RTC43171.200092345/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 43170. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_45161 := Procedure.bind "CA:45161" (Procedure.eftPenalty "45160(e)")
  ⟨"CA:45161@RTC45161.200092352", "5b66b2ce837d98a4582a727514ee3f48abd3310fa62e7b6ee64b58c6d386bb5e"⟩
  [("CA:45161@RTC45161.200092352/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 45160. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_46161 := Procedure.bind "CA:46161" (Procedure.eftPenalty "46160(e)")
  ⟨"CA:46161@RTC46161.200092358", "a9ef9fce9c91333f929eaee5c80c7f52e4aa92507b4b141315462d383dbc7d7e"⟩
  [("CA:46161@RTC46161.200092358/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 46160. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_50112_8 := Procedure.bind "CA:50112.8" (Procedure.eftPenalty "50112.7(e)")
  ⟨"CA:50112.8@RTC50112.8.200092365", "b98b23baf0606ba40d4aa651dee757e5e78f60ac83c5f9a0619ed281b5bb2334"⟩
  [("CA:50112.8@RTC50112.8.200092365/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 50112.7. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_55051 := Procedure.bind "CA:55051" (Procedure.eftPenalty "55050(e)")
  ⟨"CA:55051@RTC55051.200092371", "58957f546306568951fada6625f6511ebf576c3bc4f4d019a9e9c775642cf408"⟩
  [("CA:55051@RTC55051.200092371/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 55050. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_60251 := Procedure.bind "CA:60251" (Procedure.eftPenalty "60250(e)")
  ⟨"CA:60251@RTC60251.200092376", "c22ba0f372ec09733646342f79e3c36cf94183cbbc82858dbc13c1f6f9938b44"⟩
  [("CA:60251@RTC60251.200092376/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 60250. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_7659_91 := Procedure.bind "CA:7659.91" (Procedure.eftPenalty "7659.9(e)")
  ⟨"CA:7659.91@RTC7659.91.200125113", "07b442f616babbcbc1b3bae74b460368bdff71cf46be09d0764e79d0524437a5"⟩
  [("CA:7659.91@RTC7659.91.200125113/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 7659.9. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

def ca_8761 := Procedure.bind "CA:8761" (Procedure.eftPenalty "8760(e)")
  ⟨"CA:8761@RTC8761.200092311", "b0fb1cf29705516790952aa93b28fd36f540f6d9541a5826c13598ef399563ed"⟩
  [("CA:8761@RTC8761.200092311/0", "If the board finds that a person’s failure to make payment by an appropriate electronic funds transfer in accordance with board procedures is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and in the absence of willful neglect, that person shall be relieved of the penalty provided in subdivision (e) of Section 8760. Any person seeking to be relieved of the penalty shall file with the board a statement under penalty of perjury setting forth the facts upon which he or she bases his or her claim for relief.")]

private def p32263u0 := "(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the board may prescribe."
private def p32263u1 := "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the board shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the board."
private def p32263u2 := "(c) Electronic media includes, but is not limited to, computer modem, magnetic media, optical disk, facsimile machine, or telephone."
def ca_32263 := Procedure.bind "CA:32263" (Procedure.electronicFiling)
  ⟨"CA:32263@RTC32263.200245915", "9778476cee5fba8015808ab04982174b22ffb2d45e06484ba829ba1963a2a67a"⟩
  [("CA:32263@RTC32263.200245915/0", p32263u0),
   ("CA:32263@RTC32263.200245915/1", p32263u1),
   ("CA:32263@RTC32263.200245915/2", p32263u2)]

def ca_40069_5 := Procedure.bind "CA:40069.5" (Procedure.electronicFiling)
  ⟨"CA:40069.5@RTC40069.5.2015303500", "fa963749a98899b839902d57946a89358f8d7130bb765e9af8f3ef9c99f4a87a"⟩
  [("CA:40069.5@RTC40069.5.2015303500/0", p32263u0),
   ("CA:40069.5@RTC40069.5.2015303500/1", p32263u1),
   ("CA:40069.5@RTC40069.5.2015303500/2", p32263u2)]

def ca_41063 := Procedure.bind "CA:41063" (Procedure.electronicFiling)
  ⟨"CA:41063@RTC41063.202143277", "de01689d99a92f3cceb0f849056fd66e5f27273369a196ecc4f8da808a84edf2"⟩
  [("CA:41063@RTC41063.202143277/0", "(a) Any return, declaration, statement, or other document required to be made under this part that is filed using electronic media shall be filed and authenticated pursuant to any method or form the department may prescribe."),
   ("CA:41063@RTC41063.202143277/1", "(b) Notwithstanding any other law, any return, declaration, statement, or other document otherwise required to be signed that is filed by the taxpayer using electronic media in a form as required by the department shall be deemed to be a signed, valid original document, including upon reproduction to paper form by the department."),
   ("CA:41063@RTC41063.202143277/2", p32263u2)]

def ca_45163 := Procedure.bind "CA:45163" (Procedure.electronicFiling)
  ⟨"CA:45163@RTC45163.200245929", "4b69d244899098dd02d96aad428bbf085e23897b0ad26f369d404ca2fd9dbea7"⟩
  [("CA:45163@RTC45163.200245929/0", p32263u0),
   ("CA:45163@RTC45163.200245929/1", p32263u1),
   ("CA:45163@RTC45163.200245929/2", p32263u2)]

def ca_50112_10 := Procedure.bind "CA:50112.10" (Procedure.electronicFiling)
  ⟨"CA:50112.10@RTC50112.10.200245933", "c13e33ef0d7abcfb4bf5cdee447b324c09c90c52860905c53c55cc2f562cc227"⟩
  [("CA:50112.10@RTC50112.10.200245933/0", p32263u0),
   ("CA:50112.10@RTC50112.10.200245933/1", p32263u1),
   ("CA:50112.10@RTC50112.10.200245933/2", p32263u2)]

def ca_55053 := Procedure.bind "CA:55053" (Procedure.electronicFiling)
  ⟨"CA:55053@RTC55053.200154352", "c4174eba84c5566d47cd4c6c2286e3f3f94e4c2fdf9cbc05843bb3c8e8347747"⟩
  [("CA:55053@RTC55053.200154352/0", p32263u0),
   ("CA:55053@RTC55053.200154352/1", p32263u1),
   ("CA:55053@RTC55053.200154352/2", p32263u2)]

private def p30185_5u0 := "(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation."
private def p30185_5u1 := "(b) If the department makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension."
private def p30185_5u2 := "(c) The department may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less."
def ca_30185_5 := Procedure.bind "CA:30185.5" (Procedure.emergency)
  ⟨"CA:30185.5@RTC30185.5.202247429", "d0622b9e15e9409ee30016f9aed854444290236f78d56f26229826b37c78451b"⟩
  [("CA:30185.5@RTC30185.5.202247429/0", p30185_5u0),
   ("CA:30185.5@RTC30185.5.202247429/1", p30185_5u1),
   ("CA:30185.5@RTC30185.5.202247429/2", p30185_5u2)]

def ca_32253_5 := Procedure.bind "CA:32253.5" (Procedure.emergency)
  ⟨"CA:32253.5@RTC32253.5.20222991", "618e6e0fa3b5fe1718211bfc5e989baa36c6148f1d60ed07f9c4116b0b10fd46"⟩
  [("CA:32253.5@RTC32253.5.20222991/0", "(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the board may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation."),
   ("CA:32253.5@RTC32253.5.20222991/1", "(b) If the board makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension."),
   ("CA:32253.5@RTC32253.5.20222991/2", "(c) The board may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.")]

def ca_38405_5 := Procedure.bind "CA:38405.5" (Procedure.emergency)
  ⟨"CA:38405.5@RTC38405.5.202247444", "c7f56f9ed77be87d34854c08ddbde786010d1df39069a52c61ee890e88359cb9"⟩
  [("CA:38405.5@RTC38405.5.202247444/0", p30185_5u0),
   ("CA:38405.5@RTC38405.5.202247444/1", p30185_5u1),
   ("CA:38405.5@RTC38405.5.202247444/2", p30185_5u2)]

def ca_40065_5 := Procedure.bind "CA:40065.5" (Procedure.emergency)
  ⟨"CA:40065.5@RTC40065.5.202247450", "62efb927b3bcfe6deff54bc22dd661b5c2c82c4e7844f87aef1369527b7bfd78"⟩
  [("CA:40065.5@RTC40065.5.202247450/0", p30185_5u0),
   ("CA:40065.5@RTC40065.5.202247450/1", p30185_5u1),
   ("CA:40065.5@RTC40065.5.202247450/2", p30185_5u2)]

def ca_41054_5 := Procedure.bind "CA:41054.5" (Procedure.emergency)
  ⟨"CA:41054.5@RTC41054.5.202247457", "a50e6ef83677d1e61b860da4f178120f5f7c36a5f096d9b96138dac52105e46b"⟩
  [("CA:41054.5@RTC41054.5.202247457/0", "(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any surcharge required under this part for any person in an area identified in the state of emergency proclamation."),
   ("CA:41054.5@RTC41054.5.202247457/1", p30185_5u1),
   ("CA:41054.5@RTC41054.5.202247457/2", p30185_5u2)]

def ca_43154_5 := Procedure.bind "CA:43154.5" (Procedure.emergency)
  ⟨"CA:43154.5@RTC43154.5.202247467", "2f61aeb851e828f307bd012a64312650968339ffbe550d4a39a333df44464cc9"⟩
  [("CA:43154.5@RTC43154.5.202247467/0", "(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the California Department of Tax and Fee Administration may extend the time, for a period not to exceed three months, for making any report or return or paying any tax required under this part for any person in an area identified in the state of emergency proclamation."),
   ("CA:43154.5@RTC43154.5.202247467/1", "(b) If the California Department of Tax and Fee Administration makes an extension pursuant to subdivision (a), any person in an area identified in a state of emergency proclamation shall not be required to file a request for the extension."),
   ("CA:43154.5@RTC43154.5.202247467/2", "(c) The California Department of Tax and Fee Administration may make the extension in subdivision (a) only during the first 12 months following the issuance of the state of emergency proclamation or the duration of the state of emergency, whichever is less.")]

private def p46153_5u0 := "(a) Subject to subdivision (c), if the Governor issues a state of emergency proclamation, the department may extend the time, for a period not to exceed three months, for making any report or return or paying any fee required under this part for any person in an area identified in the state of emergency proclamation."
def ca_46153_5 := Procedure.bind "CA:46153.5" (Procedure.emergency)
  ⟨"CA:46153.5@RTC46153.5.202247481", "18e341818096806b86f07f68cac70b9ae8b289790934140fbd15c1f7d8e51bc2"⟩
  [("CA:46153.5@RTC46153.5.202247481/0", p46153_5u0),
   ("CA:46153.5@RTC46153.5.202247481/1", p30185_5u1),
   ("CA:46153.5@RTC46153.5.202247481/2", p30185_5u2)]

def ca_50111_5 := Procedure.bind "CA:50111.5" (Procedure.emergency)
  ⟨"CA:50111.5@RTC50111.5.202247490", "4a1b1b5f5e86792e870d364beb3004096c5b0fa9df9a13039d59b194d29ef743"⟩
  [("CA:50111.5@RTC50111.5.202247490/0", p46153_5u0),
   ("CA:50111.5@RTC50111.5.202247490/1", p30185_5u1),
   ("CA:50111.5@RTC50111.5.202247490/2", p30185_5u2)]

def ca_55041_5 := Procedure.bind "CA:55041.5" (Procedure.emergency)
  ⟨"CA:55041.5@RTC55041.5.202247499", "da7545cb3819a1583d262954a73ea810aa39e6260227fa38809ed6ea63271390"⟩
  [("CA:55041.5@RTC55041.5.202247499/0", p30185_5u0),
   ("CA:55041.5@RTC55041.5.202247499/1", p30185_5u1),
   ("CA:55041.5@RTC55041.5.202247499/2", p30185_5u2)]

def ca_60208_5 := Procedure.bind "CA:60208.5" (Procedure.emergency)
  ⟨"CA:60208.5@RTC60208.5.2022474110", "f2f1ee927e1188bac61503539e8b44ee9abeb8cda4355823be977e21d48ffbd0"⟩
  [("CA:60208.5@RTC60208.5.2022474110/0", p30185_5u0),
   ("CA:60208.5@RTC60208.5.2022474110/1", p30185_5u1),
   ("CA:60208.5@RTC60208.5.2022474110/2", p30185_5u2)]

def ca_6459_5 := Procedure.bind "CA:6459.5" (Procedure.emergency)
  ⟨"CA:6459.5@RTC6459.5.20224743", "2104a460413cd20ec0beae3039a13d8d469e97c5de053d8cacc9b8a9e8cb411c"⟩
  [("CA:6459.5@RTC6459.5.20224743/0", p30185_5u0),
   ("CA:6459.5@RTC6459.5.20224743/1", p30185_5u1),
   ("CA:6459.5@RTC6459.5.20224743/2", p30185_5u2)]

def ca_7656_5 := Procedure.bind "CA:7656.5" (Procedure.emergency)
  ⟨"CA:7656.5@RTC7656.5.202247413", "4639be4510faf8294af96fc5dc993dd6efd143d63bb8f602d88ab641f129c899"⟩
  [("CA:7656.5@RTC7656.5.202247413/0", p30185_5u0),
   ("CA:7656.5@RTC7656.5.202247413/1", p30185_5u1),
   ("CA:7656.5@RTC7656.5.202247413/2", p30185_5u2)]

def ca_8754_5 := Procedure.bind "CA:8754.5" (Procedure.emergency)
  ⟨"CA:8754.5@RTC8754.5.202247418", "1f62afa68bbf3b0f5e9d7216308548782e31f4a434bea46fc8e7104ce41a3b5a"⟩
  [("CA:8754.5@RTC8754.5.202247418/0", p30185_5u0),
   ("CA:8754.5@RTC8754.5.202247418/1", p30185_5u1),
   ("CA:8754.5@RTC8754.5.202247418/2", p30185_5u2)]

private def p43503u0 := "The board may employ accountants, auditors, investigators, and other expert and clerical assistance necessary to enforce its powers and perform its duties under this part."
def ca_43503 := Procedure.bind "CA:43503" (Procedure.employ)
  ⟨"CA:43503@RTC43503.19817563", "dbf0437d28ffd8bc9f41c0ea4777073eba42be19fcc0b4183bbb1c5abf7c905b"⟩
  [("CA:43503@RTC43503.19817563/0", p43503u0)]

def ca_45853 := Procedure.bind "CA:45853" (Procedure.employ)
  ⟨"CA:45853@RTC45853.198713196", "c861d63c9fb707bfbe18f0a48caf8662c0e26c1e696c8c0ab411a0b264ad3b90"⟩
  [("CA:45853@RTC45853.198713196/0", p43503u0)]

def ca_46604 := Procedure.bind "CA:46604" (Procedure.employ)
  ⟨"CA:46604@RTC46604.19913006", "37bf41b66a31d00eddc5b5a1d10b13b05131f19e395e473ea69d809c452db885"⟩
  [("CA:46604@RTC46604.19913006/0", p43503u0)]

def ca_50154 := Procedure.bind "CA:50154" (Procedure.employ)
  ⟨"CA:50154@RTC50154.198914426", "436516ec3ee680cd1de73fcb2d898796a59b2733e5ede6833fbdeb882ee5d517"⟩
  [("CA:50154@RTC50154.198914426/0", p43503u0)]

def ca_55303 := Procedure.bind "CA:55303" (Procedure.employ)
  ⟨"CA:55303@RTC55303.19924071", "63246a99496c46993dfe1a601609b60e586fe5c409fbbf4802a126e547cf4b45"⟩
  [("CA:55303@RTC55303.19924071/0", p43503u0)]

private def p18406u0 := "For the purposes of this part, except as otherwise provided, the determination of whether an individual is an employee shall be governed by Article 1.5 (commencing with Section 2775) of Chapter 2 of Division 3 of the Labor Code."
def ca_18406 := Procedure.bind "CA:18406" (Procedure.employee)
  ⟨"CA:18406@RTC18406.2020384", "355c9012dad8352f92b0123bed1ec8735e802171f451280ab90ee6e547d620a7"⟩
  [("CA:18406@RTC18406.2020384/0", p18406u0)]

def ca_21003_5 := Procedure.bind "CA:21003.5" (Procedure.employee)
  ⟨"CA:21003.5@RTC21003.5.2020385", "91450f8079a90255ab985ea550432c87fa53de025f64672df17ec8eadaf7fdcb"⟩
  [("CA:21003.5@RTC21003.5.2020385/0", p18406u0)]

def ca_61001 := Procedure.bind "CA:61001" (Procedure.employee)
  ⟨"CA:61001@RTC61001.2020387", "d7d2ff240006520c6cb16e341771807bc3bfb5e62792f5fc24eeb36ac96a7bf2"⟩
  [("CA:61001@RTC61001.2020387/0", p18406u0)]

def ca_30178_3 := Procedure.bind "CA:30178.3" (Procedure.enforcementRefund "30178")
  ⟨"CA:30178.3@RTC30178.3.20063648", "892cbd4d46e14d4c675d336d9c68e94f02494aa14fcdfdff1b847fe5bcaf46dd"⟩
  [("CA:30178.3@RTC30178.3.20063648/0", "Notwithstanding Section 30178, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_32402_2 := Procedure.bind "CA:32402.2" (Procedure.enforcementRefund "32402")
  ⟨"CA:32402.2@RTC32402.2.200636411", "3dabc179bcbc706fa7c72d491c4360e1d5f70239341ab10ed1110367d884a765"⟩
  [("CA:32402.2@RTC32402.2.200636411/0", "Notwithstanding Section 32402, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_40112_2 := Procedure.bind "CA:40112.2" (Procedure.enforcementRefund "40112")
  ⟨"CA:40112.2@RTC40112.2.200636415", "57edde5f2d3c48fa7935aef6a6d17eceee0d48bdcea760474cbd7cd0eb1e58a8"⟩
  [("CA:40112.2@RTC40112.2.200636415/0", "Notwithstanding Section 40112, a refund of an overpayment of any surcharge, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_41101_2 := Procedure.bind "CA:41101.2" (Procedure.enforcementRefund "41101")
  ⟨"CA:41101.2@RTC41101.2.2021432103", "09bfd4707e10b55a3951ae7c6356ae36c17e05c7cdc31f6f31b959a38dced662"⟩
  [("CA:41101.2@RTC41101.2.2021432103/0", "Notwithstanding Section 41101, a refund of an overpayment of any surcharge, penalty, or interest collected by the department by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_43452_2 := Procedure.bind "CA:43452.2" (Procedure.enforcementRefund "43452")
  ⟨"CA:43452.2@RTC43452.2.200636422", "2a5a1e187a01eec3e9e5778b70d87d3628427963d9aa67c651827d275b4184e3"⟩
  [("CA:43452.2@RTC43452.2.200636422/0", "Notwithstanding Section 43452, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_45652_2 := Procedure.bind "CA:45652.2" (Procedure.enforcementRefund "45652")
  ⟨"CA:45652.2@RTC45652.2.200636425", "d79be0adad58a63d13721571d54c2a0db86221e3a6ad509245098118c572e086"⟩
  [("CA:45652.2@RTC45652.2.200636425/0", "Notwithstanding Section 45652, a refund of an overpayment of any fee, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_46502_2 := Procedure.bind "CA:46502.2" (Procedure.enforcementRefund "46502")
  ⟨"CA:46502.2@RTC46502.2.200636428", "3d9f50d7d918f657bd83631e97ab46ba6193c11b87a682329a294d82888617a2"⟩
  [("CA:46502.2@RTC46502.2.200636428/0", "Notwithstanding Section 46502, a refund of an overpayment of any fee, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_50140_2 := Procedure.bind "CA:50140.2" (Procedure.enforcementRefund "50140")
  ⟨"CA:50140.2@RTC50140.2.200636431", "2f0ee472a382b0e0a21552752ff3eb58828c6c15fd819fd4b8c6b448312f82d7"⟩
  [("CA:50140.2@RTC50140.2.200636431/0", "Notwithstanding Section 50140, a refund of an overpayment of any fee, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_55222_2 := Procedure.bind "CA:55222.2" (Procedure.enforcementRefund "55222")
  ⟨"CA:55222.2@RTC55222.2.200636433", "a8a7f510e0342d6b4d7cba269592fbb8616d036071ce1ff28feb597d42c2dbc1"⟩
  [("CA:55222.2@RTC55222.2.200636433/0", "Notwithstanding Section 55222, a refund of an overpayment of any fee, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_60522_2 := Procedure.bind "CA:60522.2" (Procedure.enforcementRefund "60522")
  ⟨"CA:60522.2@RTC60522.2.200636441", "bf7b996436be16daa882f018317c5b6d9044503e30077bb6ad42991a1577db8c"⟩
  [("CA:60522.2@RTC60522.2.200636441/0", "Notwithstanding Section 60522, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

def ca_6902_3 := Procedure.bind "CA:6902.3" (Procedure.enforcementRefund "6902")
  ⟨"CA:6902.3@RTC6902.3.2006538617", "fd9253250bc71bdd20219c340214f728585e2548269c178a8694e7330f91b4be"⟩
  [("CA:6902.3@RTC6902.3.2006538617/0", "Notwithstanding Section 6902, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for refund is filed within three years of the date of overpayment.")]

def ca_9152_2 := Procedure.bind "CA:9152.2" (Procedure.enforcementRefund "9152")
  ⟨"CA:9152.2@RTC9152.2.20063646", "fc895b5a4961c1bd289a0f9ad907e94816dedf9c1f61af57a4c3d007e37a48f4"⟩
  [("CA:9152.2@RTC9152.2.20063646/0", "Notwithstanding Section 9152, a refund of an overpayment of any tax, penalty, or interest collected by the board by means of levy, through the use of liens, or by other enforcement procedures, shall be approved if a claim for a refund is filed within three years of the date of an overpayment.")]

private def p30457_1u0 := "A taxpayer’s account is eligible for the managed audit program only if the taxpayer meets all of the following criteria:"
private def p30457_1u1 := "(a) The taxpayer’s business involves few or no statutory exemptions."
private def p30457_1u2 := "(b) The taxpayer’s business involves a single or a small number of clearly defined taxability issues."
private def p30457_1u3 := "(c) The taxpayer is taxed pursuant to this part and agrees to participate in the managed audit program."
private def p30457_1u4 := "(d) The taxpayer has the resources to comply with the managed audit instructions provided by the board."
def ca_30457_1 := Procedure.bind "CA:30457.1" (Procedure.enrol [])
  ⟨"CA:30457.1@RTC30457.1.201410512", "4aafc7dbc18eb2318b20b8cca00c5c075d658074b26b3d99aafb2bfec13d7056"⟩
  [("CA:30457.1@RTC30457.1.201410512/0", p30457_1u0),
   ("CA:30457.1@RTC30457.1.201410512/1", p30457_1u1),
   ("CA:30457.1@RTC30457.1.201410512/2", p30457_1u2),
   ("CA:30457.1@RTC30457.1.201410512/3", p30457_1u3),
   ("CA:30457.1@RTC30457.1.201410512/4", p30457_1u4)]

def ca_32458_1 := Procedure.bind "CA:32458.1" (Procedure.enrol [])
  ⟨"CA:32458.1@RTC32458.1.201410517", "42b2f3ecc18d29f4be9008522373172381188aa2d2042b9a2ac3db57dfc851c4"⟩
  [("CA:32458.1@RTC32458.1.201410517/0", p30457_1u0),
   ("CA:32458.1@RTC32458.1.201410517/1", p30457_1u1),
   ("CA:32458.1@RTC32458.1.201410517/2", p30457_1u2),
   ("CA:32458.1@RTC32458.1.201410517/3", p30457_1u3),
   ("CA:32458.1@RTC32458.1.201410517/4", p30457_1u4)]

def ca_40177_1 := Procedure.bind "CA:40177.1" (Procedure.enrol [])
  ⟨"CA:40177.1@RTC40177.1.201410522", "040aaa90be690731dc25c8f82c424f5694587540c5314349a8b95df4cc9c1f3a"⟩
  [("CA:40177.1@RTC40177.1.201410522/0", "An electric utility’s account is eligible for the managed audit program only if the electric utility meets all of the following criteria:"),
   ("CA:40177.1@RTC40177.1.201410522/1", "(a) The electric utility’s business involves few or no statutory exemptions."),
   ("CA:40177.1@RTC40177.1.201410522/2", "(b) The electric utility’s business involves a single or small number of clearly defined taxability issues."),
   ("CA:40177.1@RTC40177.1.201410522/3", "(c) The electric utility is subject to this part and agrees to participate in the managed audit program."),
   ("CA:40177.1@RTC40177.1.201410522/4", "(d) The electric utility has the resources to comply with the managed audit instructions provided by the board.")]

def ca_41133_1 := Procedure.bind "CA:41133.1" (Procedure.enrol [])
  ⟨"CA:41133.1@RTC41133.1.2021432131", "cf01339122b6cef8c5d6783b6fb74c746c06824291a8b25ba4d810bad109b1cb"⟩
  [("CA:41133.1@RTC41133.1.2021432131/0", "A service supplier’s or seller’s account is eligible for the managed audit program only if the service supplier or seller meets all of the following criteria:"),
   ("CA:41133.1@RTC41133.1.2021432131/1", "(a) The service supplier’s or seller’s business involves few or no statutory exemptions."),
   ("CA:41133.1@RTC41133.1.2021432131/2", "(b) The service supplier’s or seller’s business involves a single or small number of clearly defined taxability issues."),
   ("CA:41133.1@RTC41133.1.2021432131/3", "(c) The service supplier or seller pays a surcharge pursuant to this part and agrees to participate in the managed audit program."),
   ("CA:41133.1@RTC41133.1.2021432131/4", "(d) The service supplier or seller has the resources to comply with the managed audit instructions provided by the department.")]

def ca_43507_1 := Procedure.bind "CA:43507.1" (Procedure.enrol [])
  ⟨"CA:43507.1@RTC43507.1.201410532", "2350fb58c305728ca3e810fa2bdba7529d70faf8d736348c3324f06c61bd84fa"⟩
  [("CA:43507.1@RTC43507.1.201410532/0", p30457_1u0),
   ("CA:43507.1@RTC43507.1.201410532/1", "(a) The taxpayer’s business or activities involve few or no statutory exemptions."),
   ("CA:43507.1@RTC43507.1.201410532/2", "(b) The taxpayer’s business or activities involve a single or a small number of clearly defined taxability or liability issues."),
   ("CA:43507.1@RTC43507.1.201410532/3", p30457_1u3),
   ("CA:43507.1@RTC43507.1.201410532/4", p30457_1u4)]

private def p45855_6_1u0 := "A feepayer’s account is eligible for the managed audit program only if the feepayer meets all of the following criteria:"
private def p45855_6_1u1 := "(a) The feepayer’s business or activities involve few or no statutory exemptions."
private def p45855_6_1u2 := "(b) The feepayer’s business or activities involve a single or a small number of clearly defined taxability or liability issues."
private def p45855_6_1u4 := "(d) The feepayer has the resources to comply with the managed audit instructions provided by the board."
def ca_45855_6_1 := Procedure.bind "CA:45855.6.1" (Procedure.enrol ["PRC48000"])
  ⟨"CA:45855.6.1@RTC45855.6.1.201410537", "996932d80ad636fa09685fa7a06fe7309207a9c26fd2f5918afea48bcd37ef28"⟩
  [("CA:45855.6.1@RTC45855.6.1.201410537/0", p45855_6_1u0),
   ("CA:45855.6.1@RTC45855.6.1.201410537/1", p45855_6_1u1),
   ("CA:45855.6.1@RTC45855.6.1.201410537/2", p45855_6_1u2),
   ("CA:45855.6.1@RTC45855.6.1.201410537/3", "(c) The feepayer is subject to the fee imposed pursuant to Section 48000 of the Public Resources Code and agrees to participate in the managed audit program."),
   ("CA:45855.6.1@RTC45855.6.1.201410537/4", p45855_6_1u4)]

def ca_46607_1 := Procedure.bind "CA:46607.1" (Procedure.enrol ["GOV8670.40","GOV8670.48"])
  ⟨"CA:46607.1@RTC46607.1.201410542", "149fb20f239493df479475e7c37d44e2b4ffb02fea31a1ce80d76c17c2ff2308"⟩
  [("CA:46607.1@RTC46607.1.201410542/0", p45855_6_1u0),
   ("CA:46607.1@RTC46607.1.201410542/1", p45855_6_1u1),
   ("CA:46607.1@RTC46607.1.201410542/2", p45855_6_1u2),
   ("CA:46607.1@RTC46607.1.201410542/3", "(c) The feepayer is subject to the fee imposed pursuant to Section 8670.40 or Section 8670.48 of the Government Code and agrees to participate in the managed audit program."),
   ("CA:46607.1@RTC46607.1.201410542/4", p45855_6_1u4)]

def ca_50155_6_1 := Procedure.bind "CA:50155.6.1" (Procedure.enrol ["HSC25299.41"])
  ⟨"CA:50155.6.1@RTC50155.6.1.201410547", "b71353d7a8e06b05fc665936217ce9c15a0cc150766475729a152e0f4d781e5c"⟩
  [("CA:50155.6.1@RTC50155.6.1.201410547/0", p45855_6_1u0),
   ("CA:50155.6.1@RTC50155.6.1.201410547/1", p45855_6_1u1),
   ("CA:50155.6.1@RTC50155.6.1.201410547/2", "(b) The feepayer’s business or activities involve a single or small number of clearly defined taxability or liability issues."),
   ("CA:50155.6.1@RTC50155.6.1.201410547/3", "(c) The feepayer is subject to the fee imposed pursuant to Section 25299.41 of the Health and Safety Code and agrees to participate in the managed audit program."),
   ("CA:50155.6.1@RTC50155.6.1.201410547/4", p45855_6_1u4)]

def ca_55306_1 := Procedure.bind "CA:55306.1" (Procedure.enrol [])
  ⟨"CA:55306.1@RTC55306.1.201410552", "c98606ad7b3133043c06862ebd4e82695f9d79f654028274240b60a1b7ab67e0"⟩
  [("CA:55306.1@RTC55306.1.201410552/0", p45855_6_1u0),
   ("CA:55306.1@RTC55306.1.201410552/1", p45855_6_1u1),
   ("CA:55306.1@RTC55306.1.201410552/2", p45855_6_1u2),
   ("CA:55306.1@RTC55306.1.201410552/3", "(c) The feepayer is liable for payment of a fee collected pursuant to this part and agrees to participate in the managed audit program."),
   ("CA:55306.1@RTC55306.1.201410552/4", p45855_6_1u4)]

def ca_60611_1 := Procedure.bind "CA:60611.1" (Procedure.enrol [])
  ⟨"CA:60611.1@RTC60611.1.201410557", "7b91707c73ed72748c8f8e7c79cffbd2ba32454caa1dd6bba096bfafaf5e4862"⟩
  [("CA:60611.1@RTC60611.1.201410557/0", p30457_1u0),
   ("CA:60611.1@RTC60611.1.201410557/1", p30457_1u1),
   ("CA:60611.1@RTC60611.1.201410557/2", p30457_1u2),
   ("CA:60611.1@RTC60611.1.201410557/3", p30457_1u3),
   ("CA:60611.1@RTC60611.1.201410557/4", p30457_1u4)]

def ca_7076_1 := Procedure.bind "CA:7076.1" (Procedure.enrol [])
  ⟨"CA:7076.1@RTC7076.1.2003871", "1b18937680c656605d02c24d43ef2ef57e7c36f0c359290b735fe125703d4e42"⟩
  [("CA:7076.1@RTC7076.1.2003871/0", p30457_1u0),
   ("CA:7076.1@RTC7076.1.2003871/1", p30457_1u1),
   ("CA:7076.1@RTC7076.1.2003871/2", "(b) The taxpayer’s business involves a single or small number of clearly defined taxability issues."),
   ("CA:7076.1@RTC7076.1.2003871/3", p30457_1u3),
   ("CA:7076.1@RTC7076.1.2003871/4", p30457_1u4)]

def ca_8258_1 := Procedure.bind "CA:8258.1" (Procedure.enrol [])
  ⟨"CA:8258.1@RTC8258.1.20141052", "aa4504182e7cdba176386461a7391d0764b01a6107ef0c804945bd46520d8660"⟩
  [("CA:8258.1@RTC8258.1.20141052/0", p30457_1u0),
   ("CA:8258.1@RTC8258.1.20141052/1", p30457_1u1),
   ("CA:8258.1@RTC8258.1.20141052/2", p30457_1u2),
   ("CA:8258.1@RTC8258.1.20141052/3", p30457_1u3),
   ("CA:8258.1@RTC8258.1.20141052/4", p30457_1u4)]

def ca_9259_1 := Procedure.bind "CA:9259.1" (Procedure.enrol [])
  ⟨"CA:9259.1@RTC9259.1.20141057", "adeeb5c4ed8c44e98b8cdbce3b4282b743a1b6bf4d9e4b6d1e13ebe1cfd3ad95"⟩
  [("CA:9259.1@RTC9259.1.20141057/0", p30457_1u0),
   ("CA:9259.1@RTC9259.1.20141057/1", p30457_1u1),
   ("CA:9259.1@RTC9259.1.20141057/2", p30457_1u2),
   ("CA:9259.1@RTC9259.1.20141057/3", p30457_1u3),
   ("CA:9259.1@RTC9259.1.20141057/4", p30457_1u4)]

private def p38425u0 := "Promptly after making its determination the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."
def ca_38425 := Procedure.bind "CA:38425" (Procedure.estimatedNotice)
  ⟨"CA:38425@RTC38425.202449959", "1e2f346c615fb66b2f3b387476d7b93ae8e2db58c6ad4c0bb5f6d4700ccd3142"⟩
  [("CA:38425@RTC38425.202449959/0", p38425u0)]

def ca_40085 := Procedure.bind "CA:40085" (Procedure.estimatedNotice)
  ⟨"CA:40085@RTC40085.202449969", "dea7633eae45c28e2d14dd06a0fef3067765a73f6cd1d20e19f2cc80df69fdcc"⟩
  [("CA:40085@RTC40085.202449969/0", p38425u0)]

def ca_41084 := Procedure.bind "CA:41084" (Procedure.estimatedNotice)
  ⟨"CA:41084@RTC41084.202449975", "0a4aecc683f315ca8c6cc6820acc3b669b374b7918d65bd595413a72e37aea82"⟩
  [("CA:41084@RTC41084.202449975/0", p38425u0)]

private def p46255u0 := "Promptly after making its determination, the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."
def ca_46255 := Procedure.bind "CA:46255" (Procedure.estimatedNotice)
  ⟨"CA:46255@RTC46255.2024499100", "da823030522ea4d3f7074aa1f73d4f5a2004669bbeb6e3f9de3a2aae3b4ee207"⟩
  [("CA:46255@RTC46255.2024499100/0", p46255u0)]

def ca_6515 := Procedure.bind "CA:6515" (Procedure.estimatedNotice)
  ⟨"CA:6515@RTC6515.202449910", "8993b54c3b3bcb3fd0e6c56e7f72cf787a5965dc584cbcd99508d04bd03882a2"⟩
  [("CA:6515@RTC6515.202449910/0", p46255u0)]

private def p11503u0 := "The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any other manner provided in this part for the collection of the tax."
def ca_11503 := Procedure.bind "CA:11503" (Procedure.executionCosts)
  ⟨"CA:11503@RTC11503.198749818", "c66fa546e8f8e428f5cc082186f8446c55e7fc207994cf25fc0dc4bc900fa62d"⟩
  [("CA:11503@RTC11503.198749818/0", p11503u0)]

private def p30343u0 := "The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the tax."
def ca_30343 := Procedure.bind "CA:30343" (Procedure.executionCosts)
  ⟨"CA:30343@RTC30343.19591040", "3987118d2c99e678242206ebef95c57b232cf838d848525a03d8031fb395b5d3"⟩
  [("CA:30343@RTC30343.19591040/0", p30343u0)]

def ca_32367 := Procedure.bind "CA:32367" (Procedure.executionCosts)
  ⟨"CA:32367@RTC32367.1957809", "00a59232fe104f1613ce4af5c76813f7fe0ba35e77b0cef195212e42c6ad204b"⟩
  [("CA:32367@RTC32367.1957809/0", p30343u0)]

def ca_38543 := Procedure.bind "CA:38543" (Procedure.executionCosts)
  ⟨"CA:38543@RTC38543.1976176", "f2d14da30e8e92e025ac3f0db3bc8f45bea535fd37712a55c526cd41e8253bce"⟩
  [("CA:38543@RTC38543.1976176/0", p30343u0)]

private def p40163u0 := "The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him by virtue of the warrant or in any other manner provided in this part for the collection of the surcharge."
def ca_40163 := Procedure.bind "CA:40163" (Procedure.executionCosts)
  ⟨"CA:40163@RTC40163.1974991", "76f909f599a498868eee42d351346eb4a4aa700c7b8e96d80df1db46b37ba8af"⟩
  [("CA:40163@RTC40163.1974991/0", p40163u0)]

def ca_41127 := Procedure.bind "CA:41127" (Procedure.executionCosts)
  ⟨"CA:41127@RTC41127.1976443", "20219d662087747e569409f94112ca9b0c0a6a4c1e19ad393a1ce8e088cdaca7"⟩
  [("CA:41127@RTC41127.1976443/0", p40163u0)]

def ca_43423 := Procedure.bind "CA:43423" (Procedure.executionCosts)
  ⟨"CA:43423@RTC43423.19817563", "04483e938071443106f3304b90ce4cddc2ebb93c2b8043805672eb7fd0f39bda"⟩
  [("CA:43423@RTC43423.19817563/0", p11503u0)]

private def p45503u0 := "The fees, commissions, and expenses are the obligation of the person required to pay any amount under this part and may be collected from him or her by virtue of the warrant or in any other manner provided in this part for the collection of the fee."
def ca_45503 := Procedure.bind "CA:45503" (Procedure.executionCosts)
  ⟨"CA:45503@RTC45503.198713196", "3f89b3cb1a9c6edc7f941fa8eb53b018d15167ba0b780d29f55754898a8e2faf"⟩
  [("CA:45503@RTC45503.198713196/0", p45503u0)]

def ca_46433 := Procedure.bind "CA:46433" (Procedure.executionCosts)
  ⟨"CA:46433@RTC46433.19913006", "4cabc70fad5d4cf7e51a9f89071983fd46f1db3b376e9dede491327d8439f909"⟩
  [("CA:46433@RTC46433.19913006/0", p45503u0)]

def ca_55163 := Procedure.bind "CA:55163" (Procedure.executionCosts)
  ⟨"CA:55163@RTC55163.19924071", "152ce7fdf8b4e82d9975eb0e57d43d6795f758522fcf1e0711057af4a8c2bd2f"⟩
  [("CA:55163@RTC55163.19924071/0", p45503u0)]

def ca_60453 := Procedure.bind "CA:60453" (Procedure.executionCosts)
  ⟨"CA:60453@RTC60453.199491217", "5fc67e30bfafa9932bddb3df5f134b24730d823f2f1082be8193850ae1dc6f6a"⟩
  [("CA:60453@RTC60453.199491217/0", p11503u0)]

def ca_6778 := Procedure.bind "CA:6778" (Procedure.executionCosts)
  ⟨"CA:6778@RTC6778.194136", "358dc26e0f9ba8e568a7072bc93fb9da1b4075cba64cb5359dcff43390cff404"⟩
  [("CA:6778@RTC6778.194136/0", p30343u0)]

def ca_7884 := Procedure.bind "CA:7884" (Procedure.executionCosts)
  ⟨"CA:7884@RTC7884.1959508", "fd2e3c17f6002ab1ced71a947b682d1261a4c192cb789bbd5dded95463d98a44"⟩
  [("CA:7884@RTC7884.1959508/0", p30343u0)]

def ca_9003 := Procedure.bind "CA:9003" (Procedure.executionCosts)
  ⟨"CA:9003@RTC9003.19551782", "eb6b4212caec3ed2527af3fbb5838cf5e069092ca24390d77c311e5772c0b898"⟩
  [("CA:9003@RTC9003.19551782/0", p30343u0)]

private def p32469u0 := "(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the board if all of the following conditions are met:"
private def p32469u1 := "(1) The taxpayer files a claim for the fee and expenses with the board within one year of the date the decision of the board becomes final."
private def p32469u2 := "(2) The board, in its sole discretion, finds that the action taken by the board staff was unreasonable."
private def p32469u3 := "(3) The board decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the board in its sole discretion."
private def p32469u4 := "(b) To determine whether the board staff has been unreasonable, the board shall consider whether the board staff has established that its position was substantially justified."
private def p32469u5 := "(c) The amount of reimbursed fees and expenses shall be limited to the following:"
private def p32469u6 := "(1) Fees and expenses incurred after the date of the notice of determination, jeopardy determination, or a claim for refund."
private def p32469u7 := "(2) If the board finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable."
private def p32469u8 := "(d) Any proposed award by the board pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."
private def p32469u9 := "(e) The amendments to this section by the act adding this subdivision shall be operative for claims filed on or after January 1, 2000."
def ca_32469 := Procedure.bind "CA:32469" (Procedure.expenses)
  ⟨"CA:32469@RTC32469.2000105237", "c91332507a5258d900b08be57976c7cb078abda59722c3d0c74a58cd868cdaa6"⟩
  [("CA:32469@RTC32469.2000105237/0", p32469u0),
   ("CA:32469@RTC32469.2000105237/1", p32469u1),
   ("CA:32469@RTC32469.2000105237/2", p32469u2),
   ("CA:32469@RTC32469.2000105237/3", p32469u3),
   ("CA:32469@RTC32469.2000105237/4", p32469u4),
   ("CA:32469@RTC32469.2000105237/5", p32469u5),
   ("CA:32469@RTC32469.2000105237/6", p32469u6),
   ("CA:32469@RTC32469.2000105237/7", p32469u7),
   ("CA:32469@RTC32469.2000105237/8", p32469u8),
   ("CA:32469@RTC32469.2000105237/9", p32469u9)]

def ca_40209 := Procedure.bind "CA:40209" (Procedure.expenses)
  ⟨"CA:40209@RTC40209.2000105247", "0f58466c7e1915c320029a75eb2f16001338235a91070f148b10ee13d1332ec2"⟩
  [("CA:40209@RTC40209.2000105247/0", p32469u0),
   ("CA:40209@RTC40209.2000105247/1", p32469u1),
   ("CA:40209@RTC40209.2000105247/2", p32469u2),
   ("CA:40209@RTC40209.2000105247/3", p32469u3),
   ("CA:40209@RTC40209.2000105247/4", p32469u4),
   ("CA:40209@RTC40209.2000105247/5", p32469u5),
   ("CA:40209@RTC40209.2000105247/6", p32469u6),
   ("CA:40209@RTC40209.2000105247/7", p32469u7),
   ("CA:40209@RTC40209.2000105247/8", p32469u8),
   ("CA:40209@RTC40209.2000105247/9", p32469u9)]

def ca_41169 := Procedure.bind "CA:41169" (Procedure.expenses)
  ⟨"CA:41169@RTC41169.2021432147", "f0ed30a26abf81054cf1ba79581887c2cda6dd85bc0e9371e3dce1d305963c3b"⟩
  [("CA:41169@RTC41169.2021432147/0", "(a) Every taxpayer is entitled to be reimbursed for any reasonable fees and expenses related to a hearing before the department if all of the following conditions are met:"),
   ("CA:41169@RTC41169.2021432147/1", "(1) The taxpayer files a claim for the fee and expenses with the department within one year of the date the decision of the department becomes final."),
   ("CA:41169@RTC41169.2021432147/2", "(2) The department, in its sole discretion, finds that the action taken by the department staff was unreasonable."),
   ("CA:41169@RTC41169.2021432147/3", "(3) The department decides that the taxpayer be awarded a specific amount of fees and expenses related to the hearing, in an amount determined by the department in its sole discretion."),
   ("CA:41169@RTC41169.2021432147/4", "(b) To determine whether the department staff has been unreasonable, the department shall consider whether the department staff has established that its position was substantially justified."),
   ("CA:41169@RTC41169.2021432147/5", p32469u5),
   ("CA:41169@RTC41169.2021432147/6", p32469u6),
   ("CA:41169@RTC41169.2021432147/7", "(2) If the department finds that the staff was unreasonable with respect to certain issues but reasonable with respect to other issues, the amount of reimbursed fees and expenses shall be limited to those that relate to the issues where the staff was unreasonable."),
   ("CA:41169@RTC41169.2021432147/8", "(d) Any proposed award by the department pursuant to subdivision (a) shall be available as a public record for at least 10 days prior to the effective date of the award."),
   ("CA:41169@RTC41169.2021432147/9", p32469u9)]

def ca_43520 := Procedure.bind "CA:43520" (Procedure.expenses)
  ⟨"CA:43520@RTC43520.2000105263", "49ec6605a36b3b3c46b38b61b4c653ad47552882a44f142e2a00bfe90bcadf77"⟩
  [("CA:43520@RTC43520.2000105263/0", p32469u0),
   ("CA:43520@RTC43520.2000105263/1", "(1) The taxpayer files a claim for the fees and expenses with the board within one year of the date the decision of the board becomes final."),
   ("CA:43520@RTC43520.2000105263/2", p32469u2),
   ("CA:43520@RTC43520.2000105263/3", p32469u3),
   ("CA:43520@RTC43520.2000105263/4", p32469u4),
   ("CA:43520@RTC43520.2000105263/5", p32469u5),
   ("CA:43520@RTC43520.2000105263/6", p32469u6),
   ("CA:43520@RTC43520.2000105263/7", p32469u7),
   ("CA:43520@RTC43520.2000105263/8", p32469u8),
   ("CA:43520@RTC43520.2000105263/9", p32469u9)]

def ca_8269 := Procedure.bind "CA:8269" (Procedure.expenses)
  ⟨"CA:8269@RTC8269.2000105211", "b10676ca4c2b192f440ec76387917e8affa4aceeb2a85a22e1b331b43834711c"⟩
  [("CA:8269@RTC8269.2000105211/0", p32469u0),
   ("CA:8269@RTC8269.2000105211/1", p32469u1),
   ("CA:8269@RTC8269.2000105211/2", p32469u2),
   ("CA:8269@RTC8269.2000105211/3", p32469u3),
   ("CA:8269@RTC8269.2000105211/4", p32469u4),
   ("CA:8269@RTC8269.2000105211/5", p32469u5),
   ("CA:8269@RTC8269.2000105211/6", p32469u6),
   ("CA:8269@RTC8269.2000105211/7", p32469u7),
   ("CA:8269@RTC8269.2000105211/8", p32469u8),
   ("CA:8269@RTC8269.2000105211/9", p32469u9)]

def ca_9269 := Procedure.bind "CA:9269" (Procedure.expenses)
  ⟨"CA:9269@RTC9269.2000105219", "78811259a7d89df8ce42da3806f58949a4c798661f8a106a5ed6afb284c40fc6"⟩
  [("CA:9269@RTC9269.2000105219/0", p32469u0),
   ("CA:9269@RTC9269.2000105219/1", p32469u1),
   ("CA:9269@RTC9269.2000105219/2", p32469u2),
   ("CA:9269@RTC9269.2000105219/3", p32469u3),
   ("CA:9269@RTC9269.2000105219/4", p32469u4),
   ("CA:9269@RTC9269.2000105219/5", p32469u5),
   ("CA:9269@RTC9269.2000105219/6", p32469u6),
   ("CA:9269@RTC9269.2000105219/7", p32469u7),
   ("CA:9269@RTC9269.2000105219/8", p32469u8),
   ("CA:9269@RTC9269.2000105219/9", p32469u9)]

private def p30354_7u0 := "(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of tax, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee."
private def p30354_7u1 := "(b) Interest shall not accrue with respect to the collection cost recovery fee provided by this section."
private def p30354_7u2 := "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other tax imposed by this part."
private def p30354_7u3 := "(d) (1) If the California Department of Tax and Fee Administration finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section."
private def p30354_7u4 := "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the California Department of Tax and Fee Administration a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief."
private def p30354_7u5 := "(e) Subdivision (a) shall be operative with respect to a demand notice for payment which is mailed on or after January 1, 2011."
private def p30354_7u6 := "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other tax imposed by this part."
def ca_30354_7 := Procedure.bind "CA:30354.7" (Procedure.fee)
  ⟨"CA:30354.7@RTC30354.7.202143227", "3f2c0239258540b8c76c6307dde8428317a9039ec0fc70c7330ad7cdfdde9abe"⟩
  [("CA:30354.7@RTC30354.7.202143227/0", p30354_7u0),
   ("CA:30354.7@RTC30354.7.202143227/1", p30354_7u1),
   ("CA:30354.7@RTC30354.7.202143227/2", p30354_7u2),
   ("CA:30354.7@RTC30354.7.202143227/3", p30354_7u3),
   ("CA:30354.7@RTC30354.7.202143227/4", p30354_7u4),
   ("CA:30354.7@RTC30354.7.202143227/5", p30354_7u5),
   ("CA:30354.7@RTC30354.7.202143227/6", p30354_7u6)]

def ca_32390 := Procedure.bind "CA:32390" (Procedure.fee)
  ⟨"CA:32390@RTC32390.202143230", "1f3ca08ba8a3ed9fd2e3c7aebc94e976467678e280f0429bd0411a3c3babd2d5"⟩
  [("CA:32390@RTC32390.202143230/0", p30354_7u0),
   ("CA:32390@RTC32390.202143230/1", p30354_7u1),
   ("CA:32390@RTC32390.202143230/2", p30354_7u2),
   ("CA:32390@RTC32390.202143230/3", p30354_7u3),
   ("CA:32390@RTC32390.202143230/4", p30354_7u4),
   ("CA:32390@RTC32390.202143230/5", p30354_7u5),
   ("CA:32390@RTC32390.202143230/6", p30354_7u6)]

def ca_38577 := Procedure.bind "CA:38577" (Procedure.fee)
  ⟨"CA:38577@RTC38577.202143237", "0ee92834c8ed0e99a6d800cf7689a335cebee8b0efeb088f063de6c7083ac0c4"⟩
  [("CA:38577@RTC38577.202143237/0", p30354_7u0),
   ("CA:38577@RTC38577.202143237/1", p30354_7u1),
   ("CA:38577@RTC38577.202143237/2", p30354_7u2),
   ("CA:38577@RTC38577.202143237/3", p30354_7u3),
   ("CA:38577@RTC38577.202143237/4", p30354_7u4),
   ("CA:38577@RTC38577.202143237/5", p30354_7u5),
   ("CA:38577@RTC38577.202143237/6", p30354_7u6)]

private def p40168u2 := "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other surcharge imposed by this part."
private def p40168u6 := "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other surcharge imposed by this part."
def ca_40168 := Procedure.bind "CA:40168" (Procedure.fee)
  ⟨"CA:40168@RTC40168.202143241", "9e03189f7b9c45f6b96dac956037786af0f2525582b4058d084063785ab95617"⟩
  [("CA:40168@RTC40168.202143241/0", "(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of surcharge, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee."),
   ("CA:40168@RTC40168.202143241/1", p30354_7u1),
   ("CA:40168@RTC40168.202143241/2", p40168u2),
   ("CA:40168@RTC40168.202143241/3", p30354_7u3),
   ("CA:40168@RTC40168.202143241/4", p30354_7u4),
   ("CA:40168@RTC40168.202143241/5", p30354_7u5),
   ("CA:40168@RTC40168.202143241/6", p40168u6)]

def ca_41127_8 := Procedure.bind "CA:41127.8" (Procedure.fee)
  ⟨"CA:41127.8@RTC41127.8.2021432127", "5121efb68c9434739b025007e6afbfcbdae182b84404290d6fca0565b35ab9f3"⟩
  [("CA:41127.8@RTC41127.8.2021432127/0", "(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of surcharge, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the department’s costs for collection, as reasonably determined by the department. The collection cost recovery fee shall be imposed only if the department has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee."),
   ("CA:41127.8@RTC41127.8.2021432127/1", p30354_7u1),
   ("CA:41127.8@RTC41127.8.2021432127/2", p40168u2),
   ("CA:41127.8@RTC41127.8.2021432127/3", "(d) (1) If the department finds that a person’s failure to pay any amount under this part is due to reasonable cause and circumstances beyond the person’s control, and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the person shall be relieved of the collection cost recovery fee provided by this section."),
   ("CA:41127.8@RTC41127.8.2021432127/4", "(2) Any person seeking to be relieved of the collection cost recovery fee shall file with the department a statement under penalty of perjury setting forth the facts upon which the person bases the claim for relief."),
   ("CA:41127.8@RTC41127.8.2021432127/5", p30354_7u5),
   ("CA:41127.8@RTC41127.8.2021432127/6", p40168u6)]

def ca_43449 := Procedure.bind "CA:43449" (Procedure.fee)
  ⟨"CA:43449@RTC43449.2021432154", "1caf8c030ba8f69cf4b4794f8d7c40ab7c21f8432a1d5b0d3aa1d7447062bd4e"⟩
  [("CA:43449@RTC43449.2021432154/0", p30354_7u0),
   ("CA:43449@RTC43449.2021432154/1", p30354_7u1),
   ("CA:43449@RTC43449.2021432154/2", p30354_7u2),
   ("CA:43449@RTC43449.2021432154/3", p30354_7u3),
   ("CA:43449@RTC43449.2021432154/4", p30354_7u4),
   ("CA:43449@RTC43449.2021432154/5", p30354_7u5),
   ("CA:43449@RTC43449.2021432154/6", p30354_7u6)]

private def p45610u0 := "(a) A collection cost recovery fee shall be imposed on any person that fails to pay an amount of fee, interest, penalty, or other amount due and payable under this part. The collection cost recovery fee shall be in an amount less than or equal to the California Department of Tax and Fee Administration’s costs for collection, as reasonably determined by the California Department of Tax and Fee Administration. The collection cost recovery fee shall be imposed only if the California Department of Tax and Fee Administration has mailed its demand notice, to that person for payment, that advises that continued failure to pay the amount due may result in collection action, including the imposition of a collection cost recovery fee."
private def p45610u2 := "(c) The collection cost recovery fee imposed pursuant to this section shall be collected in the same manner as the collection of any other fee imposed by this part."
private def p45610u6 := "(f) Collection cost recovery fee revenues shall be deposited in the same manner as revenues derived from any other fee imposed by this part."
def ca_45610 := Procedure.bind "CA:45610" (Procedure.fee)
  ⟨"CA:45610@RTC45610.2021432163", "4defbdd7ada0670d4a3ed5736345d65f10a611c49e3d67ed3583f6a49ae713c8"⟩
  [("CA:45610@RTC45610.2021432163/0", p45610u0),
   ("CA:45610@RTC45610.2021432163/1", p30354_7u1),
   ("CA:45610@RTC45610.2021432163/2", p45610u2),
   ("CA:45610@RTC45610.2021432163/3", p30354_7u3),
   ("CA:45610@RTC45610.2021432163/4", p30354_7u4),
   ("CA:45610@RTC45610.2021432163/5", p30354_7u5),
   ("CA:45610@RTC45610.2021432163/6", p45610u6)]

def ca_46466 := Procedure.bind "CA:46466" (Procedure.fee)
  ⟨"CA:46466@RTC46466.2021432165", "d12cf2fcab0068c72b5697f043426f93e4ca7ac88c22546acc5873fcae713b8f"⟩
  [("CA:46466@RTC46466.2021432165/0", p45610u0),
   ("CA:46466@RTC46466.2021432165/1", p30354_7u1),
   ("CA:46466@RTC46466.2021432165/2", p45610u2),
   ("CA:46466@RTC46466.2021432165/3", p30354_7u3),
   ("CA:46466@RTC46466.2021432165/4", p30354_7u4),
   ("CA:46466@RTC46466.2021432165/5", p30354_7u5),
   ("CA:46466@RTC46466.2021432165/6", p45610u6)]

def ca_50138_8 := Procedure.bind "CA:50138.8" (Procedure.fee)
  ⟨"CA:50138.8@RTC50138.8.2021432167", "505635be2613e5ebde2da2e41b01d2e34630877446bf3ddf7a2281b7d77f801c"⟩
  [("CA:50138.8@RTC50138.8.2021432167/0", p45610u0),
   ("CA:50138.8@RTC50138.8.2021432167/1", p30354_7u1),
   ("CA:50138.8@RTC50138.8.2021432167/2", p45610u2),
   ("CA:50138.8@RTC50138.8.2021432167/3", p30354_7u3),
   ("CA:50138.8@RTC50138.8.2021432167/4", p30354_7u4),
   ("CA:50138.8@RTC50138.8.2021432167/5", p30354_7u5),
   ("CA:50138.8@RTC50138.8.2021432167/6", p45610u6)]

def ca_55211 := Procedure.bind "CA:55211" (Procedure.fee)
  ⟨"CA:55211@RTC55211.2021432170", "68144a65f7fc79fda14d0effcd2566706aff273265e80fd8309c423d674d2f6a"⟩
  [("CA:55211@RTC55211.2021432170/0", p45610u0),
   ("CA:55211@RTC55211.2021432170/1", p30354_7u1),
   ("CA:55211@RTC55211.2021432170/2", p45610u2),
   ("CA:55211@RTC55211.2021432170/3", p30354_7u3),
   ("CA:55211@RTC55211.2021432170/4", p30354_7u4),
   ("CA:55211@RTC55211.2021432170/5", p30354_7u5),
   ("CA:55211@RTC55211.2021432170/6", p45610u6)]

def ca_60495 := Procedure.bind "CA:60495" (Procedure.fee)
  ⟨"CA:60495@RTC60495.202228149", "36961b62f0b6073ef8f2f744c4e3ab70962045c07d3ed9505f09c344107c06e2"⟩
  [("CA:60495@RTC60495.202228149/0", p30354_7u0),
   ("CA:60495@RTC60495.202228149/1", p30354_7u1),
   ("CA:60495@RTC60495.202228149/2", p30354_7u2),
   ("CA:60495@RTC60495.202228149/3", p30354_7u3),
   ("CA:60495@RTC60495.202228149/4", p30354_7u4),
   ("CA:60495@RTC60495.202228149/5", p30354_7u5),
   ("CA:60495@RTC60495.202228149/6", p30354_7u6)]

def ca_9035 := Procedure.bind "CA:9035" (Procedure.fee)
  ⟨"CA:9035@RTC9035.202143218", "8b9ef80d94ba2932dd67d2ba8e36371ad31a9d2cdf56b9d0c18f27581141ea1f"⟩
  [("CA:9035@RTC9035.202143218/0", p30354_7u0),
   ("CA:9035@RTC9035.202143218/1", p30354_7u1),
   ("CA:9035@RTC9035.202143218/2", p30354_7u2),
   ("CA:9035@RTC9035.202143218/3", p30354_7u3),
   ("CA:9035@RTC9035.202143218/4", p30354_7u4),
   ("CA:9035@RTC9035.202143218/5", p30354_7u5),
   ("CA:9035@RTC9035.202143218/6", p30354_7u6)]

def ca_43054 := Procedure.bind "CA:43054" (Procedure.feeCollection "25205.6" "CDTFA")
  ⟨"CA:43054@RTC43054.20217389", "21fd2983477f1aaa592a60c03b6df5d0a19c20c46d41d7383915c5eb9b49cb91"⟩
  [("CA:43054@RTC43054.20217389/0", "The fees imposed pursuant to Section 25205.6 of the Health and Safety Code shall be administered and collected by the California Department of Tax and Fee Administration in accordance with this part.")]

def ca_43056 := Procedure.bind "CA:43056" (Procedure.feeCollection "105190" "board")
  ⟨"CA:43056@RTC43056.19967203", "11f2e737423774548a6c9941ab9fecaebc209c40755683f4cc6a5929cd3f6ec7"⟩
  [("CA:43056@RTC43056.19967203/0", "The fee imposed pursuant to Section 105190 of the Health and Safety Code shall be administered and collected by the board in accordance with this part.")]

def ca_43057 := Procedure.bind "CA:43057" (Procedure.feeCollection "105310" "board")
  ⟨"CA:43057@RTC43057.19961023417", "6805dbbfc5db346131279a8961e33df43f1d7838d5e0af5525c8e970dd27991d"⟩
  [("CA:43057@RTC43057.19961023417/0", "The fee imposed pursuant to Section 105310 of the Health and Safety Code shall be administered and collected by the board in accordance with this part.")]

def ca_43604 := Procedure.bind "CA:43604" (Procedure.felony)
  ⟨"CA:43604@RTC43604.19817563", "7d60dd4d97fb28058fdcfeda73eb92e4ac23667294847feafa9246903998865d"⟩
  [("CA:43604@RTC43604.19817563/0", "Any person who willfully evades or attempts in any manner to evade or defeat the payment of the tax imposed by this part is guilty of a felony.")]

private def p45953u0 := "Any person who willfully evades or attempts in any manner to evade or defeat the payment of the fee imposed by this part is guilty of a felony."
def ca_45953 := Procedure.bind "CA:45953" (Procedure.felony)
  ⟨"CA:45953@RTC45953.198713196", "596b605decb5e778c58612c36bfcf3ab9b7cf7462dca6c65485c80d50d918b22"⟩
  [("CA:45953@RTC45953.198713196/0", p45953u0)]

def ca_46703 := Procedure.bind "CA:46703" (Procedure.felony)
  ⟨"CA:46703@RTC46703.19913006", "f83c9d49c761ce8f17e60aa551d328140421f4b2e8905130869ffc4cb8face66"⟩
  [("CA:46703@RTC46703.19913006/0", p45953u0)]

private def p30263u0 := "The order or decision of the department upon a petition for redetermination becomes final 30 days after serving of notice thereof."
def ca_30263 := Procedure.bind "CA:30263" (Procedure.finality "service of decision")
  ⟨"CA:30263@RTC30263.202449941", "2206f39bb36eaf9374197654bdc5291426bd7d450b886b97c19f80735be8582f"⟩
  [("CA:30263@RTC30263.202449941/0", p30263u0)]

private def p32304u0 := "The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of notice thereof."
def ca_32304 := Procedure.bind "CA:32304" (Procedure.finality "service of decision")
  ⟨"CA:32304@RTC32304.1967881", "7a1deec8589b426ce63b2d7dbb04f0e961653ab68371e278f0d727821c73d999"⟩
  [("CA:32304@RTC32304.1967881/0", p32304u0)]

private def p38445u0 := "The order or decision of the board upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof."
def ca_38445 := Procedure.bind "CA:38445" (Procedure.finality "service of decision")
  ⟨"CA:38445@RTC38445.1976176", "1b0c8862fba7341a7e6d8e50ab46b218d82b6e759390a2532dd4f3c5a045c23a"⟩
  [("CA:38445@RTC38445.1976176/0", p38445u0)]

def ca_40095 := Procedure.bind "CA:40095" (Procedure.finality "service of decision")
  ⟨"CA:40095@RTC40095.1974991", "040a8588045a7ab09f7933286b1114769e5f77c4311f79a10f3581c9e9ff266c"⟩
  [("CA:40095@RTC40095.1974991/0", p38445u0)]

def ca_41089 := Procedure.bind "CA:41089" (Procedure.finality "service of decision")
  ⟨"CA:41089@RTC41089.202143291", "ab1d8fe13b778d4b392918f4ef5a0049581a13ce9cb40c742c9cc321fbf3bc94"⟩
  [("CA:41089@RTC41089.202143291/0", "The order or decision of the department upon a petition for redetermination becomes final 30 days after service upon the petitioner of notice thereof.")]

def ca_43305 := Procedure.bind "CA:43305" (Procedure.finality "service of decision")
  ⟨"CA:43305@RTC43305.19817563", "f67203476fa80faaa5f0b5a34ab98970c830f1da74b42338c989a80fa602b395"⟩
  [("CA:43305@RTC43305.19817563/0", p32304u0)]

def ca_45305 := Procedure.bind "CA:45305" (Procedure.finality "service of decision")
  ⟨"CA:45305@RTC45305.198713196", "c1d534954434f80811760bbde2c2a375ed69843124ab2b2f791ecfd2d81ddb58"⟩
  [("CA:45305@RTC45305.198713196/0", p32304u0)]

def ca_46355 := Procedure.bind "CA:46355" (Procedure.finality "service of decision")
  ⟨"CA:46355@RTC46355.19913006", "942e23ab8a33f286b8308594e49f3e574b7b0a47f42f2a5381c1b4a3bbc136cc"⟩
  [("CA:46355@RTC46355.19913006/0", p32304u0)]

def ca_50118 := Procedure.bind "CA:50118" (Procedure.finality "service of decision")
  ⟨"CA:50118@RTC50118.198914426", "4ed6e59432f00d610057a7585a2e34f75765127983e211bf931a2af28f6924ea"⟩
  [("CA:50118@RTC50118.198914426/0", "The order or decision of the board upon a petition for redetermination shall become final 30 days after service upon the petitioner of the notice of the order or decision.")]

def ca_55085 := Procedure.bind "CA:55085" (Procedure.finality "service of decision")
  ⟨"CA:55085@RTC55085.19924071", "52d6bb402d32435d2dee5b5339ac042f4f68cdaa4718bcb20fe6236b2f75260a"⟩
  [("CA:55085@RTC55085.19924071/0", p32304u0)]

def ca_60354 := Procedure.bind "CA:60354" (Procedure.finality "60173")
  ⟨"CA:60354@RTC60354.199491217", "a0c689c895341244c15eade8573949ab804220a004bf1ea96c0f47d0566e74e6"⟩
  [("CA:60354@RTC60354.199491217/0", "The order or decision of the board upon a petition for redetermination becomes final 30 days after the giving of notice thereof to the person as prescribed by Section 60173.")]

def ca_6564 := Procedure.bind "CA:6564" (Procedure.finality "service of decision")
  ⟨"CA:6564@RTC6564.194136", "d6270cb43499a8207a958a6ff76daaa4181f0578c8b22049f8922177888344c9"⟩
  [("CA:6564@RTC6564.194136/0", p38445u0)]

def ca_7712 := Procedure.bind "CA:7712" (Procedure.finality "7671")
  ⟨"CA:7712@RTC7712.2000105312", "13b6f2eb268eda8dc876be86fee9697c6ed10d571c6909c80f5212f1380814ac"⟩
  [("CA:7712@RTC7712.2000105312/0", "The order or decision of the board upon a petition for redetermination becomes final 30 days after the giving of notice thereof to the supplier as prescribed by Section 7671.")]

def ca_8853 := Procedure.bind "CA:8853" (Procedure.finality "service of decision")
  ⟨"CA:8853@RTC8853.202449928", "c726914185d70d0f5eceaf1582ac861a6439ed5e62acc72ed7401a3dd31e2239"⟩
  [("CA:8853@RTC8853.202449928/0", p30263u0)]

private def p38415u0 := "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 percent of the amount of the determination shall be added thereto."
def ca_38415 := Procedure.bind "CA:38415" (Procedure.fraudPenalty)
  ⟨"CA:38415@RTC38415.1976176", "84f9a56d8707e2423829a348f5f683cc5dcb58f2395afa598a4135a8dc9b4861"⟩
  [("CA:38415@RTC38415.1976176/0", p38415u0)]

def ca_41074 := Procedure.bind "CA:41074" (Procedure.fraudPenalty)
  ⟨"CA:41074@RTC41074.202143281", "7b71dd652e87e0b947e0d319a07a4dd2fcab6b839f70b34ed028b578942ca3c8"⟩
  [("CA:41074@RTC41074.202143281/0", p38415u0)]

private def p60313u0 := "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade the tax, a penalty of 25 percent of the amount of the determination shall be added thereto."
def ca_60313 := Procedure.bind "CA:60313" (Procedure.fraudPenalty)
  ⟨"CA:60313@RTC60313.199491217", "76424c45f3eb3cda5f3e3ab74cfc02af53802a8ce9ec90b8b99491721825e413"⟩
  [("CA:60313@RTC60313.199491217/0", p60313u0)]

def ca_6485 := Procedure.bind "CA:6485" (Procedure.fraudPenalty)
  ⟨"CA:6485@RTC6485.194136", "d9d6dd928586530814bd7a009bc6263d61267f54f1dfdc02395dd20b2a1af589"⟩
  [("CA:6485@RTC6485.194136/0", "If any part of the deficiency for which a deficiency determination is made is due to fraud or an intent to evade this part or authorized rules and regulations, a penalty of 25 per cent of the amount of the determination shall be added thereto.")]

def ca_7673 := Procedure.bind "CA:7673" (Procedure.fraudPenalty)
  ⟨"CA:7673@RTC7673.2000105312", "52aa278e25bd01f60caea7667559ff76d8bf522d544f1a10768cce1d874618ab"⟩
  [("CA:7673@RTC7673.2000105312/0", p60313u0)]

def ca_30262 := Procedure.bind "CA:30262" (Procedure.hear false "")
  ⟨"CA:30262@RTC30262.19591040", "5b1624c33b55d898bd452dd2485fd76d5c074aec6b7191c057eb1dc97aaa648a"⟩
  [("CA:30262@RTC30262.19591040/0", "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant him an oral hearing and shall give him at least 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary.")]

def ca_32302 := Procedure.bind "CA:32302" (Procedure.hear false "")
  ⟨"CA:32302@RTC32302.1967881", "e0c4f5e5063cf1179ab87972974a256f27603b632311735a4e7a33e2f36b60bc"⟩
  [("CA:32302@RTC32302.1967881/0", "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and if the person has so requested in his petition, shall grant him an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary.")]

private def p38443u0 := "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his petition, shall grant the person an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."
def ca_38443 := Procedure.bind "CA:38443" (Procedure.hear false "")
  ⟨"CA:38443@RTC38443.1976176", "108ee55584855109f872f531e24c61114d9686fb467af50f1f3f5cc946cdfcf3"⟩
  [("CA:38443@RTC38443.1976176/0", p38443u0)]

def ca_40093 := Procedure.bind "CA:40093" (Procedure.hear false "")
  ⟨"CA:40093@RTC40093.1974991", "775733bbe424292351a6c9f4a0a2247b570b5cccc5a14256ab896949ee16cd50"⟩
  [("CA:40093@RTC40093.1974991/0", p38443u0)]

def ca_41087 := Procedure.bind "CA:41087" (Procedure.hear true "")
  ⟨"CA:41087@RTC41087.202143289", "1b13390c943ff59ae44195abbc7745b361eaab2ccb7975d9e0a28dfbef530248"⟩
  [("CA:41087@RTC41087.202143289/0", "If a petition for redetermination is filed within the 30-day period, the department shall reconsider the determination and, if the person has so requested in the person’s petition, shall grant the person an oral hearing and shall give the person 10 days’ written notice of the time and place of the hearing. The department may continue the hearing from time to time as may be necessary.")]

private def p43303u0 := "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and, if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary."
def ca_43303 := Procedure.bind "CA:43303" (Procedure.hear false "")
  ⟨"CA:43303@RTC43303.1984170713", "9be6493ee0c1f4b5125044e1fc4196fb3dd6a6a3e689a46ddec151506c970324"⟩
  [("CA:43303@RTC43303.1984170713/0", p43303u0)]

def ca_45303 := Procedure.bind "CA:45303" (Procedure.hear false "")
  ⟨"CA:45303@RTC45303.198713196", "26cd267e032fe3849d374d1d5b0567bda62de7185f2366694f0483e299e3f9e5"⟩
  [("CA:45303@RTC45303.198713196/0", p43303u0)]

def ca_46353 := Procedure.bind "CA:46353" (Procedure.hear false "")
  ⟨"CA:46353@RTC46353.19913006", "74bbd2cfb83ccdd8bd08ff00790d3f7290ad3c22012ec582a856eaca26b74df1"⟩
  [("CA:46353@RTC46353.19913006/0", p43303u0)]

def ca_50116 := Procedure.bind "CA:50116" (Procedure.hear false "")
  ⟨"CA:50116@RTC50116.198914426", "16faada42cffb180e7a0fc8e5dd826d0b15a304f963d782b5c523f80898ada3e"⟩
  [("CA:50116@RTC50116.198914426/0", "If a petition for redetermination is filed within the period specified in Section 50114, the board shall reconsider the amount determined to be due, and, if the person has so requested in the person’s petition, the board shall grant the person an oral hearing and shall give the person 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary.")]

def ca_55083 := Procedure.bind "CA:55083" (Procedure.hear false "")
  ⟨"CA:55083@RTC55083.19924071", "a46f18ef7dde103724c42e5698575eec3a801092b30c4813968c99c662f6d23b"⟩
  [("CA:55083@RTC55083.19924071/0", "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the amount determined to be due, and if the person has so requested in his or her petition, the board shall grant him or her an oral hearing and shall give him or her 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary.")]

def ca_60352 := Procedure.bind "CA:60352" (Procedure.hear false "60173")
  ⟨"CA:60352@RTC60352.199491217", "3bb9ffc2a6af02ddf6a6823f6fbe71cb3b5909894f157fe067af2e71316e8d99"⟩
  [("CA:60352@RTC60352.199491217/0", "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the person has so requested in his or her petition, shall grant him or her an oral hearing and shall give 10 days’ notice of the time and place of the hearing. Service of notice shall be as prescribed by Section 60173. The board may continue the hearing from time to time as may be necessary.")]

def ca_6562 := Procedure.bind "CA:6562" (Procedure.hear false "")
  ⟨"CA:6562@RTC6562.194136", "b09aeab5b528079cccd594318fc9989924747e428905f17bc3084442eeecbd51"⟩
  [("CA:6562@RTC6562.194136/0", p38443u0)]

def ca_7711 := Procedure.bind "CA:7711" (Procedure.hear false "7671")
  ⟨"CA:7711@RTC7711.2000105312", "303dca9eee3a51de648a1caa5e1dea779329b744b663616e1a29e4f8d7dd4468"⟩
  [("CA:7711@RTC7711.2000105312/0", "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the supplier has so requested in his or her petition shall grant him or her an oral hearing and shall give him or her 10 days notice of the time and place of the hearing. Service of notice shall be as prescribed by Section 7671. The board may continue the hearing from time to time as may be necessary.")]

def ca_8852 := Procedure.bind "CA:8852" (Procedure.hear false "")
  ⟨"CA:8852@RTC8852.19572129", "15b27d21a35756d324ea58647085c496bec58bfb5be4362eb28593cc0572d091"⟩
  [("CA:8852@RTC8852.19572129/0", "If a petition for redetermination is filed within the 30-day period, the board shall reconsider the determination and, if the user has so requested in his petition, shall grant him an oral hearing and shall give him 10 days’ notice of the time and place of the hearing. The board may continue the hearing from time to time as may be necessary.")]

def ca_30266 := Procedure.bind "CA:30266" (Procedure.increase .returnDue ["30205","30224"])
  ⟨"CA:30266@RTC30266.1996108743", "a652c8ea774a9e088316bfc02411afd3c18f7b3cb19f574d3b84f4882998caa9"⟩
  [("CA:30266@RTC30266.1996108743/0", "The board may decrease or increase the amount of the determination before it becomes final, but may increase the amount of the determination only if a claim for increase is asserted by the board at or before the hearing. Unless the 25 percent penalty imposed by Section 30205 or 30224 applies to the amount of the determination as originally made or as increased, the claim for increase shall be asserted within eight years after the date the return for the period for which the increase is asserted is due.")]

def ca_32303 := Procedure.bind "CA:32303" (Procedure.increase .returnDue ["32271","32291"])
  ⟨"CA:32303@RTC32303.1969368", "9a750ccc2cbc8fb96a735065b62ffa9c73a0e543dd8a1dbac18d8ed039a22e95"⟩
  [("CA:32303@RTC32303.1969368/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the 25 percent penalty imposed by Section 32271 or Section 32291 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due.")]

def ca_38444 := Procedure.bind "CA:38444" (Procedure.increase .monthAfterQuarter ["38415", "38424"])
  ⟨"CA:38444@RTC38444.1976176", "b0d3e4874172563f69c65920c74ffb59aadb6c777ad0512b21ca4134aef6c872"⟩
  [("CA:38444@RTC38444.1976176/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 38415 or Section 38424 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the last day of the calendar month following the quarterly period for which the increase is asserted.")]

def ca_40094 := Procedure.bind "CA:40094" (Procedure.increase .monthAfterQuarter ["40075", "40084"])
  ⟨"CA:40094@RTC40094.1974991", "8c8ab368f142e19f23cb8bf6c5143855cdb47c8209c2de9f7707f8c7cd7a8fa4"⟩
  [("CA:40094@RTC40094.1974991/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 40075 or Section 40084 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the last day of the calendar month following the quarterly period for which the increase is asserted.")]

def ca_41088 := Procedure.bind "CA:41088" (Procedure.increase .secondMonthAfter ["41074","41080"])
  ⟨"CA:41088@RTC41088.202143290", "37778d09257d5952e46162d52a14469ad778613a8a6cc6395a25e34eb0836eec"⟩
  [("CA:41088@RTC41088.202143290/0", "The department may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the department at or before the hearing. Unless the penalty imposed by Section 41074 or Section 41080 applies to the amount of the determination as originally made or as increased, the claim for increase shall be asserted within eight years after the last day of the second calendar month following the month for which the increase is asserted.")]

def ca_43304 := Procedure.bind "CA:43304" (Procedure.increase .returnDue ["43201(c)","43201.01(c)"])
  ⟨"CA:43304@RTC43304.20247260", "51156fe0dff3068b5ef6e1bd763c8023d154e809efbbb5e178412dd384de4992"⟩
  [("CA:43304@RTC43304.20247260/0", "The California Department of Tax and Fee Administration may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the California Department of Tax and Fee Administration at or before the hearing. Unless the penalty imposed by subdivision (c) of Section 43201 or subdivision (c) of Section 43201.01 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due.")]

def ca_45304 := Procedure.bind "CA:45304" (Procedure.increase .feeDue ["45201(c)"])
  ⟨"CA:45304@RTC45304.2006538632", "454cfebb58e98a0de9176b1a100e1fdb6096facd01108f946d1ad2b37c795926"⟩
  [("CA:45304@RTC45304.2006538632/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the 25-percent penalty imposed by subdivision (c) of Section 45201 applies to the amount of the determination as originally made or as increased, the claim for increase shall be asserted within eight years after the date the amount of fee for the period for which the increase is asserted was due.")]

def ca_46354 := Procedure.bind "CA:46354" (Procedure.increase .feeDue ["46201(d)","46254"])
  ⟨"CA:46354@RTC46354.19913006", "e033ce73b98b9b2e3e4b74ee617791047f6fa382104a91ba2d04608e7376060c"⟩
  [("CA:46354@RTC46354.19913006/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by subdivision (d) of Section 46201 or Section 46254 applies to the amount of the determination as originally made or as increased, the claim for increase shall be asserted within eight years after the date the amount of fee for the period for which the increase is asserted was due.")]

def ca_50117 := Procedure.bind "CA:50117" (Procedure.increase .noAdditionalLimit [])
  ⟨"CA:50117@RTC50117.198914426", "872d50c6e7643cbdf89a376355ecdbefd966f7082044499fb26e779c122c65d4"⟩
  [("CA:50117@RTC50117.198914426/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing.")]

def ca_55084 := Procedure.bind "CA:55084" (Procedure.increase .returnDue ["55061(c)"])
  ⟨"CA:55084@RTC55084.19924071", "0d4045c41645093b29ed0bebf4532e3703b164c69d0fd48b4b9183ce7d9b3a79"⟩
  [("CA:55084@RTC55084.19924071/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the 25-percent penalty imposed by subdivision (c) of Section 55061 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due.")]

def ca_60353 := Procedure.bind "CA:60353" (Procedure.increase .returnDue ["60303","60313","60361"])
  ⟨"CA:60353@RTC60353.199491217", "5bbaeba0bfc1a0af79f969412bf5a92f0dfc468f748f434fa1dad413140eef93"⟩
  [("CA:60353@RTC60353.199491217/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 60303, 60313, or 60361 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due.")]

def ca_7711_5 := Procedure.bind "CA:7711.5" (Procedure.increase .returnDue ["7662","7673","7726"])
  ⟨"CA:7711.5@RTC7711.5.2000105312", "b6b5e37465458c96ea59fe9235794e49497c019bb564abbcb367ae0594ff4c11"⟩
  [("CA:7711.5@RTC7711.5.2000105312/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 7662, Section 7673, or Section 7726 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the date the return for the period for which the increase is asserted was due.")]

def ca_8852_5 := Procedure.bind "CA:8852.5" (Procedure.increase .laterOfNextMonthAndFiling ["8780","8804"])
  ⟨"CA:8852.5@RTC8852.5.1969368", "0fa4f7ec2b33e82a11fb410eb3b134e4b21e3140d9e1e8c7fb8c5c3bce8d6a5f"⟩
  [("CA:8852.5@RTC8852.5.1969368/0", "The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 8780 or Section 8804 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted within eight years after the last day of the month following the month for which the return for the period for which the increase is asserted was due or within eight years after the return was filed, whichever period expires the later.")]

private def p30401u0 := "No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this State or against any officer of the State to prevent or enjoin the collection under this part of any tax or any amount of tax required to be collected."
def ca_30401 := Procedure.bind "CA:30401" (Procedure.injunction)
  ⟨"CA:30401@RTC30401.19591040", "c1985b283f05b68ab7236615ca033cda4eb2c65a5b404b8ee08f56848c16d395"⟩
  [("CA:30401@RTC30401.19591040/0", p30401u0)]

def ca_43471 := Procedure.bind "CA:43471" (Procedure.injunction)
  ⟨"CA:43471@RTC43471.19817563", "8cd98d0f1e53bf450347dd06dca4a10098ba6e8666337c2c1ca380d7e08dfcd8"⟩
  [("CA:43471@RTC43471.19817563/0", "No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any office of the state to prevent or enjoin the collection of any tax sought to be collected.")]

private def p45701u0 := "No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action, or proceeding in any court against this state or against any office of the state to prevent or enjoin the collection of any fee sought to be collected."
def ca_45701 := Procedure.bind "CA:45701" (Procedure.injunction)
  ⟨"CA:45701@RTC45701.198713196", "5875b3c5c88f8d8c3f194b225fc3e11f0b62a3a29bf518f2aa283e8964322681"⟩
  [("CA:45701@RTC45701.198713196/0", p45701u0)]

def ca_46521 := Procedure.bind "CA:46521" (Procedure.injunction)
  ⟨"CA:46521@RTC46521.19913006", "1a5883686ae5b351bbc5081c83569a7a1ba7bbb469664abaa142213003d4c1df"⟩
  [("CA:46521@RTC46521.19913006/0", p45701u0)]

def ca_50143 := Procedure.bind "CA:50143" (Procedure.injunction)
  ⟨"CA:50143@RTC50143.198914426", "6b429e7ee174de18691957b218acd3bec9e0fe0685ba89595fe42db7f303552d"⟩
  [("CA:50143@RTC50143.198914426/0", p45701u0)]

def ca_6931 := Procedure.bind "CA:6931" (Procedure.injunction)
  ⟨"CA:6931@RTC6931.194136", "3188fc14ca42aa81f1ce471e8475ca2896b521958ff44cc5cb1c2775bb3fd539"⟩
  [("CA:6931@RTC6931.194136/0", p30401u0)]

private def p30354u0 := "(a) The board may, in its discretion, enter into a written installment payment agreement with a person for the payment of any taxes due, together with interest thereon and any applicable penalties, in installments over an agreed period. With mutual consent, the board and the taxpayer may alter or modify the agreement."
private def p30354u1 := "(b) Upon failure of a person to fully comply with the terms of an installment payment agreement with the board, the board may terminate the agreement by mailing a notice of termination to the person. The notice shall include an explanation of the basis for the termination and inform the person of his or her right to request an administrative review of the termination. Fifteen days after the mailing of the notice, the installment payment agreement shall be void, and the total amount of the tax, interest, and penalties due shall be immediately payable."
private def p30354u2 := "(c) The board shall establish procedures for an administrative review for persons requesting that review whose installment payment agreements are terminated under subdivision (b). The collection of taxes, interest, and penalties that are the subject of the terminated installment payment agreement may not be stayed during this administrative review process."
private def p30354u3 := "(d) Subdivision (b) shall not apply to any case where the board finds collection of the tax to be in jeopardy."
def ca_30354 := Procedure.bind "CA:30354" (Procedure.installment "30264" false)
  ⟨"CA:30354@RTC30354.2000105225", "72090393d7a14e9bd335cb940e4864ef0155365ff91216a55cd8b2d1372380bb"⟩
  [("CA:30354@RTC30354.2000105225/0", p30354u0),
   ("CA:30354@RTC30354.2000105225/1", p30354u1),
   ("CA:30354@RTC30354.2000105225/2", p30354u2),
   ("CA:30354@RTC30354.2000105225/3", p30354u3),
   ("CA:30354@RTC30354.2000105225/4", "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 30264.")]

def ca_32389 := Procedure.bind "CA:32389" (Procedure.installment "32305" false)
  ⟨"CA:32389@RTC32389.2000105233", "e2bf9bf40b4672f2de96eacbeca0c37cca0b7113f20d5d5fb49f25c1c053521e"⟩
  [("CA:32389@RTC32389.2000105233/0", p30354u0),
   ("CA:32389@RTC32389.2000105233/1", p30354u1),
   ("CA:32389@RTC32389.2000105233/2", p30354u2),
   ("CA:32389@RTC32389.2000105233/3", p30354u3),
   ("CA:32389@RTC32389.2000105233/4", "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 32305.")]

def ca_43448 := Procedure.bind "CA:43448" (Procedure.installment "43306" false)
  ⟨"CA:43448@RTC43448.2000105259", "527e2b5b698f58e9550b1895a7f6d01c6d13bd06ee4c09cd0a4dca6c0df3ae74"⟩
  [("CA:43448@RTC43448.2000105259/0", p30354u0),
   ("CA:43448@RTC43448.2000105259/1", p30354u1),
   ("CA:43448@RTC43448.2000105259/2", p30354u2),
   ("CA:43448@RTC43448.2000105259/3", p30354u3),
   ("CA:43448@RTC43448.2000105259/4", "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 43306.")]

def ca_60493 := Procedure.bind "CA:60493" (Procedure.installment "60355" false)
  ⟨"CA:60493@RTC60493.2000105299", "923dc42ce82266f81470b5ab1550c5f66ca4df88cdaf52e45c28b61757de4031"⟩
  [("CA:60493@RTC60493.2000105299/0", p30354u0),
   ("CA:60493@RTC60493.2000105299/1", p30354u1),
   ("CA:60493@RTC60493.2000105299/2", p30354u2),
   ("CA:60493@RTC60493.2000105299/3", p30354u3),
   ("CA:60493@RTC60493.2000105299/4", "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 60355.")]

def ca_6832 := Procedure.bind "CA:6832" (Procedure.installment "6565" true)
  ⟨"CA:6832@RTC6832.200010523.5", "b1246c553d5a46042b2a7e16b86062f0aa50cba5d2b4860512e42659f81ca091"⟩
  [("CA:6832@RTC6832.200010523.5/0", p30354u0),
   ("CA:6832@RTC6832.200010523.5/1", p30354u1),
   ("CA:6832@RTC6832.200010523.5/2", p30354u2),
   ("CA:6832@RTC6832.200010523.5/3", p30354u3),
   ("CA:6832@RTC6832.200010523.5/4", "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the due date of the tax, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 6565.")]

def ca_9033 := Procedure.bind "CA:9033" (Procedure.installment "8854" false)
  ⟨"CA:9033@RTC9033.2000105215", "9bf738cdc176924e3f56dbad95fba6893d28a3cdd43f29ce4a63786ce39cccc6"⟩
  [("CA:9033@RTC9033.2000105215/0", p30354u0),
   ("CA:9033@RTC9033.2000105215/1", p30354u1),
   ("CA:9033@RTC9033.2000105215/2", p30354u2),
   ("CA:9033@RTC9033.2000105215/3", p30354u3),
   ("CA:9033@RTC9033.2000105215/4", "(e) Except in the case of fraud, if an installment payment agreement is entered into within 45 days from the date on which the board’s notice of determination or redetermination becomes final, and the person complies with the terms of the installment payment agreement, the board shall relieve the penalty imposed pursuant to Section 8854.")]

def ca_6536 := Procedure.bind "CA:6536" (Procedure.jeopardyAssessment)
  ⟨"CA:6536@RTC6536.19849306", "c9f54f42749691c99fbdb1ed791080bccf644d8814e6efc8403c41536b78f86e"⟩
  [("CA:6536@RTC6536.19849306/0", "If the board believes that the collection of any tax or any amount of tax required to be collected and paid to the state or of any determination or other amount required to be paid to the state will be jeopardized by delay, it shall thereupon make a determination of the tax or amount of tax required to be collected or other amount, noting that fact upon the determination. The amount determined is immediately due and payable.")]

private def p30243_5u0 := "In accordance with such rules and regulations as the board may prescribe, the person against whom a jeopardy determination is made may apply for an administrative hearing for one or more of the following purposes:"
private def p30243_5u2 := "(b) To establish that the sale of property that may be seized after issuance of the jeopardy determination or any part thereof shall be delayed pending the administrative hearing because the sale would result in irreparable injury to the person; or"
private def p30243_5u3 := "(c) To request the release of all or a part of the property to the person; or"
def ca_30243_5 := Procedure.bind "CA:30243.5" (Procedure.jeopardyHearing "30243" "30242")
  ⟨"CA:30243.5@RTC30243.5.1977329", "f8ffd8afc984225d5e886715f6fa408231a4dfa44a6d30ef41183548c20a4408"⟩
  [("CA:30243.5@RTC30243.5.1977329/0", p30243_5u0),
   ("CA:30243.5@RTC30243.5.1977329/1", "(a) To establish that the determination is excessive; or"),
   ("CA:30243.5@RTC30243.5.1977329/2", p30243_5u2),
   ("CA:30243.5@RTC30243.5.1977329/3", p30243_5u3),
   ("CA:30243.5@RTC30243.5.1977329/4", "(d) To request a stay of collection activities."),
   ("CA:30243.5@RTC30243.5.1977329/5", "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 30243, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 30242 relating to the finality date of the determination or to penalty or interest.")]

def ca_32313 := Procedure.bind "CA:32313" (Procedure.jeopardyHearing "32312" "32311")
  ⟨"CA:32313@RTC32313.1977329", "85c4e05f7a7c609c3363e01bc082d850bf063ae4e269b596e2567b46049d979a"⟩
  [("CA:32313@RTC32313.1977329/0", p30243_5u0),
   ("CA:32313@RTC32313.1977329/1", "(a) To establish that the determination is excessive; or"),
   ("CA:32313@RTC32313.1977329/2", p30243_5u2),
   ("CA:32313@RTC32313.1977329/3", p30243_5u3),
   ("CA:32313@RTC32313.1977329/4", "(d) To request a stay of collection activities. The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 32312, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 32311 relating to the finality date of the determination or to penalty or interest.")]

def ca_6538_5 := Procedure.bind "CA:6538.5" (Procedure.jeopardyHearing "6538" "6537")
  ⟨"CA:6538.5@RTC6538.5.1977329", "6dd0a57e043a84a04b9cf1d7ae004135729b0593debf669230b66c92e6711432"⟩
  [("CA:6538.5@RTC6538.5.1977329/0", p30243_5u0),
   ("CA:6538.5@RTC6538.5.1977329/1", "(a) To establish that the determination is excessive; or"),
   ("CA:6538.5@RTC6538.5.1977329/2", p30243_5u2),
   ("CA:6538.5@RTC6538.5.1977329/3", p30243_5u3),
   ("CA:6538.5@RTC6538.5.1977329/4", "(d) To request a stay of collection activities."),
   ("CA:6538.5@RTC6538.5.1977329/5", "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 6538, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 6537 relating to the finality date of the determination or to penalty or interest.")]

def ca_8828_5 := Procedure.bind "CA:8828.5" (Procedure.jeopardyHearing "8828" "8827")
  ⟨"CA:8828.5@RTC8828.5.1977329", "7a710c4a69cd3babae69205bdb98cf55e65294f35d68f05714f73406e50e4e35"⟩
  [("CA:8828.5@RTC8828.5.1977329/0", p30243_5u0),
   ("CA:8828.5@RTC8828.5.1977329/1", "(a) To establish that the determination is excessive; or"),
   ("CA:8828.5@RTC8828.5.1977329/2", p30243_5u2),
   ("CA:8828.5@RTC8828.5.1977329/3", p30243_5u3),
   ("CA:8828.5@RTC8828.5.1977329/4", "(d) To request a stay of collection activities."),
   ("CA:8828.5@RTC8828.5.1977329/5", "The application shall be filed within 30 days after service of the notice of jeopardy determination and shall be in writing and state the specific factual and legal grounds upon which it is founded. No security need be posted to file the application and to obtain this hearing. However, if the person does not deposit within the 10-day period prescribed in Section 8828, such security as the board may deem necessary to ensure compliance with this part, the filing of the application shall not operate as a stay of collection activities, except sale of property seized after issuance of the jeopardy determination. Upon a showing of good cause for failure to file a timely application for administrative hearing, the board may allow a filing of the application and grant the person an administrative hearing. The filing of an application pursuant to this section shall not affect provisions of Section 8827 relating to the finality date of the determination or to penalty or interest.")]

private def p32417u0 := "In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."
def ca_32417 := Procedure.bind "CA:32417" (Procedure.judgmentInterest)
  ⟨"CA:32417@RTC32417.1984102043", "71c60caec028e4b3c0852661992d350a88f00d4a26d5ba59ad52037cb0b2f396"⟩
  [("CA:32417@RTC32417.1984102043/0", p32417u0)]

def ca_40130 := Procedure.bind "CA:40130" (Procedure.judgmentInterest)
  ⟨"CA:40130@RTC40130.1984102049", "5c194fffb60df208c75640731d6a487b520e914121af0a528445d25c349f85ad"⟩
  [("CA:40130@RTC40130.1984102049/0", p32417u0)]

def ca_41113 := Procedure.bind "CA:41113" (Procedure.judgmentInterest)
  ⟨"CA:41113@RTC41113.2021432110", "a50273fe86d5344e0720c450c65c7fc25c8df51be21bdc78c620f6f2937df214"⟩
  [("CA:41113@RTC41113.2021432110/0", "In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the department.")]

private def p43477u0 := "In any judgment, interest shall be allowed at the modified adjusted rate per annum established pursuant to Section 6591.5, upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment, or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board."
def ca_43477 := Procedure.bind "CA:43477" (Procedure.judgmentInterest)
  ⟨"CA:43477@RTC43477.1984102059", "9afa0b9aecbaf9fe1377d138fadc6662feda9ca3d42a87811bee15263d6507ea"⟩
  [("CA:43477@RTC43477.1984102059/0", p43477u0)]

def ca_45707 := Procedure.bind "CA:45707" (Procedure.judgmentInterest)
  ⟨"CA:45707@RTC45707.198713196", "230888036ab5dd7b37e12059303b59c22a7b38827fb25d3c54900dec7ec8c78a"⟩
  [("CA:45707@RTC45707.198713196/0", p43477u0)]

def ca_46527 := Procedure.bind "CA:46527" (Procedure.judgmentInterest)
  ⟨"CA:46527@RTC46527.19913006", "bae19a6d94b5b850b6e1989f3a8aeae2c525519dfb3b7c5eb366d0cc0cd896c3"⟩
  [("CA:46527@RTC46527.19913006/0", p43477u0)]

def ca_50148_1 := Procedure.bind "CA:50148.1" (Procedure.judgmentInterest)
  ⟨"CA:50148.1@RTC50148.1.1990136670", "a2ec1f03b5c24001d92be71453ddbc65693398419d3fe3f37d2183dbe9e4af0d"⟩
  [("CA:50148.1@RTC50148.1.1990136670/0", p43477u0)]

def ca_6936 := Procedure.bind "CA:6936" (Procedure.judgmentInterest)
  ⟨"CA:6936@RTC6936.19912367.6", "cf07a1ce64f69b9e02aefe8118934979dc4a4709b70a413c9b3898e8695665c7"⟩
  [("CA:6936@RTC6936.19912367.6/0", "In any judgment, interest shall be allowed at the modified adjusted rate per annum established for overpayments pursuant to Section 6591.5 upon the amount found to have been illegally collected from the date of payment of the amount to the date of allowance of credit on account of the judgment or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the board.")]

private def p30362_2u2 := "(c) This section shall apply to all claims for refund on or after the effective date of the act adding this section."
def ca_30362_2 := Procedure.bind "CA:30362.2" (Procedure.laterPaid ["30362", "30363"] ["30201", "30221", "30241"])
  ⟨"CA:30362.2@RTC30362.2.2016983", "2d33137fa82f6c874cea5cae032044067858c7d3f03b07876a7801e2085b16ce"⟩
  [("CA:30362.2@RTC30362.2.2016983/0", "(a) A claim for refund that is otherwise valid under Sections 30362 and 30363 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:30362.2@RTC30362.2.2016983/1", "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 30201), Article 3 (commencing with Section 30221), or Article 4 (commencing with Section 30241) of Chapter 4."),
   ("CA:30362.2@RTC30362.2.2016983/2", p30362_2u2)]

def ca_43452_3 := Procedure.bind "CA:43452.3" (Procedure.laterPaid ["43452"] ["43201", "43350"])
  ⟨"CA:43452.3@RTC43452.3.2016987", "dd9cbdd434b6dbfb400bee001df9138a88b7c099692c6cec3a18b41c1a550cda"⟩
  [("CA:43452.3@RTC43452.3.2016987/0", "(a) A claim for refund that is otherwise valid under Section 43452 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:43452.3@RTC43452.3.2016987/1", "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 43201) or Article 5 (commencing with Section 43350) of Chapter 3."),
   ("CA:43452.3@RTC43452.3.2016987/2", p30362_2u2)]

def ca_45652_3 := Procedure.bind "CA:45652.3" (Procedure.laterPaid ["45652"] ["45201", "45351"])
  ⟨"CA:45652.3@RTC45652.3.2016988", "64af97c6af4696e69e07b4c0781a79804d9ee29c4d8c69b853c36e512ade609c"⟩
  [("CA:45652.3@RTC45652.3.2016988/0", "(a) A claim for refund that is otherwise valid under Section 45652 that is made in the case in which the amount of fee determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:45652.3@RTC45652.3.2016988/1", "(b) For purposes of this section, “amount of fee determined” means an amount of fee, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 45201) or Article 4 (commencing with Section 45351) of Chapter 3."),
   ("CA:45652.3@RTC45652.3.2016988/2", p30362_2u2)]

def ca_46502_3 := Procedure.bind "CA:46502.3" (Procedure.laterPaid ["46502", "46503"] ["46201", "46251", "46301"])
  ⟨"CA:46502.3@RTC46502.3.2016989", "c678f058373cd5a5ea7d5d4421b15f90867b34d988e18f2a04440aab0c049075"⟩
  [("CA:46502.3@RTC46502.3.2016989/0", "(a) A claim for refund that is otherwise valid under Sections 46502 and 46503 that is made in the case in which the amount of fee determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:46502.3@RTC46502.3.2016989/1", "(b) For purposes of this section, “amount of fee determined” means an amount of fee, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 46201), Article 3 (commencing with Section 46251), or Article 4 (commencing with Section 46301) of Chapter 3."),
   ("CA:46502.3@RTC46502.3.2016989/2", p30362_2u2)]

def ca_50140_3 := Procedure.bind "CA:50140.3" (Procedure.laterPaid ["50140"] ["50113", "50120.1"])
  ⟨"CA:50140.3@RTC50140.3.20169810", "426fbbae5c1c50da9e9add3022d51bd270759f1825790e751c2a2376cde8a1a1"⟩
  [("CA:50140.3@RTC50140.3.20169810/0", "(a) A claim for refund that is otherwise valid under Section 50140 that is made in the case in which the amount of fee determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:50140.3@RTC50140.3.20169810/1", "(b) For purposes of this section, “amount of fee determined” means an amount of fee, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 50113) or Article 4 (commencing with Section 50120.1) of Chapter 3."),
   ("CA:50140.3@RTC50140.3.20169810/2", p30362_2u2)]

def ca_55222_3 := Procedure.bind "CA:55222.3" (Procedure.laterPaid ["55222"] ["55061", "55101"])
  ⟨"CA:55222.3@RTC55222.3.20169811", "052d20eb466793329882881e27d165b0ea40e621eda2e94b64bebaa7b3867ead"⟩
  [("CA:55222.3@RTC55222.3.20169811/0", "(a) A claim for refund that is otherwise valid under Section 55222 that is made in the case in which the amount of fee determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:55222.3@RTC55222.3.20169811/1", "(b) For purposes of this section, “amount of fee determined” means an amount of fee, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 55061) or Article 4 (commencing with Section 55101) of Chapter 3."),
   ("CA:55222.3@RTC55222.3.20169811/2", p30362_2u2)]

def ca_60522_3 := Procedure.bind "CA:60522.3" (Procedure.laterPaid ["60522", "60523"] ["60301", "60310", "60330"])
  ⟨"CA:60522.3@RTC60522.3.20169812", "0828a4f6f667462344cc669a4800f03b75220949f7e5f84c5e7e258b4b0badf3"⟩
  [("CA:60522.3@RTC60522.3.20169812/0", "(a) A claim for refund that is otherwise valid under Sections 60522 and 60523 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:60522.3@RTC60522.3.20169812/1", "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 60301), Article 3 (commencing with Section 60310), or Article 4 (commencing with Section 60330) of Chapter 6."),
   ("CA:60522.3@RTC60522.3.20169812/2", p30362_2u2)]

def ca_6902_6 := Procedure.bind "CA:6902.6" (Procedure.laterPaid ["6902", "6904"] ["6481", "6511", "6536"])
  ⟨"CA:6902.6@RTC6902.6.2016981", "e5c58d0dc26966a24feda4ed49facac9fcf65d2625c9684dc7059b4c71ee219e"⟩
  [("CA:6902.6@RTC6902.6.2016981/0", "(a) A claim for refund that is otherwise valid under Sections 6902 and 6904 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:6902.6@RTC6902.6.2016981/1", "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5."),
   ("CA:6902.6@RTC6902.6.2016981/2", "(c) This section shall apply only to claims for refunds made on or after the effective date of the act adding this section.")]

def ca_9152_3 := Procedure.bind "CA:9152.3" (Procedure.laterPaid ["9152", "9153"] ["8776", "8801", "8826"])
  ⟨"CA:9152.3@RTC9152.3.2016982", "49f6b20e2c7ac06b2d624e12171d92a97ea59d6ac39081b68c620a93c8797972"⟩
  [("CA:9152.3@RTC9152.3.2016982/0", "(a) A claim for refund that is otherwise valid under Sections 9152 and 9153 that is made in the case in which the amount of tax determined has not been paid in full shall be deemed to be a timely filed claim for refund with respect to all subsequent payments applied to that determination."),
   ("CA:9152.3@RTC9152.3.2016982/1", "(b) For purposes of this section, “amount of tax determined” means an amount of tax, interest, or penalty, with respect to a single determination made under Article 2 (commencing with Section 8776), Article 3 (commencing with Section 8801), or Article 4 (commencing with Section 8826) of Chapter 4."),
   ("CA:9152.3@RTC9152.3.2016982/2", p30362_2u2)]

private def p30459_3u0 := "Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."
def ca_30459_3 := Procedure.bind "CA:30459.3" (Procedure.levyAdjustment)
  ⟨"CA:30459.3@RTC30459.3.1993589160", "1ec3443b34b3dda2294e8b1ed6e4d9af17eb6e9093a643273906955aad33dbee"⟩
  [("CA:30459.3@RTC30459.3.1993589160/0", p30459_3u0)]

def ca_32473 := Procedure.bind "CA:32473" (Procedure.levyAdjustment)
  ⟨"CA:32473@RTC32473.1993589162", "731b8d8bee4dbd14ccab6f5302dabd1a2bdb1187da77f2562e953bf6c1a6225d"⟩
  [("CA:32473@RTC32473.1993589162/0", p30459_3u0)]

def ca_40213 := Procedure.bind "CA:40213" (Procedure.levyAdjustment)
  ⟨"CA:40213@RTC40213.1993589165", "d23f34eb07e5f39e892c882a75838784437c58ef4cb1fb125412508f68fc0630"⟩
  [("CA:40213@RTC40213.1993589165/0", p30459_3u0)]

def ca_41173 := Procedure.bind "CA:41173" (Procedure.levyAdjustment)
  ⟨"CA:41173@RTC41173.1993589167", "ad49b47fcb8453fef4ad07dbab418d14a4bb085ec5df3ce841ce5659fa0dfb34"⟩
  [("CA:41173@RTC41173.1993589167/0", p30459_3u0)]

def ca_43524 := Procedure.bind "CA:43524" (Procedure.levyAdjustment)
  ⟨"CA:43524@RTC43524.1993589169", "e88c5e88ef86b83e9a80756dac782c05d03c50921fed2652fe6b7fca22f94f9b"⟩
  [("CA:43524@RTC43524.1993589169/0", p30459_3u0)]

def ca_45869 := Procedure.bind "CA:45869" (Procedure.levyAdjustment)
  ⟨"CA:45869@RTC45869.1993589172", "bc9c133fc91981d157adbfde0eb01418445df15f2faee81c3a645089da5a92e3"⟩
  [("CA:45869@RTC45869.1993589172/0", p30459_3u0)]

def ca_46624 := Procedure.bind "CA:46624" (Procedure.levyAdjustment)
  ⟨"CA:46624@RTC46624.199549733", "16672e72d73d4c66881f526c65bff6cbbd29c80e6fa919b272cf864792d5da8e"⟩
  [("CA:46624@RTC46624.199549733/0", p30459_3u0)]

def ca_50156_13 := Procedure.bind "CA:50156.13" (Procedure.levyAdjustment)
  ⟨"CA:50156.13@RTC50156.13.1993589179", "5a72c44957ec79ee865a89a116423a30c67325b87cf535b0fe755624f2aec284"⟩
  [("CA:50156.13@RTC50156.13.1993589179/0", p30459_3u0)]

private def p55334u0 := "Exemptions from levy under Chapter 4 (commencing with Section 703.010) of Title 9 of the Code of Civil Procedure shall be adjusted for purposes of enforcing the collection of debts under this part to reflect changes in the California Consumer Price Index whenever the change is more than 5 percent higher than any previous adjustment."
def ca_55334 := Procedure.bind "CA:55334" (Procedure.levyAdjustment)
  ⟨"CA:55334@RTC55334.19924071", "1721604e1cd111dfb50969f5a8f9242727cf7eb19f3e85894201a38a05a8dfc3"⟩
  [("CA:55334@RTC55334.19924071/0", p55334u0)]

def ca_60633 := Procedure.bind "CA:60633" (Procedure.levyAdjustment)
  ⟨"CA:60633@RTC60633.199491217", "33135973ae73fdace1094205545e2f4b15a67318db1943b4923d59ac67aa87fc"⟩
  [("CA:60633@RTC60633.199491217/0", p55334u0)]

def ca_7095 := Procedure.bind "CA:7095" (Procedure.levyAdjustment)
  ⟨"CA:7095@RTC7095.198815741", "d35aff2f123475d0e3617d3df340fc6e3cf41528a3af478b7c3e232e43d47822"⟩
  [("CA:7095@RTC7095.198815741/0", p55334u0)]

def ca_8273 := Procedure.bind "CA:8273" (Procedure.levyAdjustment)
  ⟨"CA:8273@RTC8273.1993589142", "12c2962bf202126b0253dd0f3582e153392584ef48c526c893028860301cd6ff"⟩
  [("CA:8273@RTC8273.1993589142/0", p30459_3u0)]

def ca_9273 := Procedure.bind "CA:9273" (Procedure.levyAdjustment)
  ⟨"CA:9273@RTC9273.1993589144", "7c90286c55137e28073bc283b14fe0a3f73c0f7186b16853978e42288487d3d7"⟩
  [("CA:9273@RTC9273.1993589144/0", p30459_3u0)]

private def p11472u0 := "The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proofs, trials, and appeals are applicable to the proceedings."
def ca_11472 := Procedure.bind "CA:11472" (Procedure.litigate "")
  ⟨"CA:11472@RTC11472.19986958", "19450f500fb2a24c585deb8fa11db9ebd214b31caf10a553bc77c3b86e3f1ae8"⟩
  [("CA:11472@RTC11472.19986958/0", p11472u0)]

def ca_32433 := Procedure.bind "CA:32433" (Procedure.litigate "32431(a)")
  ⟨"CA:32433@RTC32433.199860930", "50ca67820fb91acbb1c1663012f306df9a18b17eade110cce17451910d540e96"⟩
  [("CA:32433@RTC32433.199860930/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 32431, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

def ca_38512 := Procedure.bind "CA:38512" (Procedure.litigate "")
  ⟨"CA:38512@RTC38512.1976176", "7d76e37d9abdc08cc0272c1dd7596825787e3e9ca6203193af4732db32f0f3d2"⟩
  [("CA:38512@RTC38512.1976176/0", p11472u0)]

def ca_38623 := Procedure.bind "CA:38623" (Procedure.litigate "")
  ⟨"CA:38623@RTC38623.1976176", "ac2a87a5d0310ca958b0b589f0351832cc2be54a5881533768710a53fa23977e"⟩
  [("CA:38623@RTC38623.1976176/0", p11472u0)]

def ca_40137 := Procedure.bind "CA:40137" (Procedure.litigate "40135(a)")
  ⟨"CA:40137@RTC40137.199860931", "dfd34ae10ff0b0b4b5bd93540f110281d8cfa147407a493ba80afad644084742"⟩
  [("CA:40137@RTC40137.199860931/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 40135, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

private def p40142u0 := "The Attorney General shall prosecute the action, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals are applicable to the proceedings."
def ca_40142 := Procedure.bind "CA:40142" (Procedure.litigate "")
  ⟨"CA:40142@RTC40142.1974991", "987c896550696da3f0722a529739a9f8204e5f37e7fd1a8d12f7f6e33c5f554b"⟩
  [("CA:40142@RTC40142.1974991/0", p40142u0)]

def ca_41114_3 := Procedure.bind "CA:41114.3" (Procedure.litigate "41114.1(a)")
  ⟨"CA:41114.3@RTC41114.3.199860933", "5f0fe5de456b44ec941224c37f2945030bb95806d3a001ca3926461576a5a6af"⟩
  [("CA:41114.3@RTC41114.3.199860933/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 41114.1, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

def ca_41116 := Procedure.bind "CA:41116" (Procedure.litigate "")
  ⟨"CA:41116@RTC41116.1976443", "4c7688847b8586ff83c15cf84698ad8d47eca7cd2f8cc449410edfdac9981016"⟩
  [("CA:41116@RTC41116.1976443/0", p40142u0)]

def ca_43483 := Procedure.bind "CA:43483" (Procedure.litigate "43481(a)")
  ⟨"CA:43483@RTC43483.199860938", "3336842c2fc92cf7afd37739b546e13efa2eb05d7d68fb4784eff9622ba01b63"⟩
  [("CA:43483@RTC43483.199860938/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 43481, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

def ca_45753 := Procedure.bind "CA:45753" (Procedure.litigate "45751(a)")
  ⟨"CA:45753@RTC45753.199860942", "1a62771ab171a482446eb55cb65eb8687124b42a025f83f946c0a5d6db397492"⟩
  [("CA:45753@RTC45753.199860942/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 45751, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

def ca_46543 := Procedure.bind "CA:46543" (Procedure.litigate "46541(a)")
  ⟨"CA:46543@RTC46543.199860946", "8a50e5385a8857d2bd22133afaad38f8c34362856724045f7853f98bad85fd46"⟩
  [("CA:46543@RTC46543.199860946/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 46541, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

def ca_50150_2 := Procedure.bind "CA:50150.2" (Procedure.litigate "50150(a)")
  ⟨"CA:50150.2@RTC50150.2.199860950", "44b3e8b1c7a830e991b58900684d28ba899a4e08fcdd417b3a46058f475a7f08"⟩
  [("CA:50150.2@RTC50150.2.199860950/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 50150, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

def ca_55263 := Procedure.bind "CA:55263" (Procedure.litigate "55263(a)")
  ⟨"CA:55263@RTC55263.199860954", "50394b8882059d68c9c048a60040c15c00ec920aceebb236892aea9fe95d1a18"⟩
  [("CA:55263@RTC55263.199860954/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 55263, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

def ca_60563 := Procedure.bind "CA:60563" (Procedure.litigate "60561(a)")
  ⟨"CA:60563@RTC60563.199860959", "e9047fd135720b777a1dca39afe85bc9a90a66ccdb9cafa69dd83971984b6ea0"⟩
  [("CA:60563@RTC60563.199860959/0", "The Attorney General shall prosecute any action brought pursuant to subdivision (a) of Section 60561, and the provisions of the Code of Civil Procedure relating to service of summons, pleadings, proof, trials, and appeals shall apply to the proceedings.")]

def ca_6712 := Procedure.bind "CA:6712" (Procedure.litigate "")
  ⟨"CA:6712@RTC6712.194136", "5ae18d445f6e1c7ac1064628d57707fd4e4ad647300611a37a5f0331e12e5a0c"⟩
  [("CA:6712@RTC6712.194136/0", p11472u0)]

def ca_6963 := Procedure.bind "CA:6963" (Procedure.litigate "")
  ⟨"CA:6963@RTC6963.194136", "258d471fd3ff9b053b65835cd8c7b37b1334dd45b9b6124f0890ab482b901c90"⟩
  [("CA:6963@RTC6963.194136/0", p11472u0)]

private def p11574_5u0 := "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the State on account of any alleged overpayments."
def ca_11574_5 := Procedure.bind "CA:11574.5" (Procedure.lostDemands)
  ⟨"CA:11574.5@RTC11574.5.1957808", "27b60aa88e0944d242c31677e83ae43aca162c94fe97c719696ab77449a3b57d"⟩
  [("CA:11574.5@RTC11574.5.1957808/0", p11574_5u0)]

def ca_32415 := Procedure.bind "CA:32415" (Procedure.lostDemands)
  ⟨"CA:32415@RTC32415.19551842", "d5b073e52572544d13653804ab3d6e24cc312db23fe41ed5908f8630c4df41a3"⟩
  [("CA:32415@RTC32415.19551842/0", p11574_5u0)]

private def p38604u0 := "Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the state on account of overpayment."
def ca_38604 := Procedure.bind "CA:38604" (Procedure.lostDemands)
  ⟨"CA:38604@RTC38604.1976176", "7e1baa5d0bc2ffda9ab54447445642ac66273e0c579d9971d2ae8d6eab3179ae"⟩
  [("CA:38604@RTC38604.1976176/0", p38604u0)]

def ca_40114 := Procedure.bind "CA:40114" (Procedure.lostDemands)
  ⟨"CA:40114@RTC40114.1974991", "89170e309a34e0c5dc21787eeba45394102039d65a31c9761bb17f8e6c67fa12"⟩
  [("CA:40114@RTC40114.1974991/0", p38604u0)]

def ca_41103 := Procedure.bind "CA:41103" (Procedure.lostDemands)
  ⟨"CA:41103@RTC41103.1976443", "761872cc1f53bf8b6f488508b7ad98505e41eaa01466ce33afdda677f75634dc"⟩
  [("CA:41103@RTC41103.1976443/0", p38604u0)]

private def p43453u0 := "Failure to file a claim within the time prescribed in this article constitutes a waiver of all demands against the state on account of the overpayment."
def ca_43453 := Procedure.bind "CA:43453" (Procedure.lostDemands)
  ⟨"CA:43453@RTC43453.19817563", "716cc6a4579c9ca25f6459aea0fe2e2e22bddc344d5ba9e8089ff985cd84c38b"⟩
  [("CA:43453@RTC43453.19817563/0", p43453u0)]

private def p43475u0 := "Failure to bring suit or action within the time specified in this article constitutes a waiver of all demands against the state on account of any alleged overpayments."
def ca_43475 := Procedure.bind "CA:43475" (Procedure.lostDemands)
  ⟨"CA:43475@RTC43475.19817563", "f79e97efd804d4ca9375fb52d31880e723b6e62021250f08a192e01365e5d79e"⟩
  [("CA:43475@RTC43475.19817563/0", p43475u0)]

def ca_45653 := Procedure.bind "CA:45653" (Procedure.lostDemands)
  ⟨"CA:45653@RTC45653.198713196", "2cf33552dc6e066d1c787c2ea6b5e773be7420f4fd12d83044da7738581ce19c"⟩
  [("CA:45653@RTC45653.198713196/0", p43453u0)]

def ca_45705 := Procedure.bind "CA:45705" (Procedure.lostDemands)
  ⟨"CA:45705@RTC45705.198713196", "e8c073bb004f72dd6bb75fae841f86360ca01d63796593507d48aee37f05dab2"⟩
  [("CA:45705@RTC45705.198713196/0", p43475u0)]

def ca_46504 := Procedure.bind "CA:46504" (Procedure.lostDemands)
  ⟨"CA:46504@RTC46504.19913006", "0a1ee32316d0c48212c77fd726837e4191e537e56589f1ab4bc5cfbe35417550"⟩
  [("CA:46504@RTC46504.19913006/0", p43453u0)]

def ca_46525 := Procedure.bind "CA:46525" (Procedure.lostDemands)
  ⟨"CA:46525@RTC46525.19913006", "00b05a2e2eabf8c1d4105a1fd6c96d81ad2e96a31985a800cbd3bfb0d7bf3b59"⟩
  [("CA:46525@RTC46525.19913006/0", p43475u0)]

def ca_55223 := Procedure.bind "CA:55223" (Procedure.lostDemands)
  ⟨"CA:55223@RTC55223.19924071", "72f0a6b706ed59d08182c469b16f778b6be576d6161c35d4260d6cbef67bbb0e"⟩
  [("CA:55223@RTC55223.19924071/0", p43453u0)]

def ca_55245 := Procedure.bind "CA:55245" (Procedure.lostDemands)
  ⟨"CA:55245@RTC55245.19924071", "20a91d3bfbc70d83261f7d81bd071aca9e9c480ae9eafa94823e118a558f09e3"⟩
  [("CA:55245@RTC55245.19924071/0", p43475u0)]

def ca_6905 := Procedure.bind "CA:6905" (Procedure.lostDemands)
  ⟨"CA:6905@RTC6905.194136", "049095b4bb8f87dc6d627c124c13560d974b83e491b8dfd06250839cba611fb7"⟩
  [("CA:6905@RTC6905.194136/0", "Failure to file a claim within the time prescribed in this article constitutes a waiver of any demand against the State on account of overpayment.")]

def ca_9173_6 := Procedure.bind "CA:9173.6" (Procedure.lostDemands)
  ⟨"CA:9173.6@RTC9173.6.19572129", "c3ade16f44420b3252cfa5d392c39f70b7c02fed0754e9b9073f2ef46c42b055"⟩
  [("CA:9173.6@RTC9173.6.19572129/0", p11574_5u0)]

private def p30457u0 := "(a) The board shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program."
private def p30457u1 := "(b) A taxpayer is not required to participate in the managed audit program."
def ca_30457 := Procedure.bind "CA:30457" (Procedure.managed .taxpayer)
  ⟨"CA:30457@RTC30457.201410511", "8ec62071c91316d2fe4b10a098064bb5026b33e1c88c7ab3bb39f1fa71c1ccfa"⟩
  [("CA:30457@RTC30457.201410511/0", p30457u0),
   ("CA:30457@RTC30457.201410511/1", p30457u1)]

def ca_32458 := Procedure.bind "CA:32458" (Procedure.managed .taxpayer)
  ⟨"CA:32458@RTC32458.201410516", "48a91ece1d7850d92f74bfe50dc165e4a112fb646104cdb85b4958b93652c73f"⟩
  [("CA:32458@RTC32458.201410516/0", p30457u0),
   ("CA:32458@RTC32458.201410516/1", p30457u1)]

def ca_40177 := Procedure.bind "CA:40177" (Procedure.managed .utility)
  ⟨"CA:40177@RTC40177.201410521", "b0142a0dac9bbd5b314f52c828eaece395135c94c5bec4c77cbd8c6953a5787b"⟩
  [("CA:40177@RTC40177.201410521/0", "(a) The board shall determine which electric utility’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program."),
   ("CA:40177@RTC40177.201410521/1", "(b) An electric utility is not required to participate in the managed audit program.")]

def ca_41133 := Procedure.bind "CA:41133" (Procedure.managed .serviceOrSeller)
  ⟨"CA:41133@RTC41133.2021432130", "82283bca1c8768bf2729bdd3e67ab6266deb3cee775c60c0c6a1e2a14c33a858"⟩
  [("CA:41133@RTC41133.2021432130/0", "(a) The department shall determine which service supplier’s or seller’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program."),
   ("CA:41133@RTC41133.2021432130/1", "(b) A service supplier or seller is not required to participate in the managed audit program.")]

def ca_43507 := Procedure.bind "CA:43507" (Procedure.managed .taxpayer)
  ⟨"CA:43507@RTC43507.201410531", "dda980b306fd035fdbe368779ddf536c1469d22ae6c51c6bb5acc53da0ef5a67"⟩
  [("CA:43507@RTC43507.201410531/0", p30457u0),
   ("CA:43507@RTC43507.201410531/1", p30457u1)]

private def p45855_6u0 := "(a) The board shall determine which feepayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program."
private def p45855_6u1 := "(b) A feepayer is not required to participate in the managed audit program."
def ca_45855_6 := Procedure.bind "CA:45855.6" (Procedure.managed .fee)
  ⟨"CA:45855.6@RTC45855.6.201410536", "3cabe9426846574c6cd0f8c0ba063e8bae835e5f68a9af9ad4cd31a1915080ef"⟩
  [("CA:45855.6@RTC45855.6.201410536/0", p45855_6u0),
   ("CA:45855.6@RTC45855.6.201410536/1", p45855_6u1)]

def ca_46607 := Procedure.bind "CA:46607" (Procedure.managed .fee)
  ⟨"CA:46607@RTC46607.201410541", "45c02742cd8310d0ae5b5a509f11c0c30f88da49c01828ed8f60a9f520f2cd22"⟩
  [("CA:46607@RTC46607.201410541/0", p45855_6u0),
   ("CA:46607@RTC46607.201410541/1", p45855_6u1)]

def ca_50155_6 := Procedure.bind "CA:50155.6" (Procedure.managed .fee)
  ⟨"CA:50155.6@RTC50155.6.201410546", "64146ff9ed2074bb48b288f01d87abfcda9bd001a671cf383a6d18f1631f32fe"⟩
  [("CA:50155.6@RTC50155.6.201410546/0", p45855_6u0),
   ("CA:50155.6@RTC50155.6.201410546/1", p45855_6u1)]

def ca_55306 := Procedure.bind "CA:55306" (Procedure.managed .fee)
  ⟨"CA:55306@RTC55306.201410551", "ead7ba49e79f885f31da951c62a17c98b83b07121a32690eabe486a9f07fa3ee"⟩
  [("CA:55306@RTC55306.201410551/0", p45855_6u0),
   ("CA:55306@RTC55306.201410551/1", p45855_6u1)]

def ca_60611 := Procedure.bind "CA:60611" (Procedure.managed .taxpayer)
  ⟨"CA:60611@RTC60611.201410556", "0cd57caaa297107b4690b8c72b5fb8d013c7b9bb2771af67789efd16d2370da3"⟩
  [("CA:60611@RTC60611.201410556/0", p30457u0),
   ("CA:60611@RTC60611.201410556/1", p30457u1)]

def ca_7076 := Procedure.bind "CA:7076" (Procedure.managed .taxpayer)
  ⟨"CA:7076@RTC7076.2003871", "bc1d7718aba85162035a8084278cbb241cfa49cdd274008b26922df91d75efa5"⟩
  [("CA:7076@RTC7076.2003871/0", "(a) The State Board of Equalization shall determine which taxpayer’s accounts are eligible for the managed audit program in a manner that is consistent with the efficient use of its auditing resources and the maximum effectiveness of the program."),
   ("CA:7076@RTC7076.2003871/1", p30457u1)]

def ca_8258 := Procedure.bind "CA:8258" (Procedure.managed .taxpayer)
  ⟨"CA:8258@RTC8258.20141051", "c52c9a1050b3e22ff31f932fff718dbf1d2fc7f178912b5195102185703e165f"⟩
  [("CA:8258@RTC8258.20141051/0", p30457u0),
   ("CA:8258@RTC8258.20141051/1", p30457u1)]

def ca_9259 := Procedure.bind "CA:9259" (Procedure.managed .taxpayer)
  ⟨"CA:9259@RTC9259.20141056", "fc3f44f9ef8b8e513221c43a1105f2a642d18c78a8b3d730a3413dfe7e5d508a"⟩
  [("CA:9259@RTC9259.20141056/0", p30457u0),
   ("CA:9259@RTC9259.20141056/1", p30457u1)]

def ca_6902_1 := Procedure.bind "CA:6902.1" (Procedure.mobile)
  ⟨"CA:6902.1@RTC6902.1.19817811", "449e7347bbf5365f44654dcbf6caf194bad447be91e46ee304714a471f3dbbd7"⟩
  [("CA:6902.1@RTC6902.1.19817811/0", "(a) Upon receipt of proof to its satisfaction that, in connection with the sale, through a dealer and not on the dealer’s own account, of a used mobilehome on which the registration was transferred during the period from January 1, 1977 to January 1, 1980, and on which use tax has been paid on items not part of a mobilehome as a vehicle as set forth in Sections 6012.2 and 6276.1, the State Board of Equalization shall refund such overpayment to the purchaser of the mobilehome."),
   ("CA:6902.1@RTC6902.1.19817811/1", "(b) Notwithstanding the provisions of Section 6902, any purchaser entitled to a refund pursuant to subdivision (a) may file a claim for refund until December 31, 1982.")]

private def p38414u0 := "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 percent of the amount of the determination shall be added thereto."
def ca_38414 := Procedure.bind "CA:38414" (Procedure.negligence)
  ⟨"CA:38414@RTC38414.1976176", "ae6a522655481bda58ff7a371231a817f0000e5189193cd17c458ce574e269c1"⟩
  [("CA:38414@RTC38414.1976176/0", p38414u0)]

def ca_40074 := Procedure.bind "CA:40074" (Procedure.negligence)
  ⟨"CA:40074@RTC40074.1974991", "04cc842dde221eb61e042e19910e24850a2b41879d0ba2964eadf2a6bc8595a8"⟩
  [("CA:40074@RTC40074.1974991/0", p38414u0)]

def ca_41073 := Procedure.bind "CA:41073" (Procedure.negligence)
  ⟨"CA:41073@RTC41073.202143280", "fe293ae12db522b686ae90bf9b2e97d57335b8c941f8893d98d388dcdab495cf"⟩
  [("CA:41073@RTC41073.202143280/0", p38414u0)]

def ca_60312 := Procedure.bind "CA:60312" (Procedure.negligence)
  ⟨"CA:60312@RTC60312.199491217", "c5ca53f503b6698b9c98b8539ddc65e77b80a40f1a8878a197107bfe50bdba9e"⟩
  [("CA:60312@RTC60312.199491217/0", p38414u0)]

def ca_6484 := Procedure.bind "CA:6484" (Procedure.negligence)
  ⟨"CA:6484@RTC6484.194136", "c4fedc2b37ec2c197df95ede1bb2c438849ac0eeef9661853eb39abc881a8c76"⟩
  [("CA:6484@RTC6484.194136/0", "If any part of the deficiency for which a deficiency determination is made is due to negligence or intentional disregard of this part or authorized rules and regulations, a penalty of 10 per cent of the amount of the determination shall be added thereto.")]

private def p38617u0 := "A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the person paying the amount or by any person other than the person who paid the amount."
def ca_38617 := Procedure.bind "CA:38617" (Procedure.noAssigneeJudgment)
  ⟨"CA:38617@RTC38617.1976176", "8c38345585c0397122e6126abb7760d44ff9c7a93c17e76dd0d0385bc36c26e0"⟩
  [("CA:38617@RTC38617.1976176/0", p38617u0)]

def ca_40131 := Procedure.bind "CA:40131" (Procedure.noAssigneeJudgment)
  ⟨"CA:40131@RTC40131.1974991", "3818d3276189ca6a6085dc3c8a216e50c614142491829adbb95f4eb1ba0448a9"⟩
  [("CA:40131@RTC40131.1974991/0", p38617u0)]

def ca_41114 := Procedure.bind "CA:41114" (Procedure.noAssigneeJudgment)
  ⟨"CA:41114@RTC41114.2021432111", "1505a4ac04aa9b8b2912f6c1c3511e6ae8f79812463aafe0487e089096e4648a"⟩
  [("CA:41114@RTC41114.2021432111/0", "A judgment shall not be rendered in favor of the plaintiff in any action brought against the department to recover any amount paid when the action is brought by or in the name of an assignee of the person paying the amount or by any person other than the person who paid the amount.")]

def ca_60548 := Procedure.bind "CA:60548" (Procedure.noAssigneeJudgment)
  ⟨"CA:60548@RTC60548.199491217", "31f4f03584e86af729a40da46083b5b4aacbbc16ac20cdf337e7cbdca9cd075a"⟩
  [("CA:60548@RTC60548.199491217/0", "A judgment shall not be rendered in favor of the plaintiff in any action brought against the board to recover any amount paid when the action is brought by or in the name of an assignee of the person paying the tax or by any person other than the person who paid the tax.")]

def ca_6937 := Procedure.bind "CA:6937" (Procedure.noAssigneeJudgment)
  ⟨"CA:6937@RTC6937.194136", "069c43e533d19e26682d21e67af978a9e6f0d5e938d4fd4b87ed89aa2fa67943"⟩
  [("CA:6937@RTC6937.194136/0", p38617u0)]

private def p11572u0 := "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally assessed or collected unless a claim for refund or credit has been duly filed."
def ca_11572 := Procedure.bind "CA:11572" (Procedure.noClaimNoAction)
  ⟨"CA:11572@RTC11572.1957808", "398ec61ae91f5f87a97a6ab56b75c7dfae1802e33110a6562df8d5da225e4796"⟩
  [("CA:11572@RTC11572.1957808/0", p11572u0)]

def ca_32412 := Procedure.bind "CA:32412" (Procedure.noClaimNoAction)
  ⟨"CA:32412@RTC32412.19551842", "a55a26d837a53069bcec9d79140b78264f0e1cd6c2ff52e407731696e9c7aa4e"⟩
  [("CA:32412@RTC32412.19551842/0", p11572u0)]

def ca_38612 := Procedure.bind "CA:38612" (Procedure.noClaimNoAction)
  ⟨"CA:38612@RTC38612.198749834", "9720de76b9522d5adae9f388426e6b769e120954e551cee605b5e060958ed52c"⟩
  [("CA:38612@RTC38612.198749834/0", "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 (commencing with Section 38601).")]

def ca_43472 := Procedure.bind "CA:43472" (Procedure.noClaimNoAction)
  ⟨"CA:43472@RTC43472.19817563", "f13065227af51668e435b7df71ecf78bf1f8da6175f62ac573a1019e14ddb4f8"⟩
  [("CA:43472@RTC43472.19817563/0", p11572u0)]

def ca_45702 := Procedure.bind "CA:45702" (Procedure.noClaimNoAction)
  ⟨"CA:45702@RTC45702.198713196", "f47af6b986b3da5521876d40b25a26fc78f8e831a5bad1a4c2433cd2bd718a0a"⟩
  [("CA:45702@RTC45702.198713196/0", p11572u0)]

def ca_46522 := Procedure.bind "CA:46522" (Procedure.noClaimNoAction)
  ⟨"CA:46522@RTC46522.19913006", "60ac4736846cf5ffe29b284c156d3a1fdb5d801242aad61a84d6afc3bc5f22ac"⟩
  [("CA:46522@RTC46522.19913006/0", p11572u0)]

def ca_55242 := Procedure.bind "CA:55242" (Procedure.noClaimNoAction)
  ⟨"CA:55242@RTC55242.19924071", "58aca7ac03a138c6348364f0be145090edec0b77973ccc2dfce02a513512ed15"⟩
  [("CA:55242@RTC55242.19924071/0", p11572u0)]

def ca_60542 := Procedure.bind "CA:60542" (Procedure.noClaimNoAction)
  ⟨"CA:60542@RTC60542.199491217", "8f9bb0da1ca1072bb6a82b2bc45a4aeba9d59e32d3744fbb7060959d23ab01b6"⟩
  [("CA:60542@RTC60542.199491217/0", p11572u0)]

def ca_6932 := Procedure.bind "CA:6932" (Procedure.noClaimNoAction)
  ⟨"CA:6932@RTC6932.1984144191", "a47a21a0def7efc582fb558817b48d3b429689d761472181e28547ad954dd4c9"⟩
  [("CA:6932@RTC6932.1984144191/0", "No suit or proceeding shall be maintained in any court for the recovery of any amount alleged to have been erroneously or illegally determined or collected unless a claim for refund or credit has been duly filed pursuant to Article 1 (commencing with Section 6901).")]

def ca_9172 := Procedure.bind "CA:9172" (Procedure.noClaimNoAction)
  ⟨"CA:9172@RTC9172.19572129", "28d88dcb1c09917652a445811bc30def5ffa6d69f35200ba3dfb1a4d586ab0ab"⟩
  [("CA:9172@RTC9172.19572129/0", p11572u0)]

def ca_6511 := Procedure.bind "CA:6511" (Procedure.noReturn)
  ⟨"CA:6511@RTC6511.19849304", "9f8a24e20b054aa2acd050e9ec80a2cd065b81730c6c95646bcd096f72145bc1"⟩
  [("CA:6511@RTC6511.19849304/0", "If any person fails to make a return, the board shall make an estimate of the amount of the gross receipts of the person, or, as the case may be, of the amount of the total sales price of tangible personal property sold or purchased by the person, the storage, use, or other consumption of which in this state is subject to the use tax. The estimate shall be made for the period or periods in respect to which the person failed to make a return and shall be based upon any information which is in the board’s possession or may come in its possession. Upon the basis of this estimate the board shall compute and determine the amount of tax or other amount required to be paid to the state, adding to the sum thus arrived at a penalty equal to 10 percent thereof. One or more determinations may be made for one or for more than one period. When a business is discontinued a determination may be made at any time thereafter, within the periods specified in Section 6487, as to liability arising out of that business, irrespective of whether the determination is issued prior to the due date of the liability as otherwise specified in this part.")]

def ca_6902 := Procedure.bind "CA:6902" (Procedure.normalLimit)
  ⟨"CA:6902@RTC6902.19929026", "231b706adfd6f5e8890737c1467588fa3c181377709057bdcccd1a68dc458e84"⟩
  [("CA:6902@RTC6902.19929026/0", "(a) (1) For persons required to file returns on other than an annual basis, except as provided in subdivision (b) no refund shall be approved by the board after three years from the last day of the month following the close of the quarterly period for which the overpayment was made, or, with respect to determinations made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5 of this part, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within that period."),
   ("CA:6902@RTC6902.19929026/1", "(2) For persons required to file returns on an annual basis, except as provided in subdivision (b) no refund shall be approved by the board after three years from the last day of the calendar month following the one-year period for which the overpayment was made, or with respect to determinations made under Article 2 (commencing with Section 6481), Article 3 (commencing with Section 6511), or Article 4 (commencing with Section 6536) of Chapter 5, after six months from the date the determinations become final, or after six months from the date of overpayment, whichever period expires the later, unless a claim therefor is filed with the board within that period. No credit shall be approved by the board after the expiration of that period unless a claim for credit is filed with the board within that period, or unless the credit relates to a period for which a waiver is given pursuant to Section 6488."),
   ("CA:6902@RTC6902.19929026/2", "(b) A refund may be approved by the board for any period for which a waiver is given under Section 6488 if a claim therefor is filed with the board before the expiration of the period agreed upon.")]

private def p30203u0 := "In making a determination the board may offset overpayments for a month or months against underpayments for another month or months and against the interest and penalties on the underpayments."
def ca_30203 := Procedure.bind "CA:30203" (Procedure.offsetPeriod false [])
  ⟨"CA:30203@RTC30203.19591040", "05a9020de987080fa6a90211456eff0d28feb0c3493ff594f92d374a33ac3d8b"⟩
  [("CA:30203@RTC30203.19591040/0", p30203u0)]

private def p30222u0 := "In making a determination the board may offset overpayments for a month or months against underpayments for another month or months and against interest and penalties on the underpayments."
def ca_30222 := Procedure.bind "CA:30222" (Procedure.offsetPeriod false [])
  ⟨"CA:30222@RTC30222.19591040", "423caaf5e3cc42a7a3609269ec32fb2fdc11f52bc3a504fd2160041368625e0c"⟩
  [("CA:30222@RTC30222.19591040/0", p30222u0)]

def ca_38413 := Procedure.bind "CA:38413" (Procedure.offsetPeriod true ["38451", "38606"])
  ⟨"CA:38413@RTC38413.1976176", "7aa000127c3a55b11a2fd8eb89b704bd3417c2b11cbd2a8329ca08640ebf1d55"⟩
  [("CA:38413@RTC38413.1976176/0", "In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on underpayments and overpayments shall be computed in the manner set forth in Sections 38451 and 38606.")]

private def p40073u0 := "In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments."
def ca_40073 := Procedure.bind "CA:40073" (Procedure.offsetPeriod true [])
  ⟨"CA:40073@RTC40073.1974991", "a6538948738c22e02db39d3ab047857e75c08b7ad82bd6a853e8d1c1b1275df5"⟩
  [("CA:40073@RTC40073.1974991/0", p40073u0)]

def ca_40082 := Procedure.bind "CA:40082" (Procedure.offsetPeriod true [])
  ⟨"CA:40082@RTC40082.1974991", "2b4dc7c12cd9c63e172bff28a4131713ddd5aa22c4908f4e626fc9af02e263a9"⟩
  [("CA:40082@RTC40082.1974991/0", p40073u0)]

def ca_41081 := Procedure.bind "CA:41081" (Procedure.offsetPeriod true [])
  ⟨"CA:41081@RTC41081.202143285", "8c648db00c6cf155170720aad9f6062b77dcb042821f0a08d025d22b3463ba9f"⟩
  [("CA:41081@RTC41081.202143285/0", "In making a determination the department may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments.")]

private def p6483u0 := "In making a determination the board may offset overpayments for a period or periods, together with interest on the overpayments, against underpayments for another period or periods, against penalties, and against the interest on the underpayments. The interest on underpayments and overpayments shall be computed in the manner set forth in Sections 6591 and 6907."
def ca_6483 := Procedure.bind "CA:6483" (Procedure.offsetPeriod true ["6591", "6907"])
  ⟨"CA:6483@RTC6483.194136", "fb14bfc6e356f14c0c9a690511827ab2a177f27d1237b38d391e4f6baf06dc19"⟩
  [("CA:6483@RTC6483.194136/0", p6483u0)]

def ca_6512 := Procedure.bind "CA:6512" (Procedure.offsetPeriod true ["6591", "6907"])
  ⟨"CA:6512@RTC6512.194136", "c058d7b33d875c0f1fe7bfaf04df69171070c1803bb1296a63d3292915e0f1f7"⟩
  [("CA:6512@RTC6512.194136/0", p6483u0)]

def ca_8778 := Procedure.bind "CA:8778" (Procedure.offsetPeriod false [])
  ⟨"CA:8778@RTC8778.194138", "2a5aa319aba1b92200121e145abe2089a7f5eb37412db1a190fab769ca3d47d8"⟩
  [("CA:8778@RTC8778.194138/0", p30203u0)]

def ca_8802 := Procedure.bind "CA:8802" (Procedure.offsetPeriod false [])
  ⟨"CA:8802@RTC8802.194138", "ccc96009488fc5bd084beb0a9efd6fab984d903733fe0beca70a5c9d111213df"⟩
  [("CA:8802@RTC8802.194138/0", p30222u0)]

private def p30367u0 := "(a) If the board determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon."
private def p30367u1 := "(b) If any person who has filed a claim for refund requests the board to defer action on the claim, the board, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the board to defer action on the claim."
def ca_30367 := Procedure.bind "CA:30367" (Procedure.overpayment)
  ⟨"CA:30367@RTC30367.19984206", "8064cb2f6d282a3928a701d414ed4a4e379fd2aa464ff76f5fab206fd6202cbb"⟩
  [("CA:30367@RTC30367.19984206/0", p30367u0),
   ("CA:30367@RTC30367.19984206/1", p30367u1)]

def ca_32406 := Procedure.bind "CA:32406" (Procedure.overpayment)
  ⟨"CA:32406@RTC32406.19984207", "80bb042e4c5b74b8e58b8e3bedf54e3cef8dcc4bc1cb941624d6941a73208c53"⟩
  [("CA:32406@RTC32406.19984207/0", p30367u0),
   ("CA:32406@RTC32406.19984207/1", p30367u1)]

def ca_38607 := Procedure.bind "CA:38607" (Procedure.overpayment)
  ⟨"CA:38607@RTC38607.1976176", "7f41bc8e495bf3a5e9dcb036beedfe65840a4b20553e76fd7b9c8062363a40bb"⟩
  [("CA:38607@RTC38607.1976176/0", p30367u0),
   ("CA:38607@RTC38607.1976176/1", p30367u1)]

def ca_40117 := Procedure.bind "CA:40117" (Procedure.overpayment)
  ⟨"CA:40117@RTC40117.19984208", "9aecfa6a9348ba847832ee5499cfd1de34370a600232d71a250b6741b20cd56d"⟩
  [("CA:40117@RTC40117.19984208/0", p30367u0),
   ("CA:40117@RTC40117.19984208/1", p30367u1)]

def ca_41106 := Procedure.bind "CA:41106" (Procedure.overpayment)
  ⟨"CA:41106@RTC41106.2021432106", "77cef3e04b8ab61b0060033e6f63ac2e9b9d7af71ecc080282e22f72f28f41f9"⟩
  [("CA:41106@RTC41106.2021432106/0", "(a) If the department determines that any overpayment has been made intentionally or by reason of carelessness, it shall not allow any interest thereon."),
   ("CA:41106@RTC41106.2021432106/1", "(b) If any person who has filed a claim for refund requests the department to defer action on the claim, the department, as a condition to deferring action, may require the claimant to waive interest for the period during which the person requests the department to defer action on the claim.")]

def ca_43456 := Procedure.bind "CA:43456" (Procedure.overpayment)
  ⟨"CA:43456@RTC43456.199842010", "d21d63ea0553b3f7a3cc3426716c2a2021b3a2cbfba97f89f6025deffcbcecf6"⟩
  [("CA:43456@RTC43456.199842010/0", p30367u0),
   ("CA:43456@RTC43456.199842010/1", p30367u1)]

def ca_45656 := Procedure.bind "CA:45656" (Procedure.overpayment)
  ⟨"CA:45656@RTC45656.199842011", "0d83169886ed419e92ab28c2fab3615347996f6aa9ad6f273af5ff95bf4c2bbc"⟩
  [("CA:45656@RTC45656.199842011/0", p30367u0),
   ("CA:45656@RTC45656.199842011/1", p30367u1)]

def ca_50142_2 := Procedure.bind "CA:50142.2" (Procedure.overpayment)
  ⟨"CA:50142.2@RTC50142.2.199842013", "5089523327b1b7cce11069e1558a5229e90fda4e3caabff535dd95998ff76660"⟩
  [("CA:50142.2@RTC50142.2.199842013/0", p30367u0),
   ("CA:50142.2@RTC50142.2.199842013/1", p30367u1)]

def ca_55226 := Procedure.bind "CA:55226" (Procedure.overpayment)
  ⟨"CA:55226@RTC55226.199842014", "5523c148a0c670b8c19b86a2bd519915371aa82e124926e99cb5f268bfb6425b"⟩
  [("CA:55226@RTC55226.199842014/0", p30367u0),
   ("CA:55226@RTC55226.199842014/1", p30367u1)]

def ca_60525 := Procedure.bind "CA:60525" (Procedure.overpayment)
  ⟨"CA:60525@RTC60525.199842015", "06059b63931f6947ed759c5938e0f64d08d999f9f8bd235f14cadab654596202"⟩
  [("CA:60525@RTC60525.199842015/0", p30367u0),
   ("CA:60525@RTC60525.199842015/1", p30367u1)]

def ca_6908 := Procedure.bind "CA:6908" (Procedure.overpayment)
  ⟨"CA:6908@RTC6908.1968540", "5c6ac2ca05ddb3e6c69cea667a466fbd9838d84daf1710bac694db2aee79cfbb"⟩
  [("CA:6908@RTC6908.1968540/0", p30367u0),
   ("CA:6908@RTC6908.1968540/1", p30367u1)]

def ca_8131 := Procedure.bind "CA:8131" (Procedure.overpayment)
  ⟨"CA:8131@RTC8131.19984202", "4c3ce92344fe430a911d3a96ffd7182443c863f73baa6b208f4fa253595d5cc6"⟩
  [("CA:8131@RTC8131.19984202/0", p30367u0),
   ("CA:8131@RTC8131.19984202/1", p30367u1)]

def ca_9156 := Procedure.bind "CA:9156" (Procedure.overpayment)
  ⟨"CA:9156@RTC9156.19984203", "23e7a7ff4e5f549be960cad4c76b5a29195d9bf5c555dcfcde52d8694dd0d4a4"⟩
  [("CA:9156@RTC9156.19984203/0", p30367u0),
   ("CA:9156@RTC9156.19984203/1", p30367u1)]

private def p2636u0 := "Notwithstanding any other provision of law, in the case of a deficiency in the payment of taxes due and payable pursuant to this chapter, the tax collector, with the approval of the board of supervisors, may accept such partial payment from the taxpayer. Such partial payments are to be applied first to all penalties, interest and costs with the balance being applied to the taxes due. The difference between the amount paid by the taxpayer and the amount due shall be treated as a delinquent tax in the same manner as any other delinquent tax."
def ca_2636 := Procedure.bind "CA:2636" (Procedure.partialAllowed)
  ⟨"CA:2636@RTC2636.1979242", "cca01d682c9cd510616c46b2d733780b76a7f4dd7e9f47d2fa3d9c31c4505ddb"⟩
  [("CA:2636@RTC2636.1979242/0", p2636u0)]

def ca_2708 := Procedure.bind "CA:2708" (Procedure.partialAllowed)
  ⟨"CA:2708@RTC2708.1979242", "f755241811bd91936f3b2638b2e09de9b32a24cc96726138f3d59f0bf6310cac"⟩
  [("CA:2708@RTC2708.1979242/0", p2636u0)]

def ca_2927_6 := Procedure.bind "CA:2927.6" (Procedure.partialAllowed)
  ⟨"CA:2927.6@RTC2927.6.1979242", "7b3f1e874ec3e2039fb9011acfa8b64ec66aa3e4a886a8e0d92d6f8613187c4d"⟩
  [("CA:2927.6@RTC2927.6.1979242/0", p2636u0)]

private def p30353u0 := "The board shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the board a written partnership agreement that provides that all business assets shall be held in the name of the partnership."
def ca_30353 := Procedure.bind "CA:30353" (Procedure.partnership)
  ⟨"CA:30353@RTC30353.199610037", "76a88caa09de7adc31925ad6ff74b0804bedaf16534b1fa55b90aded5c2faa15"⟩
  [("CA:30353@RTC30353.199610037/0", p30353u0)]

def ca_32388 := Procedure.bind "CA:32388" (Procedure.partnership)
  ⟨"CA:32388@RTC32388.199610038", "1f0f26bc838b2e224fb82c97597abe0bfd4a82064ed00bca3d941f835e501196"⟩
  [("CA:32388@RTC32388.199610038/0", p30353u0)]

def ca_40166 := Procedure.bind "CA:40166" (Procedure.partnership)
  ⟨"CA:40166@RTC40166.1996100310", "c284a2e094cc607fb1473a92536a65f2c6cc7bed852481c5ad9fb9e73c03bb98"⟩
  [("CA:40166@RTC40166.1996100310/0", p30353u0)]

def ca_41127_5 := Procedure.bind "CA:41127.5" (Procedure.partnership)
  ⟨"CA:41127.5@RTC41127.5.2021432124", "977a91dfe7f4e326169e16044b8310ad8d342949fc362512cd13a3af1a1e6953"⟩
  [("CA:41127.5@RTC41127.5.2021432124/0", "The department shall not be subject to subdivisions (c) and (d) of Section 16307 of the Corporations Code unless, at the time of application for or issuance of a permit, license, or registration number under this part, the applicant furnishes to the department a written partnership agreement that provides that all business assets shall be held in the name of the partnership.")]

def ca_43447 := Procedure.bind "CA:43447" (Procedure.partnership)
  ⟨"CA:43447@RTC43447.1996100312", "1646faea7f94d6f1c85890d42df8a7814910242bd8e4ef6e415544cddf3ba2bd"⟩
  [("CA:43447@RTC43447.1996100312/0", p30353u0)]

def ca_45608 := Procedure.bind "CA:45608" (Procedure.partnership)
  ⟨"CA:45608@RTC45608.1996100313", "eb33adf48076e3c2508c1e6e34e3870919fd987f68f6304534c4e79f6be8b18e"⟩
  [("CA:45608@RTC45608.1996100313/0", p30353u0)]

def ca_46463 := Procedure.bind "CA:46463" (Procedure.partnership)
  ⟨"CA:46463@RTC46463.1996100314", "e539c7e1b56c84d0f0b2430442667a5f771dda73d1e0f41c471eebf5b15b3fc9"⟩
  [("CA:46463@RTC46463.1996100314/0", p30353u0)]

def ca_50138_5 := Procedure.bind "CA:50138.5" (Procedure.partnership)
  ⟨"CA:50138.5@RTC50138.5.1996100315", "645fc4fa8c839c4472e2360ab9f10b15729054d50768999e226700f685ccf5d8"⟩
  [("CA:50138.5@RTC50138.5.1996100315/0", p30353u0)]

def ca_55208 := Procedure.bind "CA:55208" (Procedure.partnership)
  ⟨"CA:55208@RTC55208.1996100316", "146d3bbbe658e3d0cb58f904cbe8676c943ce9a152d1bc5b4b1ff977e5e2b7c3"⟩
  [("CA:55208@RTC55208.1996100316/0", p30353u0)]

def ca_60492 := Procedure.bind "CA:60492" (Procedure.partnership)
  ⟨"CA:60492@RTC60492.1996100317", "4b0b543b2e1e973674829f1b5dd32cb47ea9b1efa687d388bdc89a6a41a3efe9"⟩
  [("CA:60492@RTC60492.1996100317/0", p30353u0)]

def ca_7983 := Procedure.bind "CA:7983" (Procedure.partnership)
  ⟨"CA:7983@RTC7983.199860913", "e99ac429aa1078322537afc39fb99c8218f3f1972dc4f036e774abec1c2cff65"⟩
  [("CA:7983@RTC7983.199860913/0", p30353u0)]

def ca_9032 := Procedure.bind "CA:9032" (Procedure.partnership)
  ⟨"CA:9032@RTC9032.199610035", "acd2187a24e5d50390980608af09f5366dde40f2c598cc438af452b09117111d"⟩
  [("CA:9032@RTC9032.199610035/0", p30353u0)]

def ca_30264 := Procedure.bind "CA:30264" (Procedure.payWhenFinal true .ordinary)
  ⟨"CA:30264@RTC30264.19591040", "b51e7e3e0efa5f0db0b438d29877558873667cdada90587ee98aed4a3648ca5b"⟩
  [("CA:30264@RTC30264.19591040/0", "All determinations made by the board under Article 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto.")]

def ca_32305 := Procedure.bind "CA:32305" (Procedure.payWhenFinal false .ordinary)
  ⟨"CA:32305@RTC32305.1967881", "42ce1351b9d83d7ea109eea458ae25c3811287f02c2577b79c4653986621c5a8"⟩
  [("CA:32305@RTC32305.1967881/0", "All amounts determined to be due by the board under Article 2 or 3 of this chapter are due and payable at the time they become final, and if not paid when due and payable, there shall be added thereto a penalty of 10 percent of the amount determined to be due.")]

private def p38446u0 := "All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto."
def ca_38446 := Procedure.bind "CA:38446" (Procedure.payWhenFinal true .ordinary)
  ⟨"CA:38446@RTC38446.1976176", "e48e8b6659686c5ccb0ca315fbe74570cc892968a8991978217766c60601380c"⟩
  [("CA:38446@RTC38446.1976176/0", p38446u0)]

def ca_40096 := Procedure.bind "CA:40096" (Procedure.payWhenFinal true .ordinary)
  ⟨"CA:40096@RTC40096.1993589163", "3a4405c267d634c47743717e90c628fdaedf04e2f148fabe1f570f21b8e79436"⟩
  [("CA:40096@RTC40096.1993589163/0", "All determinations made by the board under Article 3 (commencing with Section 40071) or Article 4 (commencing with Section 40081) are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto.")]

def ca_41090 := Procedure.bind "CA:41090" (Procedure.payWhenFinal true .ordinary)
  ⟨"CA:41090@RTC41090.202143292", "4bee2a2e4062c193cdf48e0b79c9430628d2d19cfe859ea5adfc12ce7d6785b6"⟩
  [("CA:41090@RTC41090.202143292/0", "All determinations made by the department under Article 3 or 4 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto.")]

def ca_43306 := Procedure.bind "CA:43306" (Procedure.payWhenFinal false .ordinary)
  ⟨"CA:43306@RTC43306.198249634", "924b0530f74fc22d111e4547e9cb65835190dc0aa49ab52fdb7ac26cb63d0dd0"⟩
  [("CA:43306@RTC43306.198249634/0", "All amounts determined to be due by the board under Article 2 (commencing with Section 43201) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable.")]

def ca_45306 := Procedure.bind "CA:45306" (Procedure.payWhenFinal false .ordinary)
  ⟨"CA:45306@RTC45306.198713196", "4716f56707f001be604f0b5b1c701ce936e86763d00aba402298733f66815575"⟩
  [("CA:45306@RTC45306.198713196/0", "All amounts determined to be due by the board under Article 2 (commencing with Section 45201) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable.")]

def ca_46356 := Procedure.bind "CA:46356" (Procedure.payWhenFinal false .ordinary)
  ⟨"CA:46356@RTC46356.19913006", "a0e8b4b1d6b3d37d567a29747db68b6c4907cd955313fe3570c2f095a243f19c"⟩
  [("CA:46356@RTC46356.19913006/0", "All amounts determined to be due by the board under Article 2 (commencing with Section 46201) or Article 3 (commencing with Section 46251) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable.")]

def ca_50119 := Procedure.bind "CA:50119" (Procedure.payWhenFinal false .ordinary)
  ⟨"CA:50119@RTC50119.1990136655", "58e6e66e69019ef3697d34fc9ecc7a2d78a2e699dca733ef3539cdaeddbe0d9f"⟩
  [("CA:50119@RTC50119.1990136655/0", "All amounts determined to be due by the board under Article 2 (commencing with Section 50113) are due and payable at the time they become final, and, if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable.")]

def ca_55086 := Procedure.bind "CA:55086" (Procedure.payWhenFinal false .ordinary)
  ⟨"CA:55086@RTC55086.19924071", "5fee82483d060d225aea9835fa59b155230fd9337787d52f9083794690aceb18"⟩
  [("CA:55086@RTC55086.19924071/0", "All amounts determined to be due by the board under Article 2 (commencing with Section 55061) are due and payable at the time they become final, and if not paid when due and payable, a penalty of 10 percent of the amount determined to be due shall be added to the amount due and payable.")]

def ca_60355 := Procedure.bind "CA:60355" (Procedure.payWhenFinal true .boardWithCopy)
  ⟨"CA:60355@RTC60355.199491217", "951d4607f0dc064f8c4b795613e6beb8239a7b448169f06def6f33c4e31361e4"⟩
  [("CA:60355@RTC60355.199491217/0", "All determinations made by the board under this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto. Payment shall be made in the form of a remittance payable to the board and shall be filed with the board together with a copy of the notice of determination which the board shall furnish to the person for that purpose.")]

def ca_6565 := Procedure.bind "CA:6565" (Procedure.payWhenFinal true .ordinary)
  ⟨"CA:6565@RTC6565.194136", "a3a9eaa2f5d3108e9471a701c4c9e61878c43ce1875e626080f016b02ef74255"⟩
  [("CA:6565@RTC6565.194136/0", "All determinations made by the board under Articles 2 or 3 of this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 per cent of the amount of the determination, exclusive of interest and penalties, shall be added thereto.")]

def ca_7713 := Procedure.bind "CA:7713" (Procedure.payWhenFinal true .controllerFiledWithBoardWithCopy)
  ⟨"CA:7713@RTC7713.2000105312", "812add7f7c7d097dcd5fce46d796bc3734503b52a1e7aea161a6b2ae857bf68e"⟩
  [("CA:7713@RTC7713.2000105312/0", "All determinations made by the board under this chapter are due and payable at the time they become final. If they are not paid when due and payable, a penalty of 10 percent of the amount of the determination, exclusive of interest and penalties, shall be added thereto. Payments shall be made in the form of a remittance payable to the Controller and shall be filed with the board together with a copy of the notice of determination which the board shall furnish to the supplier for that purpose.")]

def ca_8854 := Procedure.bind "CA:8854" (Procedure.payWhenFinal true .ordinary)
  ⟨"CA:8854@RTC8854.19547", "92c7e8c57f469aee643870954e04d40438b418d90c8ab2e41660b3337d1e263a"⟩
  [("CA:8854@RTC8854.19547/0", p38446u0)]

private def p30261_5u0 := "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the board issues its order or decision upon the petition for redetermination."
def ca_30261_5 := Procedure.bind "CA:30261.5" (Procedure.petitionGrounds)
  ⟨"CA:30261.5@RTC30261.5.1967881", "1eaf5aef73b7cf86e61a5274b0c6cc731377cc5691aa5d70e980fc05ee00bbd5"⟩
  [("CA:30261.5@RTC30261.5.1967881/0", p30261_5u0)]

def ca_32301_5 := Procedure.bind "CA:32301.5" (Procedure.petitionGrounds)
  ⟨"CA:32301.5@RTC32301.5.1967881", "5fa335eb41e671d16167d40ebea97bcb49fe0e36d3919fb13bdaff93b104cba9"⟩
  [("CA:32301.5@RTC32301.5.1967881/0", p30261_5u0)]

def ca_40092 := Procedure.bind "CA:40092" (Procedure.petitionGrounds)
  ⟨"CA:40092@RTC40092.1974991", "2a466ef3ad07c8a8c2911e39bb975732a000d04d8b9a705bf20f834e383d2295"⟩
  [("CA:40092@RTC40092.1974991/0", p30261_5u0)]

def ca_41086 := Procedure.bind "CA:41086" (Procedure.petitionGrounds)
  ⟨"CA:41086@RTC41086.202143288", "72bf15c9f84f514d38537de377fcbb531599d123918dca15f940fd7b25a5787c"⟩
  [("CA:41086@RTC41086.202143288/0", "Every petition for redetermination shall be in writing and shall state the specific grounds upon which the petition is founded. The petition may be amended to state additional grounds at any time prior to the date on which the department issues its order or decision upon the petition for redetermination.")]

def ca_43302 := Procedure.bind "CA:43302" (Procedure.petitionGrounds)
  ⟨"CA:43302@RTC43302.19817563", "e06431a79bb8cd06a190d39a87206e15652a45b8074ff0eea530ad9d504b5de0"⟩
  [("CA:43302@RTC43302.19817563/0", p30261_5u0)]

def ca_46352 := Procedure.bind "CA:46352" (Procedure.petitionGrounds)
  ⟨"CA:46352@RTC46352.19913006", "9845f7b6c276026b9d437321fe50af8e8e8ffb6c07f3abf60c377a9d02344a64"⟩
  [("CA:46352@RTC46352.19913006/0", p30261_5u0)]

def ca_55082 := Procedure.bind "CA:55082" (Procedure.petitionGrounds)
  ⟨"CA:55082@RTC55082.19924071", "98eb3ade8999382f52640218fca4d5f50e38d94f3177bb6c37a659484a198b29"⟩
  [("CA:55082@RTC55082.19924071/0", p30261_5u0)]

def ca_60351 := Procedure.bind "CA:60351" (Procedure.petitionGrounds)
  ⟨"CA:60351@RTC60351.199491217", "26b5feb6f2f3ca86d45053f27e66a80bb54b4dd7713b4882cf27cd726bb98b3c"⟩
  [("CA:60351@RTC60351.199491217/0", p30261_5u0)]

def ca_6561_5 := Procedure.bind "CA:6561.5" (Procedure.petitionGrounds)
  ⟨"CA:6561.5@RTC6561.5.1967881", "775b24949299885df61dfad6fdb394ea57323283804145dba80d6a14a422ad5a"⟩
  [("CA:6561.5@RTC6561.5.1967881/0", p30261_5u0)]

def ca_8851_5 := Procedure.bind "CA:8851.5" (Procedure.petitionGrounds)
  ⟨"CA:8851.5@RTC8851.5.1967881", "7ad7761c54a31144d4c4bfffbbab2cc509eddac6d382f67aa421b364e59cb153"⟩
  [("CA:8851.5@RTC8851.5.1967881/0", p30261_5u0)]

private def p30458_4u0 := "The board shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the board and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional taxes, any subsequent notice of tax due, or other substantive notices. Additionally, the board shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers."
def ca_30458_4 := Procedure.bind "CA:30458.4" (Procedure.plainLanguage)
  ⟨"CA:30458.4@RTC30458.4.19924386", "50990a4d633f1593c8318b31297e2e113cb0ecc514a3f49d986df5b1421f8561"⟩
  [("CA:30458.4@RTC30458.4.19924386/0", p30458_4u0)]

def ca_32464 := Procedure.bind "CA:32464" (Procedure.plainLanguage)
  ⟨"CA:32464@RTC32464.19924388", "23a694e66a4ae8f2dffa4757ae5c2c6f2b365b26c0c2757fb0c8de84eefbc42f"⟩
  [("CA:32464@RTC32464.19924388/0", p30458_4u0)]

def ca_40204 := Procedure.bind "CA:40204" (Procedure.plainLanguage)
  ⟨"CA:40204@RTC40204.19924389", "71319e7ae0368987152042a689230ce1c010993ed6e8a3dbec55baf5dc46ff22"⟩
  [("CA:40204@RTC40204.19924389/0", p30458_4u0)]

def ca_41164 := Procedure.bind "CA:41164" (Procedure.plainLanguage)
  ⟨"CA:41164@RTC41164.2021432142", "6281f26d170879e5b2ddd6c8d1af1405c1ff80b87c505c6d32c5d137f531dd6d"⟩
  [("CA:41164@RTC41164.2021432142/0", "The department shall prepare and publish brief but comprehensive statements in simple and nontechnical language that explain procedures, remedies, and the rights and obligations of the department and taxpayers. As appropriate, statements shall be provided to taxpayers with the initial notice of audit, the notice of proposed additional surcharges, any subsequent notice of surcharge due, or other substantive notices. Additionally, the department shall include this language for statements in the annual tax information bulletins that are mailed to taxpayers.")]

def ca_60625 := Procedure.bind "CA:60625" (Procedure.plainLanguage)
  ⟨"CA:60625@RTC60625.199491217", "446ffacc990b2582da8fbf0bc93d77900fd79b55fd05fffd80e09b075d9e2510"⟩
  [("CA:60625@RTC60625.199491217/0", p30458_4u0)]

def ca_8264 := Procedure.bind "CA:8264" (Procedure.plainLanguage)
  ⟨"CA:8264@RTC8264.19924382", "3a88fd295f8617a2a58af6686d57e26339e385ba115462842d2dd4a488710b19"⟩
  [("CA:8264@RTC8264.19924382/0", p30458_4u0)]

def ca_9264 := Procedure.bind "CA:9264" (Procedure.plainLanguage)
  ⟨"CA:9264@RTC9264.19924384", "199233c7159c0fccf63a69565d4a2a1883745b7dc975d7e13143b421a4de16e8"⟩
  [("CA:9264@RTC9264.19924384/0", p30458_4u0)]

private def p38514u0 := "In the action a certificate by the board showing the delinquency shall be prima facie evidence of the determination of the tax or the amount of tax, of the delinquency of the amounts set forth, and of the compliance by the board with all the provisions of this part in relation to the computation and determination of the amounts."
def ca_38514 := Procedure.bind "CA:38514" (Procedure.primaFacie)
  ⟨"CA:38514@RTC38514.1976176", "d8e10a6fd6b627f075b025f894bb14616c57c4ed862acc76d2d51bc8fa02df5e"⟩
  [("CA:38514@RTC38514.1976176/0", p38514u0)]

def ca_40144 := Procedure.bind "CA:40144" (Procedure.primaFacie)
  ⟨"CA:40144@RTC40144.1974991", "aea3c6f59a2203ca00d0995f1cf1ae1f97b5686d6c04da5b807ff3ab0aed0257"⟩
  [("CA:40144@RTC40144.1974991/0", "In the action a certificate by the board showing the delinquency shall be prima facie evidence of the determination of the surcharge or the amount of surcharge, of the delinquency of the amounts set forth, and of the compliance by the board with all the provisions of this part in relation to the computation and determination of the amounts.")]

def ca_6714 := Procedure.bind "CA:6714" (Procedure.primaFacie)
  ⟨"CA:6714@RTC6714.194136", "e56333bc5ea4a5110a7aa17248a6bb9177f96c19babc229886d6b729f86312e5"⟩
  [("CA:6714@RTC6714.194136/0", p38514u0)]

private def p30458_7u0 := "The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases that take more time than the appropriate standard timeframe."
def ca_30458_7 := Procedure.bind "CA:30458.7" (Procedure.promptCases)
  ⟨"CA:30458.7@RTC30458.7.19924386", "902161a079dc3c560fb07b94688c853e554856dffd73988f61e07a8302697adb"⟩
  [("CA:30458.7@RTC30458.7.19924386/0", p30458_7u0)]

def ca_32467 := Procedure.bind "CA:32467" (Procedure.promptCases)
  ⟨"CA:32467@RTC32467.19924388", "82ed24d8520c194b2ae9fb49ddd272ae200ebc65503288c116786f9778f68f62"⟩
  [("CA:32467@RTC32467.19924388/0", p30458_7u0)]

private def p40207u0 := "The board shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases which take more time than the appropriate standard timeframe."
def ca_40207 := Procedure.bind "CA:40207" (Procedure.promptCases)
  ⟨"CA:40207@RTC40207.19924389", "91edc40ed42019a25910c71137927e6552cf9d1cdac7f2f8602f221611107abe"⟩
  [("CA:40207@RTC40207.19924389/0", p40207u0)]

def ca_41167 := Procedure.bind "CA:41167" (Procedure.promptCases)
  ⟨"CA:41167@RTC41167.2021432145", "8b21f5a0437158031518a7f7de8416233ea8a8ac431fb42219f79d4c89870caa"⟩
  [("CA:41167@RTC41167.2021432145/0", "The department shall, in cooperation with the Taxpayers’ Rights Advocate, and other interested taxpayer-oriented groups, develop a plan to reduce the time required to resolve petitions for redetermination and claims for refunds. The plan shall include determination of standard timeframes and special review of cases which take more time than the appropriate standard timeframe.")]

def ca_55328 := Procedure.bind "CA:55328" (Procedure.promptCases)
  ⟨"CA:55328@RTC55328.19924071", "d5981eed763863b51ac614a5a6d662796226ac646e85ea29cd305a2f0cab0e09"⟩
  [("CA:55328@RTC55328.19924071/0", p40207u0)]

def ca_60628 := Procedure.bind "CA:60628" (Procedure.promptCases)
  ⟨"CA:60628@RTC60628.199491217", "2cf174a65e6d729e14effad739f894fc71e0adce362d6b1ea299d9e781b3f09a"⟩
  [("CA:60628@RTC60628.199491217/0", p30458_7u0)]

def ca_8267 := Procedure.bind "CA:8267" (Procedure.promptCases)
  ⟨"CA:8267@RTC8267.19924382", "91c53c1675b92bd9b44a8eb1c78cde045c70aa1a9ffd688cde49eb1a88841bd5"⟩
  [("CA:8267@RTC8267.19924382/0", p30458_7u0)]

def ca_9267 := Procedure.bind "CA:9267" (Procedure.promptCases)
  ⟨"CA:9267@RTC9267.19924384", "bbb26bda29704f335c3e6f1a3bea239948254fa94d951eb0e6879f653abdc829"⟩
  [("CA:9267@RTC9267.19924384/0", p40207u0)]

private def p32556u0 := "Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense, or within two years after the violation is discovered, whichever is later."
def ca_32556 := Procedure.bind "CA:32556" (Procedure.prosecution true)
  ⟨"CA:32556@RTC32556.1986136136", "27c5660b945a482934c4fe81f1ae7e1116f1e49f196e8aed68b6d6b30adc1226"⟩
  [("CA:32556@RTC32556.1986136136/0", p32556u0)]

private def p38804u0 := "Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after the commission of the offense."
def ca_38804 := Procedure.bind "CA:38804" (Procedure.prosecution false)
  ⟨"CA:38804@RTC38804.1976176", "ad7d0c9e3db9b2ae14180f56ac047023748cb24c62045404f73bcc43f26389b8"⟩
  [("CA:38804@RTC38804.1976176/0", p38804u0)]

private def p40188u0 := "Any prosecution for violation of any of the penal provisions of this part shall be instituted within three years after commission of the offense or within two years after the violation is discovered, whichever is later."
def ca_40188 := Procedure.bind "CA:40188" (Procedure.prosecution true)
  ⟨"CA:40188@RTC40188.1986136137", "3d7f495dd7b2298b202d056ae5826aeefdfab8672bafec72eb22bd67d5da9ff2"⟩
  [("CA:40188@RTC40188.1986136137/0", p40188u0)]

def ca_41143_8 := Procedure.bind "CA:41143.8" (Procedure.prosecution true)
  ⟨"CA:41143.8@RTC41143.8.1986136138", "5ee7151a09f706e59e4b5fdf27a4107614dcfd1e6a5ff0c93d5d6ed0abec4211"⟩
  [("CA:41143.8@RTC41143.8.1986136138/0", p40188u0)]

def ca_43607 := Procedure.bind "CA:43607" (Procedure.prosecution false)
  ⟨"CA:43607@RTC43607.19817563", "78a8fb99fe3006e12a3dbc1149c6c84e92e1db5481127e9c85c595b04e89039d"⟩
  [("CA:43607@RTC43607.19817563/0", p38804u0)]

def ca_46706 := Procedure.bind "CA:46706" (Procedure.prosecution false)
  ⟨"CA:46706@RTC46706.19913006", "3a96b5d4619783ac45bd573063f48b08aef2b0f77e27ecc64a50a5947ae95cec"⟩
  [("CA:46706@RTC46706.19913006/0", p38804u0)]

def ca_60708 := Procedure.bind "CA:60708" (Procedure.prosecution true)
  ⟨"CA:60708@RTC60708.199491217", "8c752e876b79066daf8a2a6eaa13c843843a3140272e3952d64d07d77f9663ea"⟩
  [("CA:60708@RTC60708.199491217/0", p32556u0)]

def ca_8406 := Procedure.bind "CA:8406" (Procedure.prosecution true)
  ⟨"CA:8406@RTC8406.2000105348", "b34560010f423c26b87f6f5827ade35ed5f0c014b20a1838154ba95cc33def4a"⟩
  [("CA:8406@RTC8406.2000105348/0", p32556u0)]

def ca_9355 := Procedure.bind "CA:9355" (Procedure.prosecution true)
  ⟨"CA:9355@RTC9355.1986136122", "7c46be8fb57d838e712da0925a3338122ec98a9fe29c4b68e544a30b87e698b8"⟩
  [("CA:9355@RTC9355.1986136122/0", p32556u0)]

private def p30458_2u0 := "(a) The board shall develop and implement an education and information program directed at, but not limited to, all of the following groups:"
private def p30458_2u3 := "(b) The education and information program shall include all of the following:"
private def p30458_2u4 := "(1) A program of written communication with newly registered taxpayers explaining in simplified terms their duties and responsibilities."
private def p30458_2u5 := "(2) Participation in seminars and similar programs organized by federal, state, and local agencies."
private def p30458_2u6 := "(3) Revision of taxpayer educational materials currently produced by the board that explain the most common areas of taxpayer nonconformance in simplified terms."
private def p30458_2u7 := "(4) Implementation of a continuing education program for audit and compliance personnel to include the application of new legislation to taxpayer activities and areas of recurrent taxpayer noncompliance or inconsistency of administration."
private def p30458_2u8 := "(c) Electronic media used pursuant to this section shall not represent the voice, picture, or name of members of the board or of the Controller."
def ca_30458_2 := Procedure.bind "CA:30458.2" (Procedure.publicEducation)
  ⟨"CA:30458.2@RTC30458.2.199992918", "f8ce1e8d300317387089d6cbf56ca6ece1f5031471767dc8c619005754645236"⟩
  [("CA:30458.2@RTC30458.2.199992918/0", p30458_2u0),
   ("CA:30458.2@RTC30458.2.199992918/1", "(1) Taxpayers newly registered with the board."),
   ("CA:30458.2@RTC30458.2.199992918/2", "(2) Board audit and compliance staff."),
   ("CA:30458.2@RTC30458.2.199992918/3", p30458_2u3),
   ("CA:30458.2@RTC30458.2.199992918/4", p30458_2u4),
   ("CA:30458.2@RTC30458.2.199992918/5", p30458_2u5),
   ("CA:30458.2@RTC30458.2.199992918/6", p30458_2u6),
   ("CA:30458.2@RTC30458.2.199992918/7", p30458_2u7),
   ("CA:30458.2@RTC30458.2.199992918/8", p30458_2u8)]

def ca_32462 := Procedure.bind "CA:32462" (Procedure.publicEducation)
  ⟨"CA:32462@RTC32462.199992925", "e59ae8b85ec66db533227ba562b51be3dae41940c63677e8cff52385aea55128"⟩
  [("CA:32462@RTC32462.199992925/0", p30458_2u0),
   ("CA:32462@RTC32462.199992925/1", "(1) Taxpayers newly registered with the board."),
   ("CA:32462@RTC32462.199992925/2", "(2) Board audit and compliance staff."),
   ("CA:32462@RTC32462.199992925/3", p30458_2u3),
   ("CA:32462@RTC32462.199992925/4", p30458_2u4),
   ("CA:32462@RTC32462.199992925/5", p30458_2u5),
   ("CA:32462@RTC32462.199992925/6", p30458_2u6),
   ("CA:32462@RTC32462.199992925/7", p30458_2u7),
   ("CA:32462@RTC32462.199992925/8", p30458_2u8)]

def ca_60623 := Procedure.bind "CA:60623" (Procedure.publicEducation)
  ⟨"CA:60623@RTC60623.199992984", "adc2804cb94298e839c5a63e266f52d78131ec47b90226be0b71a2ed4936228b"⟩
  [("CA:60623@RTC60623.199992984/0", p30458_2u0),
   ("CA:60623@RTC60623.199992984/1", "(1) Taxpayers newly registered with the board."),
   ("CA:60623@RTC60623.199992984/2", "(2) Board audit and compliance staff."),
   ("CA:60623@RTC60623.199992984/3", p30458_2u3),
   ("CA:60623@RTC60623.199992984/4", p30458_2u4),
   ("CA:60623@RTC60623.199992984/5", p30458_2u5),
   ("CA:60623@RTC60623.199992984/6", p30458_2u6),
   ("CA:60623@RTC60623.199992984/7", p30458_2u7),
   ("CA:60623@RTC60623.199992984/8", p30458_2u8)]

def ca_8262 := Procedure.bind "CA:8262" (Procedure.publicEducation)
  ⟨"CA:8262@RTC8262.19999293", "c9a66dd8ad7891b82db56f946311186e6bdee943e14e374914642909d51d21c1"⟩
  [("CA:8262@RTC8262.19999293/0", p30458_2u0),
   ("CA:8262@RTC8262.19999293/1", "(1) Taxpayers newly registered with the board."),
   ("CA:8262@RTC8262.19999293/2", "(2) Board audit and compliance staff."),
   ("CA:8262@RTC8262.19999293/3", p30458_2u3),
   ("CA:8262@RTC8262.19999293/4", p30458_2u4),
   ("CA:8262@RTC8262.19999293/5", p30458_2u5),
   ("CA:8262@RTC8262.19999293/6", p30458_2u6),
   ("CA:8262@RTC8262.19999293/7", p30458_2u7),
   ("CA:8262@RTC8262.19999293/8", p30458_2u8)]

def ca_9262 := Procedure.bind "CA:9262" (Procedure.publicEducation)
  ⟨"CA:9262@RTC9262.19999298", "8dfe96c0d0cff68a4c1eaad70709fe15de4da292f24e6c94a8c352216aee7d96"⟩
  [("CA:9262@RTC9262.19999298/0", p30458_2u0),
   ("CA:9262@RTC9262.19999298/1", "(1) Taxpayers newly registered with the board."),
   ("CA:9262@RTC9262.19999298/2", "(2) Board audit and compliance staff."),
   ("CA:9262@RTC9262.19999298/3", p30458_2u3),
   ("CA:9262@RTC9262.19999298/4", p30458_2u4),
   ("CA:9262@RTC9262.19999298/5", p30458_2u5),
   ("CA:9262@RTC9262.19999298/6", p30458_2u6),
   ("CA:9262@RTC9262.19999298/7", p30458_2u7),
   ("CA:9262@RTC9262.19999298/8", p30458_2u8)]

private def p40083u0 := "The amount of the determination, exclusive of penalties, shall bear interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the last day of the month following the quarterly period for which the amount or any portion thereof should have been returned until the date of payment."
def ca_40083 := Procedure.bind "CA:40083" (Procedure.quarterlyArrears)
  ⟨"CA:40083@RTC40083.1984102046", "97abc635af8ebaf537ff4d23ba56a465fff9b61cc54da8693132ee0fd9177af6"⟩
  [("CA:40083@RTC40083.1984102046/0", p40083u0)]

def ca_6482 := Procedure.bind "CA:6482" (Procedure.quarterlyArrears)
  ⟨"CA:6482@RTC6482.198410203", "47c6a7c8a9ad9da1f3eda8b8a381e0be30a916326857365c89d5f2b2ef69bd91"⟩
  [("CA:6482@RTC6482.198410203/0", p40083u0)]

def ca_6513 := Procedure.bind "CA:6513" (Procedure.quarterlyArrears)
  ⟨"CA:6513@RTC6513.198410204", "5f8bcaa8c292cef2893e8f3a3f1f958b170f9bafaaa91c344c0ededc08f3c7ae"⟩
  [("CA:6513@RTC6513.198410204/0", p40083u0)]

def ca_38433 := Procedure.bind "CA:38433" (Procedure.quickPetition "38501")
  ⟨"CA:38433@RTC38433.1976176", "4e399aa4381ed5252b3c1d48065a72ec2ebfb99f16755f6821a6d970e546aebe"⟩
  [("CA:38433@RTC38433.1976176/0", "The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. He shall, however, file the petition for redetermination with the board within 10 days after the service upon him of notice of the determination. The person shall also within the 10-day period deposit with the board such security as it may deem necessary to insure compliance with this part. The security may be sold by the board in the manner prescribed by Section 38501.")]

def ca_6538 := Procedure.bind "CA:6538" (Procedure.quickPetition "6701")
  ⟨"CA:6538@RTC6538.194136", "6d07bf36d3182bdae29fd64dd3ff08b2968ab696bffc00895ffd1387c6ff0b23"⟩
  [("CA:6538@RTC6538.194136/0", "The person against whom a jeopardy determination is made may petition for the redetermination thereof pursuant to Article 5 of this chapter. He shall, however, file the petition for redetermination with the board within 10 days after the service upon him of notice of the determination. The person shall also within the 10-day period deposit with the board such security as it may deem necessary to insure compliance with this part. The security may be sold by the board in the manner prescribed by Section 6701.")]

private def p30458_5u0 := "(a) The total amount of revenue collected or assessed pursuant to this part shall not be used for any of the following:"
private def p30458_5u2 := "(2) To impose or suggest production quotas or goals, other than quotas or goals with respect to accounts receivable."
private def p30458_5u3 := "(b) The board shall certify in its annual report submitted pursuant to Section 15616 of the Government Code that revenue collected or assessed is not used in a manner prohibited by subdivision (a)."
private def p30458_5u4 := "(c) Nothing in this section shall prohibit the setting of goals and the evaluation of performance with respect to productivity and the efficient use of time."
def ca_30458_5 := Procedure.bind "CA:30458.5" (Procedure.quota)
  ⟨"CA:30458.5@RTC30458.5.19924386", "feaee7b97d7fc8aafab6c0b64e136685c1a634d018388d78fce4c08ca36386f2"⟩
  [("CA:30458.5@RTC30458.5.19924386/0", p30458_5u0),
   ("CA:30458.5@RTC30458.5.19924386/1", "(1) To evaluate individual officers or employees."),
   ("CA:30458.5@RTC30458.5.19924386/2", p30458_5u2),
   ("CA:30458.5@RTC30458.5.19924386/3", p30458_5u3),
   ("CA:30458.5@RTC30458.5.19924386/4", p30458_5u4)]

def ca_32465 := Procedure.bind "CA:32465" (Procedure.quota)
  ⟨"CA:32465@RTC32465.19924388", "f5ccec6fb58d42c7820969810ca91bd48a3b54a652684b974c55c2f535f40dc0"⟩
  [("CA:32465@RTC32465.19924388/0", p30458_5u0),
   ("CA:32465@RTC32465.19924388/1", "(1) To evaluate individual officers or employees."),
   ("CA:32465@RTC32465.19924388/2", p30458_5u2),
   ("CA:32465@RTC32465.19924388/3", p30458_5u3),
   ("CA:32465@RTC32465.19924388/4", p30458_5u4)]

def ca_40205 := Procedure.bind "CA:40205" (Procedure.quota)
  ⟨"CA:40205@RTC40205.19924389", "441ad5bf5681efbd25517cfa05540a694c10fb6d511a7796c261ac59447f4eb8"⟩
  [("CA:40205@RTC40205.19924389/0", p30458_5u0),
   ("CA:40205@RTC40205.19924389/1", "(1) To evaluate individual officers or employees."),
   ("CA:40205@RTC40205.19924389/2", p30458_5u2),
   ("CA:40205@RTC40205.19924389/3", p30458_5u3),
   ("CA:40205@RTC40205.19924389/4", p30458_5u4)]

def ca_43516 := Procedure.bind "CA:43516" (Procedure.quota)
  ⟨"CA:43516@RTC43516.199243812", "2c68c66d1f6d797df90404bd082a7fe70d580333c6becd3969f8d468063fe63e"⟩
  [("CA:43516@RTC43516.199243812/0", p30458_5u0),
   ("CA:43516@RTC43516.199243812/1", "(1) To evaluate individual officers or employees."),
   ("CA:43516@RTC43516.199243812/2", p30458_5u2),
   ("CA:43516@RTC43516.199243812/3", p30458_5u3),
   ("CA:43516@RTC43516.199243812/4", p30458_5u4)]

def ca_45861 := Procedure.bind "CA:45861" (Procedure.quota)
  ⟨"CA:45861@RTC45861.199243814", "dadf89b73b339391f1769402a4904c1d56440a47634eac761ad7a4694636c3f6"⟩
  [("CA:45861@RTC45861.199243814/0", p30458_5u0),
   ("CA:45861@RTC45861.199243814/1", "(1) To evaluate individual officers or employees."),
   ("CA:45861@RTC45861.199243814/2", p30458_5u2),
   ("CA:45861@RTC45861.199243814/3", p30458_5u3),
   ("CA:45861@RTC45861.199243814/4", p30458_5u4)]

def ca_50156_5 := Procedure.bind "CA:50156.5" (Procedure.quota)
  ⟨"CA:50156.5@RTC50156.5.199243816", "dd46f27b81fbfb11801ece9e1567fab5e1a362e12596819bc01f569529cbcc15"⟩
  [("CA:50156.5@RTC50156.5.199243816/0", p30458_5u0),
   ("CA:50156.5@RTC50156.5.199243816/1", "(1) To evaluate individual officers or employees."),
   ("CA:50156.5@RTC50156.5.199243816/2", p30458_5u2),
   ("CA:50156.5@RTC50156.5.199243816/3", p30458_5u3),
   ("CA:50156.5@RTC50156.5.199243816/4", p30458_5u4)]

def ca_60626 := Procedure.bind "CA:60626" (Procedure.quota)
  ⟨"CA:60626@RTC60626.199491217", "461f010578f8b5fade8be1a6da4b3c0716c53981c2f6afd57f63a38e5ce95fbc"⟩
  [("CA:60626@RTC60626.199491217/0", p30458_5u0),
   ("CA:60626@RTC60626.199491217/1", "(1) To evaluate individual officers or employees."),
   ("CA:60626@RTC60626.199491217/2", p30458_5u2),
   ("CA:60626@RTC60626.199491217/3", p30458_5u3),
   ("CA:60626@RTC60626.199491217/4", p30458_5u4)]

def ca_8265 := Procedure.bind "CA:8265" (Procedure.quota)
  ⟨"CA:8265@RTC8265.19924382", "cbbb2cae2e6ad595aeddf561246fe7a6b938598f2e2ec15d2818031cfc84b904"⟩
  [("CA:8265@RTC8265.19924382/0", p30458_5u0),
   ("CA:8265@RTC8265.19924382/1", "(1) To evaluate individual officers or employees."),
   ("CA:8265@RTC8265.19924382/2", p30458_5u2),
   ("CA:8265@RTC8265.19924382/3", p30458_5u3),
   ("CA:8265@RTC8265.19924382/4", p30458_5u4)]

def ca_9265 := Procedure.bind "CA:9265" (Procedure.quota)
  ⟨"CA:9265@RTC9265.19924384", "9548d77cdf4c7cb93204e69e845f50212d7b77040bee35c9e207c3ff119a56bd"⟩
  [("CA:9265@RTC9265.19924384/0", p30458_5u0),
   ("CA:9265@RTC9265.19924384/1", "(1) To evaluate individual officers or employees."),
   ("CA:9265@RTC9265.19924384/2", p30458_5u2),
   ("CA:9265@RTC9265.19924384/3", p30458_5u3),
   ("CA:9265@RTC9265.19924384/4", p30458_5u4)]

def ca_6961 := Procedure.bind "CA:6961" (Procedure.recoverSales)
  ⟨"CA:6961@RTC6961.19949038", "a052e3e19b873938fbc61127040a23a6a6e42e4100d2b965fcacec07118e0031"⟩
  [("CA:6961@RTC6961.19949038/0", "(a) The Controller may recover any refund or part thereof that is erroneously made and any credit or part thereof that is erroneously allowed in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California."),
   ("CA:6961@RTC6961.19949038/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made and any credit or part thereof that is erroneously allowed. In recovering any erroneous refunds or credits, the board, in its discretion, may issue a deficiency determination in accordance with Article 2 (commencing with Section 6481) or Article 4 (commencing with Section 6536) of Chapter 5. Except in the case of fraud, the determination shall be made within three years from the last day of the month following the quarterly period in which the board made its certification to the Controller that the amount collected was in excess of the amount legally due.")]

private def p32431u0 := "(a) The Controller may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California."
def ca_32431 := Procedure.bind "CA:32431" (Procedure.recovery true ["32271", "32311"])
  ⟨"CA:32431@RTC32431.199860928", "262d022c542dfaec9826a6382c8ea3ef0bc989055da964bf3fbdfe84ebada79f"⟩
  [("CA:32431@RTC32431.199860928/0", p32431u0),
   ("CA:32431@RTC32431.199860928/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 32271) or Article 5 (commencing with Section 32311) of Chapter 6. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

def ca_43481 := Procedure.bind "CA:43481" (Procedure.recovery true ["43201", "43350"])
  ⟨"CA:43481@RTC43481.199860936", "7817709d154f094f978f865aafeae1e0a743d35fd179caab9033905d791dcdb6"⟩
  [("CA:43481@RTC43481.199860936/0", p32431u0),
   ("CA:43481@RTC43481.199860936/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 43201) or Article 5 (commencing with Section 43350) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

def ca_45751 := Procedure.bind "CA:45751" (Procedure.recovery true ["45201", "45351"])
  ⟨"CA:45751@RTC45751.199860940", "db6e49d891f8a67658c3ba7623c93b2530c89c8e2d226ba233a201098137b152"⟩
  [("CA:45751@RTC45751.199860940/0", p32431u0),
   ("CA:45751@RTC45751.199860940/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 45201) or Article 4 (commencing with Section 45351) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

def ca_46541 := Procedure.bind "CA:46541" (Procedure.recovery true ["46201", "46301"])
  ⟨"CA:46541@RTC46541.199860944", "f0a4d5dc445890cf33f7f625d72eae0efbcb734e9d7b2790986d45f5f41ea23e"⟩
  [("CA:46541@RTC46541.199860944/0", p32431u0),
   ("CA:46541@RTC46541.199860944/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 46201) or Article 4 (commencing with Section 46301) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

def ca_50150 := Procedure.bind "CA:50150" (Procedure.recovery true ["50113", "50120.1"])
  ⟨"CA:50150@RTC50150.199860948", "88549b65d74e0908cf460815309cf2a52765c13be6798c5022a51d95198d628b"⟩
  [("CA:50150@RTC50150.199860948/0", p32431u0),
   ("CA:50150@RTC50150.199860948/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 50113) or Article 4 (commencing with Section 50120.1) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

def ca_55261 := Procedure.bind "CA:55261" (Procedure.recovery true ["55061", "55101"])
  ⟨"CA:55261@RTC55261.199860952", "743c9bd2ae6b89beca7698187ded8dd391d86906f6989390082090cf38c5ea73"⟩
  [("CA:55261@RTC55261.199860952/0", p32431u0),
   ("CA:55261@RTC55261.199860952/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 55061) or Article 4 (commencing with Section 55101) of Chapter 3. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

private def p60561u0 := "(a) The board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed, in an action brought in a court of competent jurisdiction in the County of Sacramento in the name of the people of the State of California."
def ca_60561 := Procedure.bind "CA:60561" (Procedure.recovery false ["60310", "60330"])
  ⟨"CA:60561@RTC60561.199860957", "67b314eb51238e616ff918acac20fb9f7c25a0af88f12fc6ee8bd5b9f1d52d92"⟩
  [("CA:60561@RTC60561.199860957/0", p60561u0),
   ("CA:60561@RTC60561.199860957/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 3 (commencing with Section 60310) or Article 4 (commencing with Section 60330) of Chapter 6. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

def ca_8171 := Procedure.bind "CA:8171" (Procedure.recovery true ["7670", "7698"])
  ⟨"CA:8171@RTC8171.199860914", "ed35dc939dac87dbb47c8ba3bf8ef698685d7c91b1d5b1752eba66d094774ad2"⟩
  [("CA:8171@RTC8171.199860914/0", p32431u0),
   ("CA:8171@RTC8171.199860914/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2.5 (commencing with Section 7670) or Article 3 (commencing with Section 7698) of Chapter 5. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

def ca_9181 := Procedure.bind "CA:9181" (Procedure.recovery false ["8776", "8826"])
  ⟨"CA:9181@RTC9181.199860919", "503151209a7588f794dddb9c6ad8e65b2434ad60a31fa351e8b74f508831baf4"⟩
  [("CA:9181@RTC9181.199860919/0", p60561u0),
   ("CA:9181@RTC9181.199860919/1", "(b) As an alternative to subdivision (a), the board may recover any refund or part thereof that is erroneously made, and any credit or part thereof that is erroneously allowed. In recovering any erroneous refund or credit, the board may, in its discretion, issue a deficiency determination in accordance with Article 2 (commencing with Section 8776) or Article 4 (commencing with Section 8826) of Chapter 4. Except in the case of fraud, the deficiency determination shall be made by the board within three years from the date of the Controller’s warrant or date of credit.")]

def ca_30261 := Procedure.bind "CA:30261" (Procedure.redetermine false false)
  ⟨"CA:30261@RTC30261.1982454169", "8ec76557ded2d8479c3b2628107c0590a3b01dfd9fb58dd55f2b5a529b43e8a3"⟩
  [("CA:30261@RTC30261.1982454169/0", "Any person against whom a determination is made under Article 2 (commencing with Section 30201) or 3 (commencing with Section 30221) may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.")]

def ca_32301 := Procedure.bind "CA:32301" (Procedure.redetermine true false)
  ⟨"CA:32301@RTC32301.1982454174", "1a710f24e515c321e6a854a7f47608888676fafb7022b9abd9c8f340545a79a9"⟩
  [("CA:32301@RTC32301.1982454174/0", "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 32271) or 3 (commencing with Section 32291) or any person directly interested may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof.")]

def ca_38441 := Procedure.bind "CA:38441" (Procedure.redetermine true false)
  ⟨"CA:38441@RTC38441.1976176", "c5fb4f23dd51c6b01cd74f1cd61a4f324e8a5167d9a52e4cc2b2f6d5eb67eb4c"⟩
  [("CA:38441@RTC38441.1976176/0", "Any person against whom a determination is made under Articles 2 or 3 of this chapter or any person directly interested may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the detemination becomes final at the expiration of the period.")]

def ca_40091 := Procedure.bind "CA:40091" (Procedure.redetermine false false)
  ⟨"CA:40091@RTC40091.1974991", "35dd863ab05008d61768f3f8cfc832c51211ad2d0856e059135edaf1d556be73"⟩
  [("CA:40091@RTC40091.1974991/0", "Any person against whom a determination is made under Article 3 (commencing with Section 40071) or 4 (commencing with Section 40081) of this chapter may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.")]

def ca_41085 := Procedure.bind "CA:41085" (Procedure.redetermine false false)
  ⟨"CA:41085@RTC41085.1976443", "ab589de9bcc53abb1fc009d90065b92dfe567e467a1f51058bd60a36f82ebcea"⟩
  [("CA:41085@RTC41085.1976443/0", "Any person against whom a determination is made under Article 3 or 4 of this chapter may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.")]

def ca_43301 := Procedure.bind "CA:43301" (Procedure.redetermine true true)
  ⟨"CA:43301@RTC43301.1984170712", "1896926f525690190960e074ffa7731d345dfc9a9c32081da9d08f827d21e524"⟩
  [("CA:43301@RTC43301.1984170712/0", "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 43201), or any person directly interested, may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof."),
   ("CA:43301@RTC43301.1984170712/1", "No petition for redetermination of taxes determined under this part shall be accepted or considered by the board if the petition is founded upon the grounds that the director has improperly or erroneously determined that any substance is a hazardous or extremely hazardous waste. Any appeal of a determination that a substance is a hazardous or extremely hazardous waste shall be made to the director.")]

def ca_45301 := Procedure.bind "CA:45301" (Procedure.redetermine true false)
  ⟨"CA:45301@RTC45301.198713196", "fffeab0d2d6d3dc5b0c68a03b3492f03e8560e7b2c13b9638b82924aa1c98800"⟩
  [("CA:45301@RTC45301.198713196/0", "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 45201), or any person directly interested, may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof.")]

def ca_46351 := Procedure.bind "CA:46351" (Procedure.redetermine true false)
  ⟨"CA:46351@RTC46351.19913006", "c4516023eaac11d52889ea06afade3233273687f638b5e8ca2c6aaaccaa2b32e"⟩
  [("CA:46351@RTC46351.19913006/0", "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 46201) or Article 3 (commencing with Section 46251), or any person directly interested, may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration thereof.")]

def ca_50114 := Procedure.bind "CA:50114" (Procedure.redetermine true false)
  ⟨"CA:50114@RTC50114.1990136654", "f9ec27c673996ff297779af8ede5466948a355fef87e2448708cd4fc7aac7d0a"⟩
  [("CA:50114@RTC50114.1990136654/0", "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 50113), or any person directly interested, may petition for a redetermination thereof within 30 days after service of a notice of determination on that person. If a petition for redetermination is not filed within the 30-day period, the amount determined to be due becomes final at the expiration of that time period.")]

def ca_55081 := Procedure.bind "CA:55081" (Procedure.redetermine true false)
  ⟨"CA:55081@RTC55081.19924071", "1f5fd09320a68a0091f5d5c1ae8b33116b65401dac1a306ed0c5c3565cba064a"⟩
  [("CA:55081@RTC55081.19924071/0", "Any person from whom an amount is determined to be due under Article 2 (commencing with Section 55061), or any person directly interested, may petition for a redetermination thereof within 30 days after service upon him or her of notice of the determination. If a petition for redetermination is not filed within the 30–day period, the amount determined to be due becomes final at the expiration thereof.")]

def ca_60350 := Procedure.bind "CA:60350" (Procedure.redetermine false false)
  ⟨"CA:60350@RTC60350.199491217", "5e8772c9b32c492ffc031c7822b20ba8ded7d59b6b80e376e9274404890aa69a"⟩
  [("CA:60350@RTC60350.199491217/0", "Any person against whom a determination is made by the board under Article 2 (commencing with Section 60301) and Article 3 (commencing with Section 60310) may petition for a redetermination within 30 days after the date the notice thereof is given to him or her. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.")]

def ca_6561 := Procedure.bind "CA:6561" (Procedure.redetermine true false)
  ⟨"CA:6561@RTC6561.1982454149", "e93907431ade4048172c20a3ae49f962ccfce65171b6e9c37e88b2da3bfa0607"⟩
  [("CA:6561@RTC6561.1982454149/0", "Any person against whom a determination is made under Article 2 (commencing with Section 6481) or 3 (commencing with Section 6511) or any person directly interested may petition for a redetermination within 30 days after service upon the person of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of that period.")]

def ca_7710 := Procedure.bind "CA:7710" (Procedure.redetermine false false)
  ⟨"CA:7710@RTC7710.2000105312", "095e0fb0151939bd85d67d94eeb2d281bed9eb510ef87632713e2fcee472bc91"⟩
  [("CA:7710@RTC7710.2000105312/0", "Any supplier against whom a determination is made by the board under Article 3 (commencing with Section 7660) and Article 4 (commencing with Section 7670) may petition for a redetermination within 30 days after the date the notice thereof is given to him. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.")]

def ca_8851 := Procedure.bind "CA:8851" (Procedure.redetermine false false)
  ⟨"CA:8851@RTC8851.1984193115", "fabe6429347b2a1fded5e3819ea1ed2cd914c2002bea8a4374cdb4efb05a97b8"⟩
  [("CA:8851@RTC8851.1984193115/0", "Any user against whom a determination is made under Article 2 (commencing with Section 8776) or 3 (commencing with Section 8801) may petition for a redetermination within 30 days after service upon the user of notice thereof. If a petition for redetermination is not filed within the 30-day period, the determination becomes final at the expiration of the period.")]

private def p30366u2 := "(a) In the case of a refund, to the 25th day of the calendar month following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier."
private def p30366u3 := "(b) In the case of a credit, to the same date as that to which interest is computed on the tax or amount against which the credit is applied."
def ca_30366 := Procedure.bind "CA:30366" (Procedure.refundAccrual 26 25)
  ⟨"CA:30366@RTC30366.19976209", "50645879993076fe411eed39df034d763d013c8958a8b2cd1287ef3cbf40b6a2"⟩
  [("CA:30366@RTC30366.19976209/0", "Interest shall be computed, allowed, and paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the 26th day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited."),
   ("CA:30366@RTC30366.19976209/1", "The interest shall be paid as follows:"),
   ("CA:30366@RTC30366.19976209/2", p30366u2),
   ("CA:30366@RTC30366.19976209/3", p30366u3)]

def ca_32405 := Procedure.bind "CA:32405" (Procedure.refundAccrual 16 15)
  ⟨"CA:32405@RTC32405.199762011", "26b428d5fc686573cb3d582c5fc62f3b5079d4b274de45257748965c713eb2e8"⟩
  [("CA:32405@RTC32405.199762011/0", "Interest shall be computed, allowed, and paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the 16th day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited."),
   ("CA:32405@RTC32405.199762011/1", "The interest shall be paid as follows:"),
   ("CA:32405@RTC32405.199762011/2", "(a) In the case of a refund, to the 15th day of the calendar month following the date upon which the claimant, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is earlier."),
   ("CA:32405@RTC32405.199762011/3", p30366u3)]

private def p46506u0 := "Interest shall be computed, allowed, and paid upon any overpayment of any amount of fee at the modified adjusted rate per month established pursuant to Section 6591.5, from the 26th day of the calendar month following the period during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the claimant with respect to the amount being refunded or credited."
private def p46506u3 := "(b) In the case of a credit, to the same date as that to which interest is computed on the fee or amount against which the credit is applied."
def ca_46506 := Procedure.bind "CA:46506" (Procedure.refundAccrual 26 25)
  ⟨"CA:46506@RTC46506.199762015", "fbf14c2f35b2da2cdc21306b280c875abff2405e8d3510c7ab1cc32300a5506b"⟩
  [("CA:46506@RTC46506.199762015/0", p46506u0),
   ("CA:46506@RTC46506.199762015/1", "The interest shall be paid as follows:"),
   ("CA:46506@RTC46506.199762015/2", p30366u2),
   ("CA:46506@RTC46506.199762015/3", p46506u3)]

def ca_50142_1 := Procedure.bind "CA:50142.1" (Procedure.refundAccrual 26 25)
  ⟨"CA:50142.1@RTC50142.1.199762017", "ad167b3ce6c5bedcb25d7ca4429c26cf328ebaba445d6f8beab42e911013e2aa"⟩
  [("CA:50142.1@RTC50142.1.199762017/0", p46506u0),
   ("CA:50142.1@RTC50142.1.199762017/1", "The interest shall be paid as follows:"),
   ("CA:50142.1@RTC50142.1.199762017/2", p30366u2),
   ("CA:50142.1@RTC50142.1.199762017/3", p46506u3)]

def ca_6907 := Procedure.bind "CA:6907" (Procedure.refundAccrual 1 31)
  ⟨"CA:6907@RTC6907.19912367.4", "c01befdf3db7b4fa200737d853537f7fcb3cd3c1742e317c4d516791c547b21a"⟩
  [("CA:6907@RTC6907.19912367.4/0", "Interest shall be paid upon any overpayment of any amount of tax at the modified adjusted rate per month established pursuant to Section 6591.5, from the first day of the calendar month following the month during which the overpayment was made. In addition, a refund or credit shall be made of any interest imposed upon the person making the overpayment with respect to the amount being refunded or credited."),
   ("CA:6907@RTC6907.19912367.4/1", "The interest shall be paid:"),
   ("CA:6907@RTC6907.19912367.4/2", "(a) In the case of a refund, to the last day of the calendar month following the date upon which the person making the overpayment, if he or she has not already filed a claim, is notified by the board that a claim may be filed or the date upon which the claim is approved by the board, whichever date is the earlier."),
   ("CA:6907@RTC6907.19912367.4/3", p30366u3)]

def ca_30384 := Procedure.bind "CA:30384" (Procedure.refundGrace "30381" 20000101)
  ⟨"CA:30384@RTC30384.202449943", "677a15c5121ab53ec1f40cdba7a5e3e013cdbca71514048fd764d19789ac8e68"⟩
  [("CA:30384@RTC30384.202449943/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 30381, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:30384@RTC30384.202449943/1", "(b) This section shall be operative for any action for recovery under Section 30381 on or after January 1, 2000.")]

def ca_32432_5 := Procedure.bind "CA:32432.5" (Procedure.refundGrace "32431" 20000101)
  ⟨"CA:32432.5@RTC32432.5.202449953", "de23fb39f349629c4973e60f3216861e21fb7adf4280bbf262d60fa2b99e8f1b"⟩
  [("CA:32432.5@RTC32432.5.202449953/0", "(a) Notwithstanding any other provision of this part, if the board finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 32431, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the board serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:32432.5@RTC32432.5.202449953/1", "(b) This section shall be operative for any action for recovery under Section 32431 on or after January 1, 2000.")]

def ca_38624 := Procedure.bind "CA:38624" (Procedure.refundGrace "38621" 20000101)
  ⟨"CA:38624@RTC38624.202449963", "096e8864b9563b633ca416a37645e80b58c74bb0614216622e46c87c78034f77"⟩
  [("CA:38624@RTC38624.202449963/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 38621, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:38624@RTC38624.202449963/1", "(b) This section shall be operative for any action for recovery under Section 38621 on or after January 1, 2000.")]

def ca_43484 := Procedure.bind "CA:43484" (Procedure.refundGrace "43481" 20000101)
  ⟨"CA:43484@RTC43484.202449986", "4d1efc587d586f71e07065a2c2f6ff8ee6c18b1ab7e692bc5b6663b26a9060e2"⟩
  [("CA:43484@RTC43484.202449986/0", "(a) Notwithstanding any other provision of this part, if the California Department of Tax and Fee Administration finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 43481, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the California Department of Tax and Fee Administration serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:43484@RTC43484.202449986/1", "(b) This section shall be operative for any action for recovery under Section 43481 on or after January 1, 2000.")]

def ca_45752 := Procedure.bind "CA:45752" (Procedure.refundGrace "45751" 20000101)
  ⟨"CA:45752@RTC45752.202449994", "69643ac8c403659eeca0986553226667985c13d89a1e6108b18fc366f695fc8a"⟩
  [("CA:45752@RTC45752.202449994/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of fee nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 45751, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:45752@RTC45752.202449994/1", "(b) This section shall be operative for any action for recovery under Section 45751 on or after January 1, 2000.")]

def ca_46544 := Procedure.bind "CA:46544" (Procedure.refundGrace "46541" 20000101)
  ⟨"CA:46544@RTC46544.2024499103", "a62c9d2b852d4c55af7dd5405fceafdc92dc3b955c0fb4cd5e88d36cd1de9fd7"⟩
  [("CA:46544@RTC46544.2024499103/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of fees nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 46541, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:46544@RTC46544.2024499103/1", "(b) This section shall be operative for any action for recovery under Section 46541 on or after January 1, 2000.")]

def ca_50150_5 := Procedure.bind "CA:50150.5" (Procedure.refundGrace "50150" 20000101)
  ⟨"CA:50150.5@RTC50150.5.2024499110", "55f465afe254272187f4f39fd1f1866feb60a59c5c882d6937f621afac7dce19"⟩
  [("CA:50150.5@RTC50150.5.2024499110/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of fees nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 50150, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:50150.5@RTC50150.5.2024499110/1", "(b) This section shall be operative for any action for recovery under Section 50150 on or after January 1, 2000.")]

def ca_55262_5 := Procedure.bind "CA:55262.5" (Procedure.refundGrace "55261" 20000101)
  ⟨"CA:55262.5@RTC55262.5.2024499117", "86b5e362821447a03bf9c86eefece04edf4bd55f11bdf0afeebeccd8e1fec746"⟩
  [("CA:55262.5@RTC55262.5.2024499117/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of fees nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 55261, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:55262.5@RTC55262.5.2024499117/1", "(b) This section shall be operative for any action for recovery under Section 55261 on or after January 1, 2000.")]

def ca_60564 := Procedure.bind "CA:60564" (Procedure.refundGrace "60561" 20000101)
  ⟨"CA:60564@RTC60564.2024499124", "4f03178f9576aaa35f25198d0e60df4520f901284edd6079d48c2f98f18845b3"⟩
  [("CA:60564@RTC60564.2024499124/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 60561, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:60564@RTC60564.2024499124/1", "(b) This section shall be operative for any action for recovery under Section 60561 on or after January 1, 2000.")]

def ca_6964 := Procedure.bind "CA:6964" (Procedure.refundGrace "6961" 19990701)
  ⟨"CA:6964@RTC6964.202449916", "2fe23f4c651306d53d5ac82b93734cf99a4691bc66167b25471a4d8bd77ffccf"⟩
  [("CA:6964@RTC6964.202449916/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 6961, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:6964@RTC6964.202449916/1", "(b) This section is operative for any action for recovery under Section 6961 on or after July 1, 1999.")]

def ca_8174 := Procedure.bind "CA:8174" (Procedure.refundGrace "8171" 20000101)
  ⟨"CA:8174@RTC8174.202449921", "53e3595ae6e9c158bf93607e0ce6aafc199b55346ea132999381bb85915fd0f5"⟩
  [("CA:8174@RTC8174.202449921/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 8171, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:8174@RTC8174.202449921/1", "(b) This section shall be operative for any action for recovery under Section 8171 on or after January 1, 2000.")]

def ca_9184 := Procedure.bind "CA:9184" (Procedure.refundGrace "9181" 20000101)
  ⟨"CA:9184@RTC9184.202449931", "8077a98a3f277475aec194abfcea11e752cbf3cc55d9217d8f52c44aee332376"⟩
  [("CA:9184@RTC9184.202449931/0", "(a) Notwithstanding any other provision of this part, if the department finds that neither the person liable for payment of tax nor any party related to that person has in any way caused an erroneous refund for which an action for recovery is provided under Section 9181, no interest shall be imposed on the amount of that erroneous refund until 30 days after the date on which the department serves a notice of determination for repayment of the erroneous refund to the person. The act of filing a claim for refund shall not be considered as causing the erroneous refund."),
   ("CA:9184@RTC9184.202449931/1", "(b) This section shall be operative for any action for recovery under Section 9181 on or after January 1, 2000.")]

private def p11651u0 := "The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part. The board may prescribe the extent to which any ruling or regulation shall be applied without retroactive effect."
def ca_11651 := Procedure.bind "CA:11651" (Procedure.regulations true)
  ⟨"CA:11651@RTC11651.194141", "a87263f65d02f9b094d4bc986274824790ec809385657e06f87bb8d92fb35f0f"⟩
  [("CA:11651@RTC11651.194141/0", p11651u0)]

def ca_30451 := Procedure.bind "CA:30451" (Procedure.regulations true)
  ⟨"CA:30451@RTC30451.19591040", "df1682abacf11f4f92534f235ee4c195133111c9de51d8dedc55b76a554c19cc"⟩
  [("CA:30451@RTC30451.19591040/0", p11651u0)]

private def p32451u0 := "The board shall enforce the provisions of this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part."
def ca_32451 := Procedure.bind "CA:32451" (Procedure.regulations false)
  ⟨"CA:32451@RTC32451.19551842", "7cc6d7fa1298ff82c534b92ff4774205cbc48ddab590b36bfa63e1abcc7a54fe"⟩
  [("CA:32451@RTC32451.19551842/0", p32451u0)]

def ca_40171 := Procedure.bind "CA:40171" (Procedure.regulations true)
  ⟨"CA:40171@RTC40171.1974991", "3379765dac2e13364b2caef7fd3ebdb5fd45550a0efe588af03c6a479f2d8208"⟩
  [("CA:40171@RTC40171.1974991/0", p11651u0)]

def ca_43501 := Procedure.bind "CA:43501" (Procedure.regulations false)
  ⟨"CA:43501@RTC43501.19817563", "bfa216c82ff2271af5cf1d79d350fa7d5e8e2f51d349f358997382ff1aac223e"⟩
  [("CA:43501@RTC43501.19817563/0", p32451u0)]

private def p45851u0 := "The board shall enforce this part and may prescribe, adopt, and enforce rules and regulations relating to the administration and enforcement of this part."
def ca_45851 := Procedure.bind "CA:45851" (Procedure.regulations false)
  ⟨"CA:45851@RTC45851.198713196", "93f983d6173d4b4c4272d5e9d65f1a2089a4b9be4b3b9fbbb6302a1dde92c1c3"⟩
  [("CA:45851@RTC45851.198713196/0", p45851u0)]

def ca_46601 := Procedure.bind "CA:46601" (Procedure.regulations false)
  ⟨"CA:46601@RTC46601.19913006", "7d951db15307ecd088d7f65d465990794fa82f1320f30c46c16db904458055f5"⟩
  [("CA:46601@RTC46601.19913006/0", p45851u0)]

def ca_55301 := Procedure.bind "CA:55301" (Procedure.regulations false)
  ⟨"CA:55301@RTC55301.19924071", "fc15b8932f0e7c7d6e7c26dcb2072ebc88522903f8fc93f941f755735cce9be6"⟩
  [("CA:55301@RTC55301.19924071/0", p45851u0)]

def ca_7051 := Procedure.bind "CA:7051" (Procedure.regulations true)
  ⟨"CA:7051@RTC7051.194136", "32c4c066f4e4c2015d63abce79c244a141c02c25c58c54f6ca5fefa6f3ccbdcd"⟩
  [("CA:7051@RTC7051.194136/0", p11651u0)]

def ca_9251 := Procedure.bind "CA:9251" (Procedure.regulations true)
  ⟨"CA:9251@RTC9251.194138", "2d4b8ce262fcfa1ea32c31d89fa01d07926bf4d0500ccf8c441b2c3fb455985a"⟩
  [("CA:9251@RTC9251.194138/0", p11651u0)]

def ca_6901_5 := Procedure.bind "CA:6901.5" (Procedure.reimbursement)
  ⟨"CA:6901.5@RTC6901.5.1987384", "648530c00d82a7bbd53f9540d9e1c679612217f5b3ff0eb80b2ee8391154f466"⟩
  [("CA:6901.5@RTC6901.5.1987384/0", "When an amount represented by a person to a customer as constituting reimbursement for taxes due under this part is computed upon an amount that is not taxable or is in excess of the taxable amount and is actually paid by the customer to the person, the amount so paid shall be returned by the person to the customer upon notification by the Board of Equalization or by the customer that such excess has been ascertained. In the event of his or her failure or refusal to do so, the amount so paid, if knowingly or mistakenly computed by the person upon an amount that is not taxable or is in excess of the taxable amount, shall be remitted by that person to this state. Notwithstanding subdivision (b) of Section 6904, those amounts remitted to the state shall be credited by the board on any amounts due and payable under this part on the same transaction from the person by whom it was paid to this state and the balance, if any, shall constitute an obligation due from the person to this state.")]

private def p11523u0 := "The certificate may be issued after the payment of all amounts due under this part, according to the records of the board as of the date of the certificate, or after the payment of the amounts is secured to the satisfaction of the board."
def ca_11523 := Procedure.bind "CA:11523" (Procedure.releaseCertificate)
  ⟨"CA:11523@RTC11523.198749820", "43156ffc5a07500f2d3565746205250502478ff5a64230110ec8d15f7483b0c4"⟩
  [("CA:11523@RTC11523.198749820/0", p11523u0)]

def ca_46453 := Procedure.bind "CA:46453" (Procedure.releaseCertificate)
  ⟨"CA:46453@RTC46453.19913006", "b377054bfa614179865ad022123575d66a734e36e7c2059ae4cdc93c251dc0f8"⟩
  [("CA:46453@RTC46453.19913006/0", p11523u0)]

def ca_60473 := Procedure.bind "CA:60473" (Procedure.releaseCertificate)
  ⟨"CA:60473@RTC60473.199491217", "327b9023a7f2406c0090ef225c55c4c123341908c98241232629a1799bf8db6f"⟩
  [("CA:60473@RTC60473.199491217/0", p11523u0)]

def ca_9023 := Procedure.bind "CA:9023" (Procedure.releaseCertificate)
  ⟨"CA:9023@RTC9023.1986136121", "c2159094144adb69a3d1c768635c2c79f1d403a190537fb4cabe457479e6ca5f"⟩
  [("CA:9023@RTC9023.1986136121/0", p11523u0)]

private def p11532u0 := "In all proceedings under this chapter the board may act on behalf of the people of the State of California."
def ca_11532 := Procedure.bind "CA:11532" (Procedure.representsState)
  ⟨"CA:11532@RTC11532.198749821", "1efb11d0f4287b3ad878b73e9dfb15ac156f2c8e29edb854ca891dc4779ace1c"⟩
  [("CA:11532@RTC11532.198749821/0", p11532u0)]

def ca_19252 := Procedure.bind "CA:19252" (Procedure.representsState)
  ⟨"CA:19252@RTC19252.19933126", "2cab6c30297e43e1f00abd72de159e02310f6fafcfb4ee4bc6a9be1f8973de30"⟩
  [("CA:19252@RTC19252.19933126/0", "In all proceedings under this chapter the Franchise Tax Board may act on behalf of the people of the State of California.")]

def ca_30352 := Procedure.bind "CA:30352" (Procedure.representsState)
  ⟨"CA:30352@RTC30352.19591040", "57c8d1bb0306a200260a3aa9167de16fd3323dc8b884f20fb5cb8b99b9412b89"⟩
  [("CA:30352@RTC30352.19591040/0", p11532u0)]

def ca_38573 := Procedure.bind "CA:38573" (Procedure.representsState)
  ⟨"CA:38573@RTC38573.198518619", "eb3a90ba55bd5eb3778c1096a8f9dd1c440396d21b5e099f9f2e06bc5830b715"⟩
  [("CA:38573@RTC38573.198518619/0", p11532u0)]

def ca_6828 := Procedure.bind "CA:6828" (Procedure.representsState)
  ⟨"CA:6828@RTC6828.194136", "37d15b03bba4993d5c60aa36af882657227a6ce1b19cff3490da0104758afffb"⟩
  [("CA:6828@RTC6828.194136/0", p11532u0)]

def ca_6563 := Procedure.bind "CA:6563" (Procedure.salesIncrease)
  ⟨"CA:6563@RTC6563.198417281", "f2e07565cab9dce72b3af81c2c625fc4967dae70a1896418583edd5d63264b75"⟩
  [("CA:6563@RTC6563.198417281/0", "(a) The board may decrease or increase the amount of the determination before it becomes final, but the amount may be increased only if a claim for the increase is asserted by the board at or before the hearing. Unless the penalty imposed by Section 6485 or Section 6514 applies to the amount of the determination as originally made or as increased, the claim for increase must be asserted during one of the following applicable periods:"),
   ("CA:6563@RTC6563.198417281/1", "(1) In the case of any taxpayer whose reported gross receipts and total sales price of property sold or purchased by him or her is less than ten million dollars ($10,000,000) in each calendar quarter of the period or periods to which the determination applies, within three years after the first deficiency determination or within three years after the time tax records requested by the board were made available, whichever is later."),
   ("CA:6563@RTC6563.198417281/2", "(2) In the case of any other taxpayer, within eight years after the first deficiency determination or within eight years after the time tax records requested by the board were made available, whichever is later."),
   ("CA:6563@RTC6563.198417281/3", "(b) If the taxpayer and the board mutually agree, the time limits specified in subdivision (a) may be waived."),
   ("CA:6563@RTC6563.198417281/4", "(c) The board shall specify the information on which it bases its increase.")]

private def p40176u1 := "(1) Discloses any information furnished to him or her for, or in connection with, the preparation of the return."
private def p40176u2 := "(2) Uses that information for any purpose other than to prepare, or assist in preparing, the return."
private def p40176u3 := "(b) Subdivision (a) shall not apply to disclosure of information if that disclosure is made pursuant to the person’s consent or pursuant to a subpoena, court order, or other compulsory legal process."
def ca_40176 := Procedure.bind "CA:40176" (Procedure.secrecy "40051")
  ⟨"CA:40176@RTC40176.2000105246", "a51fdde9386153c583093a4926c7fbfa0affe6f1c1bf5f50fac178d36ced4391"⟩
  [("CA:40176@RTC40176.2000105246/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 40051), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:40176@RTC40176.2000105246/1", p40176u1),
   ("CA:40176@RTC40176.2000105246/2", p40176u2),
   ("CA:40176@RTC40176.2000105246/3", p40176u3)]

def ca_41132 := Procedure.bind "CA:41132" (Procedure.secrecy "41050")
  ⟨"CA:41132@RTC41132.2000105254", "0c679209d1f6c8e87e580b1bb1104b73252d26ad2a2cae467835b36a00d91a1b"⟩
  [("CA:41132@RTC41132.2000105254/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 41050), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:41132@RTC41132.2000105254/1", p40176u1),
   ("CA:41132@RTC41132.2000105254/2", p40176u2),
   ("CA:41132@RTC41132.2000105254/3", p40176u3)]

def ca_43506 := Procedure.bind "CA:43506" (Procedure.secrecy "43151")
  ⟨"CA:43506@RTC43506.2000105262", "cfa3df352ef788430786889fe990254ba272b9b910e05b6d0a6cb47375754b86"⟩
  [("CA:43506@RTC43506.2000105262/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 43151), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:43506@RTC43506.2000105262/1", p40176u1),
   ("CA:43506@RTC43506.2000105262/2", p40176u2),
   ("CA:43506@RTC43506.2000105262/3", p40176u3)]

def ca_45855_5 := Procedure.bind "CA:45855.5" (Procedure.secrecy "45151")
  ⟨"CA:45855.5@RTC45855.5.2000105270", "e1722930e0ea12058a804f22e4c1693a35199ef98d77a9af47ac5d01fc591742"⟩
  [("CA:45855.5@RTC45855.5.2000105270/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 45151), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:45855.5@RTC45855.5.2000105270/1", p40176u1),
   ("CA:45855.5@RTC45855.5.2000105270/2", p40176u2),
   ("CA:45855.5@RTC45855.5.2000105270/3", p40176u3)]

def ca_46606 := Procedure.bind "CA:46606" (Procedure.secrecy "46151")
  ⟨"CA:46606@RTC46606.2000105278", "e752f9d3c180583b3f7c6e4cd3a77de53be590b34b21a9bde67f1d5083e9da7b"⟩
  [("CA:46606@RTC46606.2000105278/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 46151), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:46606@RTC46606.2000105278/1", p40176u1),
   ("CA:46606@RTC46606.2000105278/2", p40176u2),
   ("CA:46606@RTC46606.2000105278/3", p40176u3)]

def ca_50155_5 := Procedure.bind "CA:50155.5" (Procedure.secrecy "50109")
  ⟨"CA:50155.5@RTC50155.5.2000105286", "0c1a975fac21cdfad057853a540aa67706877a25fd8cc15523d8a684d0f00aca"⟩
  [("CA:50155.5@RTC50155.5.2000105286/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 3 (commencing with Section 50109), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:50155.5@RTC50155.5.2000105286/1", p40176u1),
   ("CA:50155.5@RTC50155.5.2000105286/2", p40176u2),
   ("CA:50155.5@RTC50155.5.2000105286/3", p40176u3)]

def ca_60609_5 := Procedure.bind "CA:60609.5" (Procedure.secrecy "60201")
  ⟨"CA:60609.5@RTC60609.5.20001052102", "78b6bddf7dccf6e47d38aae7a5783531a0c827c7e17d6666057ddb554ebfe4cd"⟩
  [("CA:60609.5@RTC60609.5.20001052102/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 6 (commencing with Section 60201), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:60609.5@RTC60609.5.20001052102/1", p40176u1),
   ("CA:60609.5@RTC60609.5.20001052102/2", p40176u2),
   ("CA:60609.5@RTC60609.5.20001052102/3", p40176u3)]

def ca_7056_6 := Procedure.bind "CA:7056.6" (Procedure.secrecy "6451")
  ⟨"CA:7056.6@RTC7056.6.200010525", "d4efb09461a3befba7ebd1dc20bb03196e70681313225c173cde2ac8cdbc22c7"⟩
  [("CA:7056.6@RTC7056.6.200010525/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 5 (commencing with Section 6451), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:7056.6@RTC7056.6.200010525/1", p40176u1),
   ("CA:7056.6@RTC7056.6.200010525/2", p40176u2),
   ("CA:7056.6@RTC7056.6.200010525/3", p40176u3)]

def ca_8257 := Procedure.bind "CA:8257" (Procedure.secrecy "7651")
  ⟨"CA:8257@RTC8257.2000105210", "31104c328cff222d79e2504f6d38096703c981bb189ceaea3c1a9b5bafe19d06"⟩
  [("CA:8257@RTC8257.2000105210/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 5 (commencing with Section 7651), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:8257@RTC8257.2000105210/1", p40176u1),
   ("CA:8257@RTC8257.2000105210/2", p40176u2),
   ("CA:8257@RTC8257.2000105210/3", p40176u3)]

def ca_9255_2 := Procedure.bind "CA:9255.2" (Procedure.secrecy "8751")
  ⟨"CA:9255.2@RTC9255.2.2000105218", "6453d53c8a0637fece432c8e199afe4f79576e82b311a968267de8fc043627a9"⟩
  [("CA:9255.2@RTC9255.2.2000105218/0", "(a) Except as otherwise provided by law, any person who is engaged in the business of preparing, or providing services in connection with the preparation of, returns under Chapter 4 (commencing with Section 8751), or any person who for compensation prepares any such return for any other person, and who knowingly or recklessly does either of the following, shall be guilty of a misdemeanor, and, upon conviction thereof, shall be fined not more than one thousand dollars ($1,000) or imprisoned no more than one year, or both, together with the costs of prosecution:"),
   ("CA:9255.2@RTC9255.2.2000105218/1", p40176u1),
   ("CA:9255.2@RTC9255.2.2000105218/2", p40176u2),
   ("CA:9255.2@RTC9255.2.2000105218/3", p40176u3)]

private def p30244u0 := "Any notice required by this article may be served in the manner prescribed for service of notice of a deficiency determination."
def ca_30244 := Procedure.bind "CA:30244" (Procedure.serviceMode false "deficiency")
  ⟨"CA:30244@RTC30244.202449940", "e82dece72612b52b1ccab1e5c01c89500fc30081fc4c0f19db0dc6d2aadb6fe5"⟩
  [("CA:30244@RTC30244.202449940/0", p30244u0)]

private def p30265u0 := "Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."
def ca_30265 := Procedure.bind "CA:30265" (Procedure.serviceMode true "deficiency")
  ⟨"CA:30265@RTC30265.202449942", "d879cc755e8674174a0e2d522351c7536d59a0ecdd782167229b99c5a2e29f0a"⟩
  [("CA:30265@RTC30265.202449942/0", p30265u0)]

def ca_38434 := Procedure.bind "CA:38434" (Procedure.serviceMode true "deficiency")
  ⟨"CA:38434@RTC38434.202449960", "5450e2d9797151ae6b9d6ae2dda6bf807d8ff71ecd622f3a12d9df8091bb6759"⟩
  [("CA:38434@RTC38434.202449960/0", p30265u0)]

def ca_38447 := Procedure.bind "CA:38447" (Procedure.serviceMode true "deficiency")
  ⟨"CA:38447@RTC38447.202449961", "2fa7b167dc3b3c88026a59f2f6bf537e71a6c17302f40c282840771f270a2977"⟩
  [("CA:38447@RTC38447.202449961/0", p30265u0)]

def ca_40097 := Procedure.bind "CA:40097" (Procedure.serviceMode true "deficiency")
  ⟨"CA:40097@RTC40097.202449970", "b8dd11af6a7a5f19225bf9d8264a1641a5de14cd8a4b24aecf6f0f1bbd70965c"⟩
  [("CA:40097@RTC40097.202449970/0", p30265u0)]

def ca_41091 := Procedure.bind "CA:41091" (Procedure.serviceMode true "deficiency")
  ⟨"CA:41091@RTC41091.202449976", "e6be0da9bd3efef90479e0cf91c6a816c0e62eafde297b0cadc7c7c7a2623269"⟩
  [("CA:41091@RTC41091.202449976/0", p30265u0)]

def ca_45307 := Procedure.bind "CA:45307" (Procedure.serviceMode true "43201")
  ⟨"CA:45307@RTC45307.202449992", "255ad6bac167a5bc371d1d00e8b4eeb63fe74866dd97f9afbc01966d37bc0bde"⟩
  [("CA:45307@RTC45307.202449992/0", "Any notice required by this article shall be served in the same manner as prescribed for service of notice by Section 43201.")]

def ca_46357 := Procedure.bind "CA:46357" (Procedure.serviceMode true "46202")
  ⟨"CA:46357@RTC46357.2024499102", "5a614fa88223a95e67ba51bf5eb25b756813a0bc0bb2d8f67c0f72a22e32afdf"⟩
  [("CA:46357@RTC46357.2024499102/0", "Any notice required by this article shall be served in the same manner as prescribed for service of notice by Section 46202.")]

def ca_50120 := Procedure.bind "CA:50120" (Procedure.serviceMode true "50113")
  ⟨"CA:50120@RTC50120.2024499108", "a21a921253129f33834ff1686e36e6f11217c9d712664eaf5b6cae3a01ffc8ee"⟩
  [("CA:50120@RTC50120.2024499108/0", "Any notice required by this article shall be served in the same manner as prescribed for service of notice by Section 50113.")]

def ca_60340 := Procedure.bind "CA:60340" (Procedure.serviceMode false "deficiency")
  ⟨"CA:60340@RTC60340.2024499123", "856116ad99a9c655db98e591ac1522d756ea0c1a883c769f6ce1e795cca89e30"⟩
  [("CA:60340@RTC60340.2024499123/0", p30244u0)]

def ca_6539 := Procedure.bind "CA:6539" (Procedure.serviceMode true "deficiency")
  ⟨"CA:6539@RTC6539.202449911", "1d5efa106254c502c70309b5df6e263aa6a504e884ebcf234108d5722a40e5ba"⟩
  [("CA:6539@RTC6539.202449911/0", p30265u0)]

def ca_6566 := Procedure.bind "CA:6566" (Procedure.serviceMode true "deficiency")
  ⟨"CA:6566@RTC6566.202449912", "994c90d54742cd33076081e46e03ae466ecf84303af545f277db6149f82adbaf"⟩
  [("CA:6566@RTC6566.202449912/0", p30265u0)]

def ca_8829 := Procedure.bind "CA:8829" (Procedure.serviceMode false "deficiency")
  ⟨"CA:8829@RTC8829.202449927", "58fb4b2712ce6142c64a0380bbbc30729d780c8c5626f1372b94875180bd7fce"⟩
  [("CA:8829@RTC8829.202449927/0", p30244u0)]

def ca_8855 := Procedure.bind "CA:8855" (Procedure.serviceMode true "deficiency")
  ⟨"CA:8855@RTC8855.202449929", "863c7b14b6f36063e8d7d4b018080f438d2cc34f764a33e9af4cf80c855abb33"⟩
  [("CA:8855@RTC8855.202449929/0", p30265u0)]

private def p30456u0 := "A certificate by the board or an employee of the board stating that a notice required by this part was given by mailing or personal service shall be prima facie evidence in any administrative or judicial proceeding of the fact and regularity of the mailing or personal service in accordance with any requirement of this part for the giving of a notice. Unless otherwise specifically required, any notice provided by this part to be mailed or served may be given either by mailing or by personal service in the manner provided for giving notice of a deficiency determination."
def ca_30456 := Procedure.bind "CA:30456" (Procedure.serviceProof)
  ⟨"CA:30456@RTC30456.1974610", "f26c1a4ebe1b94067d101bcf11f84760abde70bfc94eb275753a61860a61ccb7"⟩
  [("CA:30456@RTC30456.1974610/0", p30456u0)]

def ca_32456 := Procedure.bind "CA:32456" (Procedure.serviceProof)
  ⟨"CA:32456@RTC32456.1974610", "cc5a6d4b9b4f20401596e09b850fef197a0648410229d3d5435d3d3b02b5b2b1"⟩
  [("CA:32456@RTC32456.1974610/0", p30456u0)]

def ca_43504 := Procedure.bind "CA:43504" (Procedure.serviceProof)
  ⟨"CA:43504@RTC43504.19817563", "b2df77b7f777fa89cbcee741459d30b86cb95d96116e0822e12e9427ad895f7b"⟩
  [("CA:43504@RTC43504.19817563/0", p30456u0)]

def ca_45854 := Procedure.bind "CA:45854" (Procedure.serviceProof)
  ⟨"CA:45854@RTC45854.198713196", "8bdb22b829c7ef93886d6107c30a5497cc74aea94b0189dc920755cfa7c7a37a"⟩
  [("CA:45854@RTC45854.198713196/0", p30456u0)]

def ca_46605 := Procedure.bind "CA:46605" (Procedure.serviceProof)
  ⟨"CA:46605@RTC46605.19913006", "9c7cf790e7b2e19b19cacfa31ff28eef5ba9e8c590f2f979999dd0af7e55ec4d"⟩
  [("CA:46605@RTC46605.19913006/0", p30456u0)]

def ca_55304 := Procedure.bind "CA:55304" (Procedure.serviceProof)
  ⟨"CA:55304@RTC55304.19924071", "84f83f2cb2275d3ba90b4a5b81831ba7a0e397737f85d0b045a366f6181dcef2"⟩
  [("CA:55304@RTC55304.19924071/0", p30456u0)]

def ca_60610 := Procedure.bind "CA:60610" (Procedure.serviceProof)
  ⟨"CA:60610@RTC60610.199491217", "a8f6ec95f6b2477e606555fc7a28a8751a7c8d5c29bdc21e6a98a0b25d7044cb"⟩
  [("CA:60610@RTC60610.199491217/0", p30456u0)]

def ca_7058 := Procedure.bind "CA:7058" (Procedure.serviceProof)
  ⟨"CA:7058@RTC7058.1974610", "3ea6beae6bbb542d8c198c4b55af1628ff46ba851dce188084c092bc9c717dc8"⟩
  [("CA:7058@RTC7058.1974610/0", p30456u0)]

def ca_8256 := Procedure.bind "CA:8256" (Procedure.serviceProof)
  ⟨"CA:8256@RTC8256.1974610", "d0d963454d218e58324ed6138f98613e4288b1b4e7faa3f0f83feed78a1f905f"⟩
  [("CA:8256@RTC8256.1974610/0", p30456u0)]

def ca_9257 := Procedure.bind "CA:9257" (Procedure.serviceProof)
  ⟨"CA:9257@RTC9257.1974610", "3069b772c84a44c0c30ac5c3b5efb194927fa46c50308a8b6d1a6360e4ad7651"⟩
  [("CA:9257@RTC9257.1974610/0", p30456u0)]

private def p30458_8u0 := "Procedures of the board, relating to appeals staff review conferences before a staff attorney or supervising tax auditor independent of the assessing department, shall include all of the following:"
private def p30458_8u1 := "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer."
private def p30458_8u2 := "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording."
private def p30458_8u3 := "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."
def ca_30458_8 := Procedure.bind "CA:30458.8" (Procedure.staffConference)
  ⟨"CA:30458.8@RTC30458.8.19924386", "1f53557b8946622101cce3811752f3b32de538cf62bf0805e34ce22749a09f58"⟩
  [("CA:30458.8@RTC30458.8.19924386/0", p30458_8u0),
   ("CA:30458.8@RTC30458.8.19924386/1", p30458_8u1),
   ("CA:30458.8@RTC30458.8.19924386/2", p30458_8u2),
   ("CA:30458.8@RTC30458.8.19924386/3", p30458_8u3)]

def ca_32468 := Procedure.bind "CA:32468" (Procedure.staffConference)
  ⟨"CA:32468@RTC32468.19924388", "9fd9c4ff9f7ae87de173aa7b15e39ec80afdb2a8c05b4888f869e42c1381e47b"⟩
  [("CA:32468@RTC32468.19924388/0", p30458_8u0),
   ("CA:32468@RTC32468.19924388/1", p30458_8u1),
   ("CA:32468@RTC32468.19924388/2", p30458_8u2),
   ("CA:32468@RTC32468.19924388/3", p30458_8u3)]

def ca_43519 := Procedure.bind "CA:43519" (Procedure.staffConference)
  ⟨"CA:43519@RTC43519.199243812", "a680dee9059ef11024ea247b84df526c1b67d0b15e910a60a38d13ea06cd29b2"⟩
  [("CA:43519@RTC43519.199243812/0", p30458_8u0),
   ("CA:43519@RTC43519.199243812/1", p30458_8u1),
   ("CA:43519@RTC43519.199243812/2", p30458_8u2),
   ("CA:43519@RTC43519.199243812/3", p30458_8u3)]

def ca_55329 := Procedure.bind "CA:55329" (Procedure.staffConference)
  ⟨"CA:55329@RTC55329.19924071", "35f65ca04c5ca09a258db339bd23088d028e8fe4b2e8a5fc8d2fd6ff0d423cc7"⟩
  [("CA:55329@RTC55329.19924071/0", p30458_8u0),
   ("CA:55329@RTC55329.19924071/1", p30458_8u1),
   ("CA:55329@RTC55329.19924071/2", p30458_8u2),
   ("CA:55329@RTC55329.19924071/3", p30458_8u3)]

def ca_60629 := Procedure.bind "CA:60629" (Procedure.staffConference)
  ⟨"CA:60629@RTC60629.199491217", "fead1d8445dd3d481dc59e1b7b01a03edb3e4f78408e9e99725d73aee2763b48"⟩
  [("CA:60629@RTC60629.199491217/0", p30458_8u0),
   ("CA:60629@RTC60629.199491217/1", p30458_8u1),
   ("CA:60629@RTC60629.199491217/2", p30458_8u2),
   ("CA:60629@RTC60629.199491217/3", p30458_8u3)]

def ca_8268 := Procedure.bind "CA:8268" (Procedure.staffConference)
  ⟨"CA:8268@RTC8268.19924382", "4a6b5df56db74ed24bc75c9327f0773a508a11d8e1073e294dcd7ecf3c993daf"⟩
  [("CA:8268@RTC8268.19924382/0", p30458_8u0),
   ("CA:8268@RTC8268.19924382/1", p30458_8u1),
   ("CA:8268@RTC8268.19924382/2", p30458_8u2),
   ("CA:8268@RTC8268.19924382/3", p30458_8u3)]

def ca_9268 := Procedure.bind "CA:9268" (Procedure.staffConference)
  ⟨"CA:9268@RTC9268.19924384", "de7a29861657198b41c0f607fcf944d410ac69e35ac3f20651a643743ab2eecc"⟩
  [("CA:9268@RTC9268.19924384/0", p30458_8u0),
   ("CA:9268@RTC9268.19924384/1", p30458_8u1),
   ("CA:9268@RTC9268.19924384/2", p30458_8u2),
   ("CA:9268@RTC9268.19924384/3", p30458_8u3)]

def ca_11253_5 := Procedure.bind "CA:11253.5" (Procedure.statement "11253" 20010101)
  ⟨"CA:11253.5@RTC11253.5.2000105220", "7f8a09f56b5d2a01f760e1f02ddbdba5f06ea704334e998c32614cb19ca3b5a8"⟩
  [("CA:11253.5@RTC11253.5.2000105220/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 11253 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_38504_5 := Procedure.bind "CA:38504.5" (Procedure.statement "38504" 20010101)
  ⟨"CA:38504.5@RTC38504.5.2000105238", "91e0321d2cf918071b2adf178206dbf0e444cc0a0845a5dbb2a55c0df47b1205"⟩
  [("CA:38504.5@RTC38504.5.2000105238/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 38504 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_41127_7 := Procedure.bind "CA:41127.7" (Procedure.statement "41127.6" 20010101)
  ⟨"CA:41127.7@RTC41127.7.2021432126", "9698617fa2fa2a72d56cf09b23dda44b7be34b59561ea2949aa173f59ed7546b"⟩
  [("CA:41127.7@RTC41127.7.2021432126/0", "The department, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 41127.6 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_43448_5 := Procedure.bind "CA:43448.5" (Procedure.statement "43448" 20010101)
  ⟨"CA:43448.5@RTC43448.5.2000105260", "be090e717f1e04d851fbf38caf05f807c85b67ba203ccc51310373cae7229fe7"⟩
  [("CA:43448.5@RTC43448.5.2000105260/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 43448 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_45609_5 := Procedure.bind "CA:45609.5" (Procedure.statement "45609" 20010101)
  ⟨"CA:45609.5@RTC45609.5.2000105268", "1338be4bcd828f48deaf947746ce6589c6afee506a207d2498c7a7bcd81df559"⟩
  [("CA:45609.5@RTC45609.5.2000105268/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 45609 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_46464_5 := Procedure.bind "CA:46464.5" (Procedure.statement "46464" 20010101)
  ⟨"CA:46464.5@RTC46464.5.2000105276", "e9fbc1aaf6b18863b826aa8c385e7f30ee36fe081cae905a74a27ad2e11cee83"⟩
  [("CA:46464.5@RTC46464.5.2000105276/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 46464 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_50138_7 := Procedure.bind "CA:50138.7" (Procedure.statement "50138.6" 20010101)
  ⟨"CA:50138.7@RTC50138.7.2000105284", "4c3c40078e12064a07c417b2415de2e494c2e3864fa36c8224f7ac8ef9552262"⟩
  [("CA:50138.7@RTC50138.7.2000105284/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 50138.6 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_55209_5 := Procedure.bind "CA:55209.5" (Procedure.statement "55209" 20010101)
  ⟨"CA:55209.5@RTC55209.5.2000105292", "973e1e87ea0771ee0f5477cc354e229147436f6fae2356fdb85738de0f465078"⟩
  [("CA:55209.5@RTC55209.5.2000105292/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 55209 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_60493_5 := Procedure.bind "CA:60493.5" (Procedure.statement "60493" 20010101)
  ⟨"CA:60493.5@RTC60493.5.20001052100", "d4d9ddb0e63534e2355f0b2e638589743830b1bf54d9bc088e975bb1d4e314d4"⟩
  [("CA:60493.5@RTC60493.5.20001052100/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 60493 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_6832_5 := Procedure.bind "CA:6832.5" (Procedure.statement "6832" 20000701)
  ⟨"CA:6832.5@RTC6832.5.19999291.5", "a3eadc545d41030cf52a05650f62284eda678bea10c74402f658d8c56130727e"⟩
  [("CA:6832.5@RTC6832.5.19999291.5/0", "On or before July 1, 2000, the board shall provide each taxpayer who has an installment payment agreement in effect under Section 6832 with an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

def ca_9033_5 := Procedure.bind "CA:9033.5" (Procedure.statement "9033" 20010101)
  ⟨"CA:9033.5@RTC9033.5.2000105216", "07651464a1a869c76b446e10008b466e82d7e923a99500ec423de71cc889ebae"⟩
  [("CA:9033.5@RTC9033.5.2000105216/0", "The board, beginning no later than January 1, 2001, shall provide each taxpayer who has an installment payment agreement in effect under Section 9033 an annual statement setting forth the initial balance at the beginning of the year, the payments made during the year, and the remaining balance as of the end of the year.")]

private def p11553_5u1 := "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person which can be expected to result in death or which has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require."
private def p11553_5u2 := "(2) A person shall not be treated as financially disabled during any period that the person’s spouse or any other person is authorized to act on behalf of the person in financial matters."
private def p11553_5u3 := "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that (without regard to this section) is barred by the operation or rule of law, including res judicata, as of the effective date of the act adding this section."
def ca_11553_5 := Procedure.bind "CA:11553.5" (Procedure.suspend "11553")
  ⟨"CA:11553.5@RTC11553.5.2000105221", "647540d6925b5b5acc2d373076e29f4d99a3730b295895cc3c687a0cf1d45643"⟩
  [("CA:11553.5@RTC11553.5.2000105221/0", "(a) The limitation period specified in Section 11553 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:11553.5@RTC11553.5.2000105221/1", p11553_5u1),
   ("CA:11553.5@RTC11553.5.2000105221/2", p11553_5u2),
   ("CA:11553.5@RTC11553.5.2000105221/3", p11553_5u3)]

def ca_30362_1 := Procedure.bind "CA:30362.1" (Procedure.suspend "30362")
  ⟨"CA:30362.1@RTC30362.1.2000105227", "103d9e49bb56c01668da3a313229f43b9969afeeea2cf6eaa2bb314cc2261be7"⟩
  [("CA:30362.1@RTC30362.1.2000105227/0", "(a) The limitation period specified in Section 30362 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:30362.1@RTC30362.1.2000105227/1", p11553_5u1),
   ("CA:30362.1@RTC30362.1.2000105227/2", p11553_5u2),
   ("CA:30362.1@RTC30362.1.2000105227/3", p11553_5u3)]

def ca_38602_5 := Procedure.bind "CA:38602.5" (Procedure.suspend "38602")
  ⟨"CA:38602.5@RTC38602.5.2000105239", "7753403390569257bc1b2e32fb087e3f40cf447508025e47c40581ce149289c1"⟩
  [("CA:38602.5@RTC38602.5.2000105239/0", "(a) The limitation period specified in Section 38602 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:38602.5@RTC38602.5.2000105239/1", p11553_5u1),
   ("CA:38602.5@RTC38602.5.2000105239/2", p11553_5u2),
   ("CA:38602.5@RTC38602.5.2000105239/3", p11553_5u3)]

def ca_40112_1 := Procedure.bind "CA:40112.1" (Procedure.suspend "40112")
  ⟨"CA:40112.1@RTC40112.1.2000105242", "ac85a1875dd628e900b4da7154feda08e93f8684d69474969f6786b001386a47"⟩
  [("CA:40112.1@RTC40112.1.2000105242/0", "(a) The limitation period specified in Section 40112 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:40112.1@RTC40112.1.2000105242/1", p11553_5u1),
   ("CA:40112.1@RTC40112.1.2000105242/2", p11553_5u2),
   ("CA:40112.1@RTC40112.1.2000105242/3", p11553_5u3)]

def ca_43452_1 := Procedure.bind "CA:43452.1" (Procedure.suspend "43452")
  ⟨"CA:43452.1@RTC43452.1.2000105261", "4dee64c7869d9cab54c61f79847e2577e23bac05f6cf0b0a94a0a204bdb0b01b"⟩
  [("CA:43452.1@RTC43452.1.2000105261/0", "(a) The limitation period specified in Section 43452 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:43452.1@RTC43452.1.2000105261/1", p11553_5u1),
   ("CA:43452.1@RTC43452.1.2000105261/2", p11553_5u2),
   ("CA:43452.1@RTC43452.1.2000105261/3", p11553_5u3)]

def ca_45652_1 := Procedure.bind "CA:45652.1" (Procedure.suspend "45652")
  ⟨"CA:45652.1@RTC45652.1.2000105269", "6253813044f2899d46ecf47f5a67761018f73101347a5dcf64fac7cfb4a50620"⟩
  [("CA:45652.1@RTC45652.1.2000105269/0", "(a) The limitation period specified in Section 45652 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:45652.1@RTC45652.1.2000105269/1", p11553_5u1),
   ("CA:45652.1@RTC45652.1.2000105269/2", p11553_5u2),
   ("CA:45652.1@RTC45652.1.2000105269/3", p11553_5u3)]

def ca_60522_1 := Procedure.bind "CA:60522.1" (Procedure.suspend "60522")
  ⟨"CA:60522.1@RTC60522.1.20001052101", "5532b194e3416f7070f4ce61329365ec12855670c64493b7c4ac7c88c690379e"⟩
  [("CA:60522.1@RTC60522.1.20001052101/0", "(a) The limitation period specified in Section 60522 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:60522.1@RTC60522.1.20001052101/1", p11553_5u1),
   ("CA:60522.1@RTC60522.1.20001052101/2", p11553_5u2),
   ("CA:60522.1@RTC60522.1.20001052101/3", p11553_5u3)]

def ca_6902_4 := Procedure.bind "CA:6902.4" (Procedure.suspend "6902")
  ⟨"CA:6902.4@RTC6902.4.19999291.7", "53b966306134fd9a090349ef991666b35a5cc6a5caef9e7708123251645b8fa1"⟩
  [("CA:6902.4@RTC6902.4.19999291.7/0", "(a) The limitation period specified in Section 6902 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:6902.4@RTC6902.4.19999291.7/1", "(b) (1) For purposes of subdivision (a), a person is financially disabled if the person is unable to manage his or her financial affairs by reason of medically determinable physical or mental impairment of the person that can be expected to result in death or that has lasted or can be expected to last for a continuous period of not less than 12 months. A person shall not be considered to have an impairment unless proof of the existence thereof is furnished in the form and manner as the board may require."),
   ("CA:6902.4@RTC6902.4.19999291.7/2", p11553_5u2),
   ("CA:6902.4@RTC6902.4.19999291.7/3", "(c) This section applies to periods of disability commencing before, on, or after the effective date of the act adding this section, but does not apply to any claim for refund that, without regard to this section, is barred by operation or rule of law, including res judicata, as of the effective date of the act adding this section.")]

def ca_8128_1 := Procedure.bind "CA:8128.1" (Procedure.suspend "8128")
  ⟨"CA:8128.1@RTC8128.1.200010529", "79f2b3ed65ec39b6f270cad7125295cf3f9f52555be946b1470a047f0a7cfa71"⟩
  [("CA:8128.1@RTC8128.1.200010529/0", "(a) The limitation period specified in Section 8128 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:8128.1@RTC8128.1.200010529/1", p11553_5u1),
   ("CA:8128.1@RTC8128.1.200010529/2", p11553_5u2),
   ("CA:8128.1@RTC8128.1.200010529/3", p11553_5u3)]

def ca_9152_1 := Procedure.bind "CA:9152.1" (Procedure.suspend "9152")
  ⟨"CA:9152.1@RTC9152.1.2000105217", "df194099f0b3f0b0405482f02f7c31038b003db79c21f19da8ac219090423e0e"⟩
  [("CA:9152.1@RTC9152.1.2000105217/0", "(a) The limitation period specified in Section 9152 shall be suspended during any period of a person’s life that the person is financially disabled."),
   ("CA:9152.1@RTC9152.1.2000105217/1", p11553_5u1),
   ("CA:9152.1@RTC9152.1.2000105217/2", p11553_5u2),
   ("CA:9152.1@RTC9152.1.2000105217/3", p11553_5u3)]

def ca_30459_6 := Procedure.bind "CA:30459.6" (Procedure.suspendLicense ["30144", "30148"])
  ⟨"CA:30459.6@RTC30459.6.19924386", "93660c2e6277bd1f8ed8a776c4e49d6091f2c9bb9bdd062f042a2208b004c1c3"⟩
  [("CA:30459.6@RTC30459.6.19924386/0", "For the purposes of this part only, the board shall not revoke or suspend a person’s license pursuant to Section 30144 or 30148 unless the board has mailed a notice preliminary to revocation or suspension that indicates that the taxpayer will be suspended by a date certain pursuant to that section. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain.")]

def ca_60634 := Procedure.bind "CA:60634" (Procedure.suspendLicense ["60180", "60181"])
  ⟨"CA:60634@RTC60634.199491217", "b222cba67f25a6481aa660775a1ac1a93c43c6db9f942710841deba75db3cce5"⟩
  [("CA:60634@RTC60634.199491217/0", "For the purposes of this part only, the board shall not revoke or suspend a person’s license pursuant to Section 60180 or 60181 unless the board has mailed a notice preliminary to revocation or suspension that indicates that the taxpayer will be suspended by a date certain pursuant to that section. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain.")]

def ca_8276 := Procedure.bind "CA:8276" (Procedure.suspendLicense ["7507", "7508"])
  ⟨"CA:8276@RTC8276.19924382", "320b536e42be88daaa66b13df8c7a7d23b59ecff61e3962506aee3d1a278b649"⟩
  [("CA:8276@RTC8276.19924382/0", "For the purposes of this part only, the board shall not revoke or suspend a person’s license pursuant to Section 7507 or 7508 unless the board has mailed a notice preliminary to revocation or suspension that indicates that the taxpayer will be suspended by a date certain pursuant to that section. The notice preliminary to suspension shall be mailed to the taxpayer at least 60 days before the date certain.")]

private def p11205u0 := "“In this State” or “in the State” means within the exterior limits of the State of California and includes all territory within these limits owned by or ceded to the United States of America."
def ca_11205 := Procedure.bind "CA:11205" (Procedure.territory)
  ⟨"CA:11205@RTC11205.194141", "95c0078d7128e510d9debea961492f44c12c570bfccad27c9ef74f03edbe0bfa"⟩
  [("CA:11205@RTC11205.194141/0", p11205u0)]

def ca_30013 := Procedure.bind "CA:30013" (Procedure.territory)
  ⟨"CA:30013@RTC30013.19591040", "f1efadf27edf7a35a7a568d0327265c0a0fd07ad28581da25cf25c06db7b5d9f"⟩
  [("CA:30013@RTC30013.19591040/0", p11205u0)]

private def p41005u0 := "“In this state” means within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America."
def ca_41005 := Procedure.bind "CA:41005" (Procedure.territory)
  ⟨"CA:41005@RTC41005.1974443", "1f2654e3a547e77d4076d615b2e1f15b2189d1fec0f0bd1810e57275a289dfd3"⟩
  [("CA:41005@RTC41005.1974443/0", p41005u0)]

def ca_43009 := Procedure.bind "CA:43009" (Procedure.territory)
  ⟨"CA:43009@RTC43009.19817563", "3fece1ff8d3a187ea809529928c6b85ebd0091352ac6a44101b70bbbef1dd40e"⟩
  [("CA:43009@RTC43009.19817563/0", p41005u0)]

def ca_45008 := Procedure.bind "CA:45008" (Procedure.territory)
  ⟨"CA:45008@RTC45008.198713196", "6476b8e93730af00c33eec27925e4a36223ff435137300dea7219ef3ae91d3c5"⟩
  [("CA:45008@RTC45008.198713196/0", p41005u0)]

def ca_6017 := Procedure.bind "CA:6017" (Procedure.territory)
  ⟨"CA:6017@RTC6017.194136", "6acc50172060da75e148db8ec76060c7614bbdb8c146c767fd345c09db7a367c"⟩
  [("CA:6017@RTC6017.194136/0", p11205u0)]

def ca_8609 := Procedure.bind "CA:8609" (Procedure.territory)
  ⟨"CA:8609@RTC8609.194138", "a95304b95c602e01dc82d4f85c1aec74702023bf89ba5132a1163f71cffddf1e"⟩
  [("CA:8609@RTC8609.194138/0", p11205u0)]

private def p38622u0 := "The action shall be tried in the County of Sacramento unless the court with the consent of the Attorney General orders a change of place of trial."
def ca_38622 := Procedure.bind "CA:38622" (Procedure.trialPlace)
  ⟨"CA:38622@RTC38622.1976176", "7ff180e3031117c3954ee043ac6dcfd43542a58d13c86022cd8259e2867c221d"⟩
  [("CA:38622@RTC38622.1976176/0", p38622u0)]

def ca_6962 := Procedure.bind "CA:6962" (Procedure.trialPlace)
  ⟨"CA:6962@RTC6962.194136", "60b3727ccc3e50f56d74a6c26dcb7b34ebb8069d264cc169458b9fa17ffb0f5d"⟩
  [("CA:6962@RTC6962.194136/0", p38622u0)]

private def p32472_1u0 := "(a) Except in any case where the board finds collection of the tax to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the taxpayer if the board determines any one of the following:"
private def p32472_1u1 := "(1) The levy on the property was not in accordance with the law."
private def p32472_1u3 := "(3) The return of the property will facilitate the collection of the tax liability or will be in the best interest of the state and the taxpayer."
def ca_32472_1 := Procedure.bind "CA:32472.1" (Procedure.undoLevy "32389" "32474")
  ⟨"CA:32472.1@RTC32472.1.199992927", "edca42b6cc9424466d540af52169464ed7cf9221fb17f8f7540d06f594827479"⟩
  [("CA:32472.1@RTC32472.1.199992927/0", p32472_1u0),
   ("CA:32472.1@RTC32472.1.199992927/1", p32472_1u1),
   ("CA:32472.1@RTC32472.1.199992927/2", "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 32389 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:32472.1@RTC32472.1.199992927/3", p32472_1u3),
   ("CA:32472.1@RTC32472.1.199992927/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 32474.")]

def ca_40212_5 := Procedure.bind "CA:40212.5" (Procedure.undoLevy "40167" "40214")
  ⟨"CA:40212.5@RTC40212.5.199992937", "ac033392623dce7fc6891c5b8e15afe489a2e08e639f59858b78dd10a279d337"⟩
  [("CA:40212.5@RTC40212.5.199992937/0", p32472_1u0),
   ("CA:40212.5@RTC40212.5.199992937/1", p32472_1u1),
   ("CA:40212.5@RTC40212.5.199992937/2", "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 40167 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:40212.5@RTC40212.5.199992937/3", p32472_1u3),
   ("CA:40212.5@RTC40212.5.199992937/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 40214.")]

def ca_43523_5 := Procedure.bind "CA:43523.5" (Procedure.undoLevy "43448" "43525")
  ⟨"CA:43523.5@RTC43523.5.199992950", "0b528d2c7e1799f37ff6d33b2260927e26096b9d9ce64d7576d408f50e50c452"⟩
  [("CA:43523.5@RTC43523.5.199992950/0", p32472_1u0),
   ("CA:43523.5@RTC43523.5.199992950/1", p32472_1u1),
   ("CA:43523.5@RTC43523.5.199992950/2", "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 43448 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:43523.5@RTC43523.5.199992950/3", p32472_1u3),
   ("CA:43523.5@RTC43523.5.199992950/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 43525.")]

def ca_45868_5 := Procedure.bind "CA:45868.5" (Procedure.undoLevy "45609" "45870")
  ⟨"CA:45868.5@RTC45868.5.199992957", "4c5dfa3e913ee51e73dffb9999c0312bec91703b46824707f2c4c2aac7a6d61b"⟩
  [("CA:45868.5@RTC45868.5.199992957/0", p32472_1u0),
   ("CA:45868.5@RTC45868.5.199992957/1", p32472_1u1),
   ("CA:45868.5@RTC45868.5.199992957/2", "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 45609 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:45868.5@RTC45868.5.199992957/3", p32472_1u3),
   ("CA:45868.5@RTC45868.5.199992957/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 45870.")]

private def p46623_5u0 := "(a) Except in any case where the board finds collection of the fee to be in jeopardy, if any property has been levied upon, the property or the proceeds from the sale of the property shall be returned to the fee payer if the board determines any one of the following:"
private def p46623_5u3 := "(3) The return of the property will facilitate the collection of the fee liability or will be in the best interest of the state and the fee payer."
def ca_46623_5 := Procedure.bind "CA:46623.5" (Procedure.undoLevy "46464" "46625")
  ⟨"CA:46623.5@RTC46623.5.199992964", "dfaeb75581a1c5935d0439125c68b7449b22e30731a0d59511028582ee69f7a5"⟩
  [("CA:46623.5@RTC46623.5.199992964/0", p46623_5u0),
   ("CA:46623.5@RTC46623.5.199992964/1", p32472_1u1),
   ("CA:46623.5@RTC46623.5.199992964/2", "(2) The fee payer has entered into and is in compliance with an installment payment agreement pursuant to Section 46464 to satisfy the fee liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:46623.5@RTC46623.5.199992964/3", p46623_5u3),
   ("CA:46623.5@RTC46623.5.199992964/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 46625.")]

def ca_50156_17 := Procedure.bind "CA:50156.17" (Procedure.undoLevy "50138.6" "50156.14")
  ⟨"CA:50156.17@RTC50156.17.199992973", "31bf4c5542a007f9682b8956a8ad36160e916b8d1a86c244017f4d114d45f09f"⟩
  [("CA:50156.17@RTC50156.17.199992973/0", p46623_5u0),
   ("CA:50156.17@RTC50156.17.199992973/1", p32472_1u1),
   ("CA:50156.17@RTC50156.17.199992973/2", "(2) The fee payer has entered into and is in compliance with an installment payment agreement pursuant to Section 50138.6 to satisfy the fee liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:50156.17@RTC50156.17.199992973/3", p46623_5u3),
   ("CA:50156.17@RTC50156.17.199992973/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 50156.14.")]

def ca_55333_5 := Procedure.bind "CA:55333.5" (Procedure.undoLevy "55209" "55335")
  ⟨"CA:55333.5@RTC55333.5.199992979", "a2f619a7ffef43778172f0a6a0f0990442930265ecf6a9e1896a6da9bd83818d"⟩
  [("CA:55333.5@RTC55333.5.199992979/0", p46623_5u0),
   ("CA:55333.5@RTC55333.5.199992979/1", p32472_1u1),
   ("CA:55333.5@RTC55333.5.199992979/2", "(2) The fee payer has entered into and is in compliance with an installment payment agreement pursuant to Section 55209 to satisfy the fee liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:55333.5@RTC55333.5.199992979/3", p46623_5u3),
   ("CA:55333.5@RTC55333.5.199992979/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 55335.")]

def ca_60632_1 := Procedure.bind "CA:60632.1" (Procedure.undoLevy "60493" "60633.1")
  ⟨"CA:60632.1@RTC60632.1.199992986", "c229b327813c0fc58e0155ff0f8eea32845359ee594602243ee1413ff7307386"⟩
  [("CA:60632.1@RTC60632.1.199992986/0", p32472_1u0),
   ("CA:60632.1@RTC60632.1.199992986/1", p32472_1u1),
   ("CA:60632.1@RTC60632.1.199992986/2", "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 60493 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:60632.1@RTC60632.1.199992986/3", p32472_1u3),
   ("CA:60632.1@RTC60632.1.199992986/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 60633.1.")]

def ca_7094_1 := Procedure.bind "CA:7094.1" (Procedure.undoLevy "6832" "7096")
  ⟨"CA:7094.1@RTC7094.1.19986128", "d9f42575ac23ff8f3898f287f75979885504991eda63ef7fc8b0d6aa472eebe7"⟩
  [("CA:7094.1@RTC7094.1.19986128/0", p32472_1u0),
   ("CA:7094.1@RTC7094.1.19986128/1", p32472_1u1),
   ("CA:7094.1@RTC7094.1.19986128/2", "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 6832 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:7094.1@RTC7094.1.19986128/3", p32472_1u3),
   ("CA:7094.1@RTC7094.1.19986128/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 7096.")]

def ca_9272_1 := Procedure.bind "CA:9272.1" (Procedure.undoLevy "9033" "9274")
  ⟨"CA:9272.1@RTC9272.1.199992910", "9da2e060b91f8aea83051f6ddc4f7e1c0c746dc160ba5bd39ca35cf8de4ac406"⟩
  [("CA:9272.1@RTC9272.1.199992910/0", p32472_1u0),
   ("CA:9272.1@RTC9272.1.199992910/1", p32472_1u1),
   ("CA:9272.1@RTC9272.1.199992910/2", "(2) The taxpayer has entered into and is in compliance with an installment payment agreement pursuant to Section 9033 to satisfy the tax liability for which the levy was imposed, unless that or another agreement allows for the levy."),
   ("CA:9272.1@RTC9272.1.199992910/3", p32472_1u3),
   ("CA:9272.1@RTC9272.1.199992910/4", "(b) Property returned under paragraphs (1) and (2) of subdivision (a) is subject to the provisions of Section 9274.")]

def ca_30457_3 := Procedure.bind "CA:30457.3" (Procedure.unrestricted "30454" [.books,.papers,.records,.equipment])
  ⟨"CA:30457.3@RTC30457.3.201410514", "87586a0944786fb9f91739cea21040936ff7d4e29672640f427ba02707ec461f"⟩
  [("CA:30457.3@RTC30457.3.201410514/0", "Nothing in this article limits the board’s authority to examine the books, papers, records, and equipment of a taxpayer under Section 30454.")]

def ca_32458_3 := Procedure.bind "CA:32458.3" (Procedure.unrestricted "32453" [.books,.records])
  ⟨"CA:32458.3@RTC32458.3.201410519", "387dadc44188f6974d2f90228bfd2db2bf63250d7cae24c8c7ad8966ec3b3743"⟩
  [("CA:32458.3@RTC32458.3.201410519/0", "Nothing in this article limits the board’s authority to examine the books and records of a taxpayer under Section 32453.")]

def ca_40177_3 := Procedure.bind "CA:40177.3" (Procedure.unrestricted "40174" [.records,.meters,.equipment])
  ⟨"CA:40177.3@RTC40177.3.201410524", "d5347176409bd301e18f96c81d8d1d70605d601e1ef2410440509b5f28df20b0"⟩
  [("CA:40177.3@RTC40177.3.201410524/0", "Nothing in the article limits the board’s authority to examine the records, meters, and equipment of an electric utility under Section 40174.")]

def ca_41133_3 := Procedure.bind "CA:41133.3" (Procedure.unrestricted "41130" [.records,.returns])
  ⟨"CA:41133.3@RTC41133.3.2021432133", "35a94474bb18f0f375e601c4028b89a57e5c99541a1914f795cfba823118b8fc"⟩
  [("CA:41133.3@RTC41133.3.2021432133/0", "This article does not limit the department’s authority to inspect and audit all records and returns of a service supplier or seller under Section 41130.")]

def ca_43507_3 := Procedure.bind "CA:43507.3" (Procedure.unrestricted "43502" [.books,.records])
  ⟨"CA:43507.3@RTC43507.3.201410534", "34df6dbb1a264f52c6cc830963758fb5472c0653bcf1fa84ceb8d842f56ba9db"⟩
  [("CA:43507.3@RTC43507.3.201410534/0", "Nothing in this article limits the board’s authority to examine the books and records of a taxpayer under Section 43502.")]

def ca_45855_6_3 := Procedure.bind "CA:45855.6.3" (Procedure.unrestricted "45852" [.books,.records])
  ⟨"CA:45855.6.3@RTC45855.6.3.201410539", "e14ecc7a01607b4860f1850b27a4fcfe0332de8d52f13b5ea10fd231a66a71b4"⟩
  [("CA:45855.6.3@RTC45855.6.3.201410539/0", "Nothing in this article limits the board’s authority to examine the books and records of a feepayer under Section 45852.")]

def ca_46607_3 := Procedure.bind "CA:46607.3" (Procedure.unrestricted "46603" [.books,.records])
  ⟨"CA:46607.3@RTC46607.3.201410544", "70d333b01fd24c55f11303acf4420a852de65b19a6105614455f6edeb5b681e9"⟩
  [("CA:46607.3@RTC46607.3.201410544/0", "Nothing in this article limits the board’s authority to examine the books and records of a feepayer under Section 46603.")]

def ca_50155_6_3 := Procedure.bind "CA:50155.6.3" (Procedure.unrestricted "50153" [.books,.records])
  ⟨"CA:50155.6.3@RTC50155.6.3.201410549", "772432f073ff61fc317f7e938c7a801a6a95d34281fde573a3a806a939378b3c"⟩
  [("CA:50155.6.3@RTC50155.6.3.201410549/0", "Nothing in this article limits the board’s authority to examine the books and records of a feepayer under Section 50153.")]

def ca_55306_3 := Procedure.bind "CA:55306.3" (Procedure.unrestricted "55302" [.books,.records])
  ⟨"CA:55306.3@RTC55306.3.201410554", "45c0af6e27d2ac8711f08e18e47b56625c84ca5b8e498935a589421aff72cf2c"⟩
  [("CA:55306.3@RTC55306.3.201410554/0", "Nothing in this article limits the board’s authority to examine the books and records of a feepayer under Section 55302.")]

def ca_60611_3 := Procedure.bind "CA:60611.3" (Procedure.unrestricted "60606" [.books,.records,.equipment])
  ⟨"CA:60611.3@RTC60611.3.201410559", "7d28f011bf86aad2dc00471e7ba66deb04b8f725d1f24c127ed48e919990caea"⟩
  [("CA:60611.3@RTC60611.3.201410559/0", "Nothing in this article limits the board’s authority to examine the books, records, and equipment of a taxpayer under Section 60606.")]

def ca_7076_3 := Procedure.bind "CA:7076.3" (Procedure.unrestricted "7054" [.books,.papers,.records,.equipment])
  ⟨"CA:7076.3@RTC7076.3.2003871", "b2f2db13542c2328d1cb98ada0ebb710db7387c3d0aa13bf9927ce3742052db6"⟩
  [("CA:7076.3@RTC7076.3.2003871/0", "Nothing in this article limits the board’s authority to examine the books, papers, records, and equipment of a taxpayer under Section 7054.")]

def ca_8258_3 := Procedure.bind "CA:8258.3" (Procedure.unrestricted "8253" [.books,.records])
  ⟨"CA:8258.3@RTC8258.3.20141054", "2716f1e1e597b6b6331c6955cd6dc9f388f36dcebbc94fa23a04f860b5db2125"⟩
  [("CA:8258.3@RTC8258.3.20141054/0", "Nothing in the article limits the board’s authority to examine the books and records of a taxpayer under Section 8253.")]

def ca_9259_3 := Procedure.bind "CA:9259.3" (Procedure.unrestricted "9254" [.books,.papers,.records,.equipment])
  ⟨"CA:9259.3@RTC9259.3.20141059", "0dfbbe4d6fe4b31a15d5d2e418aa3b28f573b206903dcb89424b005ded4c153d"⟩
  [("CA:9259.3@RTC9259.3.20141059/0", "Nothing in this article limits the board’s authority to examine the books, papers, records, and equipment of a taxpayer under Section 9254.")]

def ca_6537 := Procedure.bind "CA:6537" (Procedure.urgentFinal "6591")
  ⟨"CA:6537@RTC6537.194136", "d6eb4f21d785fc2720af2e6be8e9b805d95de8abede64cac1ab3ab3d804acde3"⟩
  [("CA:6537@RTC6537.194136/0", "If the amount specified in the determination is not paid within 10 days after service of notice thereof upon the person against whom the determination is made, the amount becomes final at the expiration of the 10 days, unless a petition for redetermination is filed within the 10 days, and the delinquency penalty and the interest provided in Section 6591 shall attach to the amount of the tax or the amount of the tax required to be collected.")]

private def p6485_1u0 := "Any purchaser of a vehicle, vessel, or aircraft who registers it outside the State of California for the purpose of evading the payment of taxes due under this part shall be liable for a penalty of 50 percent of any tax determined to be due on the sales price of the vehicle, vessel, or aircraft."
def ca_6485_1 := Procedure.bind "CA:6485.1" (Procedure.vehicleEvasion)
  ⟨"CA:6485.1@RTC6485.1.198414906", "8ef08ef8e2c264ec27150f64dfca78426b5ba287ba63254e1d7cf4605a51c283"⟩
  [("CA:6485.1@RTC6485.1.198414906/0", p6485_1u0)]

def ca_6514_1 := Procedure.bind "CA:6514.1" (Procedure.vehicleEvasion)
  ⟨"CA:6514.1@RTC6514.1.198414907", "087f8613800267deb87e21063ee0588cc06f4cc4c4ae44a9b7cd969ea35a7d72"⟩
  [("CA:6514.1@RTC6514.1.198414907/0", p6485_1u0)]

def ca_30382 := Procedure.bind "CA:30382" (Procedure.venue "30381(a)")
  ⟨"CA:30382@RTC30382.199860925", "99cd42756fa24866db5b69218cec08434a7eb458ba702c60e9abe3d7c82f1b26"⟩
  [("CA:30382@RTC30382.199860925/0", "In any action brought pursuant to subdivision (a) of Section 30381, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_32432 := Procedure.bind "CA:32432" (Procedure.venue "32431(a)")
  ⟨"CA:32432@RTC32432.199860929", "e9d2f99e4e0aa9fae522beac8fcb95c20ba7cc9600cc98e7d02513bcf7688145"⟩
  [("CA:32432@RTC32432.199860929/0", "In any action brought pursuant to subdivision (a) of Section 32431, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_40136 := Procedure.bind "CA:40136" (Procedure.venue "40135(a)")
  ⟨"CA:40136@RTC40136.199860931", "dda3c14efc5f4832cdb1c48cdc79dfe7f1abe0686af438ec5414f83a2eae0d44"⟩
  [("CA:40136@RTC40136.199860931/0", "In any action brought pursuant to subdivision (a) of Section 40135, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_41114_2 := Procedure.bind "CA:41114.2" (Procedure.venue "41114.1(a)")
  ⟨"CA:41114.2@RTC41114.2.199860933", "2e2972abd38f4b7bb9aa1ee8980d1494fd09059e1b0172b92eba646c25394dbc"⟩
  [("CA:41114.2@RTC41114.2.199860933/0", "In any action brought pursuant to subdivision (a) of Section 41114.1, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_43482 := Procedure.bind "CA:43482" (Procedure.venue "43481(a)")
  ⟨"CA:43482@RTC43482.199860937", "abb17b7c91160d66f584d64e3529ee2897fbecfff42f0f63520174f7a61f78b7"⟩
  [("CA:43482@RTC43482.199860937/0", "In any action brought pursuant to subdivision (a) of Section 43481, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_45754 := Procedure.bind "CA:45754" (Procedure.venue "45751(a)")
  ⟨"CA:45754@RTC45754.2015303501", "bbcfa8244d75972cb2390987d7710aa67433c6ea52685ebdbc94f55a7616aa07"⟩
  [("CA:45754@RTC45754.2015303501/0", "In any action brought pursuant to subdivision (a) of Section 45751, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_46542 := Procedure.bind "CA:46542" (Procedure.venue "46541(a)")
  ⟨"CA:46542@RTC46542.199860945", "088cf7a06fc15eba17c6a43fcf6fd8d5e233ac932e16cbeedc6e5f432c4ea1a0"⟩
  [("CA:46542@RTC46542.199860945/0", "In any action brought pursuant to subdivision (a) of Section 46541, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_50150_1 := Procedure.bind "CA:50150.1" (Procedure.venue "50150(a)")
  ⟨"CA:50150.1@RTC50150.1.199860949", "07585bd3e40df1d5a2e29679c7edf651204b8a821a7c8499a13aeb8765c1df74"⟩
  [("CA:50150.1@RTC50150.1.199860949/0", "In any action brought pursuant to subdivision (a) of Section 50150, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_55262 := Procedure.bind "CA:55262" (Procedure.venue "55261(a)")
  ⟨"CA:55262@RTC55262.199860953", "a209ed9c03beae9b970cb7df35d5be29937aa114580d0a828be1df7a5c6f748e"⟩
  [("CA:55262@RTC55262.199860953/0", "In any action brought pursuant to subdivision (a) of Section 55261, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_60562 := Procedure.bind "CA:60562" (Procedure.venue "60561(a)")
  ⟨"CA:60562@RTC60562.199860958", "4e2bad34a4d17bd217bd3babcc4f2aae2a1a87c9c9a1bf3ccb95422da396b3a6"⟩
  [("CA:60562@RTC60562.199860958/0", "In any action brought pursuant to subdivision (a) of Section 60561, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_8172 := Procedure.bind "CA:8172" (Procedure.venue "8171(a)")
  ⟨"CA:8172@RTC8172.199860915", "d3db85d82ea036a896ac2340245ba6f921eb768ec491084018c8a0558c2720ec"⟩
  [("CA:8172@RTC8172.199860915/0", "In any action brought pursuant to subdivision (a) of Section 8171, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

def ca_9182 := Procedure.bind "CA:9182" (Procedure.venue "9181(a)")
  ⟨"CA:9182@RTC9182.199860920", "3ca700a1ad62fb6ac37441927b58084f6b2192a6ecb62015c1443a554b50693b"⟩
  [("CA:9182@RTC9182.199860920/0", "In any action brought pursuant to subdivision (a) of Section 9181, the court may, with the consent of the Attorney General, order a change in the place of trial.")]

private def p30354_6u0 := "(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology."
private def p30354_6u1 := "(b) Upon consent of the employer, the California Department of Tax and Fee Administration may provide service by electronic transmission or other electronic technology under this section."
private def p30354_6u2 := "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the California Department of Tax and Fee Administration may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology."
private def p30354_6u3 := "(d) This section shall apply in the same manner and with the same force and effect and to the full extent as if this section had been incorporated in full into Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure."
private def p30354_6u4 := "(e) This section shall apply to notices served or provided on or after the effective date of the act adding this section."
def ca_30354_6 := Procedure.bind "CA:30354.6" (Procedure.withholding)
  ⟨"CA:30354.6@RTC30354.6.20235116", "9cab47e9feda394dc11b0aa230798e05d30c0fd512818f689bd2559f665fb0f3"⟩
  [("CA:30354.6@RTC30354.6.20235116/0", p30354_6u0),
   ("CA:30354.6@RTC30354.6.20235116/1", p30354_6u1),
   ("CA:30354.6@RTC30354.6.20235116/2", p30354_6u2),
   ("CA:30354.6@RTC30354.6.20235116/3", p30354_6u3),
   ("CA:30354.6@RTC30354.6.20235116/4", p30354_6u4)]

def ca_32387_1 := Procedure.bind "CA:32387.1" (Procedure.withholding)
  ⟨"CA:32387.1@RTC32387.1.20235118", "824d4605377cde56602ebb0af7a0478196f3cf74276cb5db254d773a73da79c0"⟩
  [("CA:32387.1@RTC32387.1.20235118/0", "(a) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, and 706.105 of the Code of Civil Procedure, the board may serve earnings withholding orders for taxes and any other notice or document required to be served or provided in connection with an earnings withholding order for taxes according to Article 4 (commencing with Section 706.070) of Chapter 5 of Division 2 of Title 9 of Part 2 of the Code of Civil Procedure to government and private employers by electronic transmission or other electronic technology."),
   ("CA:32387.1@RTC32387.1.20235118/1", "(b) Upon consent of the employer, the board may provide service by electronic transmission or other electronic technology under this section."),
   ("CA:32387.1@RTC32387.1.20235118/2", "(c) Notwithstanding Sections 706.071, 706.073, 706.080, 706.101, 706.125, and 706.126 of the Code of Civil Procedure, the board may receive the employer’s return, as described in Section 706.126 of the Code of Civil Procedure, by electronic transmission or other electronic technology."),
   ("CA:32387.1@RTC32387.1.20235118/3", p30354_6u3),
   ("CA:32387.1@RTC32387.1.20235118/4", p30354_6u4)]

def ca_38578 := Procedure.bind "CA:38578" (Procedure.withholding)
  ⟨"CA:38578@RTC38578.202351116", "ac8c4bc451ec350bfd63c589b989725c94ce26cb8b8703fce4d0be9f3be10393"⟩
  [("CA:38578@RTC38578.202351116/0", p30354_6u0),
   ("CA:38578@RTC38578.202351116/1", p30354_6u1),
   ("CA:38578@RTC38578.202351116/2", p30354_6u2),
   ("CA:38578@RTC38578.202351116/3", p30354_6u3),
   ("CA:38578@RTC38578.202351116/4", p30354_6u4)]

def ca_40169 := Procedure.bind "CA:40169" (Procedure.withholding)
  ⟨"CA:40169@RTC40169.202351117", "02f8bfe5ea2372ae6fc57f81c8b38e105a8dc95943efdee412c5dcc1374627ff"⟩
  [("CA:40169@RTC40169.202351117/0", p30354_6u0),
   ("CA:40169@RTC40169.202351117/1", p30354_6u1),
   ("CA:40169@RTC40169.202351117/2", p30354_6u2),
   ("CA:40169@RTC40169.202351117/3", p30354_6u3),
   ("CA:40169@RTC40169.202351117/4", p30354_6u4)]

def ca_41127_9 := Procedure.bind "CA:41127.9" (Procedure.withholding)
  ⟨"CA:41127.9@RTC41127.9.202351123", "20900835695f306e1a3f018f28dad7302b0d76ac8bab7c02666b6cadfd9d621f"⟩
  [("CA:41127.9@RTC41127.9.202351123/0", p30354_6u0),
   ("CA:41127.9@RTC41127.9.202351123/1", p30354_6u1),
   ("CA:41127.9@RTC41127.9.202351123/2", p30354_6u2),
   ("CA:41127.9@RTC41127.9.202351123/3", p30354_6u3),
   ("CA:41127.9@RTC41127.9.202351123/4", p30354_6u4)]

def ca_43450 := Procedure.bind "CA:43450" (Procedure.withholding)
  ⟨"CA:43450@RTC43450.202351127", "935814bcc1a056366de63bb3b0ef31ee863a2f7b238740fa24a3a3fa9f962968"⟩
  [("CA:43450@RTC43450.202351127/0", p30354_6u0),
   ("CA:43450@RTC43450.202351127/1", p30354_6u1),
   ("CA:43450@RTC43450.202351127/2", p30354_6u2),
   ("CA:43450@RTC43450.202351127/3", p30354_6u3),
   ("CA:43450@RTC43450.202351127/4", p30354_6u4)]

def ca_45611 := Procedure.bind "CA:45611" (Procedure.withholding)
  ⟨"CA:45611@RTC45611.202351129", "ab63f38275698443db55271c93d1fb2d2f5a2ecfbb6fe4966d2ec6a979b326c2"⟩
  [("CA:45611@RTC45611.202351129/0", p30354_6u0),
   ("CA:45611@RTC45611.202351129/1", p30354_6u1),
   ("CA:45611@RTC45611.202351129/2", p30354_6u2),
   ("CA:45611@RTC45611.202351129/3", p30354_6u3),
   ("CA:45611@RTC45611.202351129/4", p30354_6u4)]

def ca_46467 := Procedure.bind "CA:46467" (Procedure.withholding)
  ⟨"CA:46467@RTC46467.202351131", "773609cc3b421ebde8bb3e1cd3cc34808ea9bfa40d1b3cbf5040d0cc397a1546"⟩
  [("CA:46467@RTC46467.202351131/0", p30354_6u0),
   ("CA:46467@RTC46467.202351131/1", p30354_6u1),
   ("CA:46467@RTC46467.202351131/2", p30354_6u2),
   ("CA:46467@RTC46467.202351131/3", p30354_6u3),
   ("CA:46467@RTC46467.202351131/4", p30354_6u4)]

def ca_50138_9 := Procedure.bind "CA:50138.9" (Procedure.withholding)
  ⟨"CA:50138.9@RTC50138.9.202351133", "a6e7f91e1c64c68ec7f9265921b5ef3ec395bccdf1cc145c5e3a1b6609bad011"⟩
  [("CA:50138.9@RTC50138.9.202351133/0", p30354_6u0),
   ("CA:50138.9@RTC50138.9.202351133/1", p30354_6u1),
   ("CA:50138.9@RTC50138.9.202351133/2", p30354_6u2),
   ("CA:50138.9@RTC50138.9.202351133/3", p30354_6u3),
   ("CA:50138.9@RTC50138.9.202351133/4", p30354_6u4)]

def ca_55212 := Procedure.bind "CA:55212" (Procedure.withholding)
  ⟨"CA:55212@RTC55212.202351136", "f0650dfb4a42b9b270b22f995d4abe03f5841334c756624f2ad8e85b66e8f527"⟩
  [("CA:55212@RTC55212.202351136/0", p30354_6u0),
   ("CA:55212@RTC55212.202351136/1", p30354_6u1),
   ("CA:55212@RTC55212.202351136/2", p30354_6u2),
   ("CA:55212@RTC55212.202351136/3", p30354_6u3),
   ("CA:55212@RTC55212.202351136/4", p30354_6u4)]

def ca_60496 := Procedure.bind "CA:60496" (Procedure.withholding)
  ⟨"CA:60496@RTC60496.202351139", "1940c05a6e27d4d1957626ccee1eb690c153d5588e4c55987ec6932b84fb9b7c"⟩
  [("CA:60496@RTC60496.202351139/0", p30354_6u0),
   ("CA:60496@RTC60496.202351139/1", p30354_6u1),
   ("CA:60496@RTC60496.202351139/2", p30354_6u2),
   ("CA:60496@RTC60496.202351139/3", p30354_6u3),
   ("CA:60496@RTC60496.202351139/4", p30354_6u4)]

def ca_6834 := Procedure.bind "CA:6834" (Procedure.withholding)
  ⟨"CA:6834@RTC6834.20235112", "5887caafab6090fdfe180748c2c81581f693217cdf8772abbce8917d58be6c18"⟩
  [("CA:6834@RTC6834.20235112/0", p30354_6u0),
   ("CA:6834@RTC6834.20235112/1", p30354_6u1),
   ("CA:6834@RTC6834.20235112/2", p30354_6u2),
   ("CA:6834@RTC6834.20235112/3", p30354_6u3),
   ("CA:6834@RTC6834.20235112/4", p30354_6u4)]

def ca_9036 := Procedure.bind "CA:9036" (Procedure.withholding)
  ⟨"CA:9036@RTC9036.20235114", "2eb7a9b4f4c826fe5e4fda182a8318e04db0ce42e3fc369405bafdab19d0dcb8"⟩
  [("CA:9036@RTC9036.20235114/0", p30354_6u0),
   ("CA:9036@RTC9036.20235114/1", p30354_6u1),
   ("CA:9036@RTC9036.20235114/2", p30354_6u2),
   ("CA:9036@RTC9036.20235114/3", p30354_6u3),
   ("CA:9036@RTC9036.20235114/4", p30354_6u4)]

def ca_30208 := Procedure.bind "CA:30208" (Procedure.writtenWaiver "30207")
  ⟨"CA:30208@RTC30208.202449937", "ac2abf1be56ea24bf59bcec03493e4024d8cdf472ee26523aed8d238a10607ba"⟩
  [("CA:30208@RTC30208.202449937/0", "If before the expiration of the time prescribed in Section 30207 for serving a notice of deficiency determination the taxpayer has consented in writing to the service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.")]

def ca_38419 := Procedure.bind "CA:38419" (Procedure.writtenWaiver "38417")
  ⟨"CA:38419@RTC38419.202449958", "5d8bef0757f242174b5acce157d3b8e3c696da7af3e627e0f6dc1d1b2ce92538"⟩
  [("CA:38419@RTC38419.202449958/0", "If before the expiration of the time prescribed in Section 38417 for serving a notice of deficiency determination the taxpayer has consented in writing to the service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.")]

def ca_43204 := Procedure.bind "CA:43204" (Procedure.writtenWaiver "43202")
  ⟨"CA:43204@RTC43204.202449983", "923a2efaf283ae5814c042021653d05aafd10389c83b0abe5b49e4f1d9fd5a3f"⟩
  [("CA:43204@RTC43204.202449983/0", "If before the expiration of the time prescribed in Section 43202 for serving a notice of deficiency determination the taxpayer has consented in writing to service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.")]

def ca_6488 := Procedure.bind "CA:6488" (Procedure.writtenWaiver "6487")
  ⟨"CA:6488@RTC6488.20244999", "27fcf4ea9075d6c2d9826dbbdaafa965f689081b12b8fa497f98c48190197a6b"⟩
  [("CA:6488@RTC6488.20244999/0", "If before the expiration of the time prescribed in Section 6487 for serving a notice of deficiency determination the taxpayer has consented in writing to service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.")]

def ca_8783 := Procedure.bind "CA:8783" (Procedure.writtenWaiver "8782")
  ⟨"CA:8783@RTC8783.202449925", "b63b173595d52b278cddbc8d0584ed2076a2c13fb66fd6670af8ad275db0e538"⟩
  [("CA:8783@RTC8783.202449925/0", "If before the expiration of the time prescribed in Section 8782 for serving a notice of deficiency determination the taxpayer has consented in writing to the service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon.")]

end TaxLaw.StateTexts
