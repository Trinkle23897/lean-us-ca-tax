import TaxLaw.Time
namespace Amendments
open TaxLaw.Time
def d0 : Checked :=
  ⟨⟨.yearStart,.after,⟨2025,12,31⟩⟩,"taxable years beginning","after",20251231,
   some false, some false, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a0 : Amendment := ⟨⟨"US:1/note/id8760d4cf-cef7-11f1-93b7-ecdb8f39b753/0", "d6ee3ede1a6f77fc0ffbe8b015d42554b716258cbbb2c219b5207b27115eef8e"⟩, "/us/pl/119/21/tVII/s70101/c", d0⟩
def d1 : Checked :=
  ⟨⟨.yearStart,.after,⟨2017,12,31⟩⟩,"taxable years beginning","after",20171231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1 : Amendment := ⟨⟨"US:1/note/id8760d4d1-cef7-11f1-93b7-ecdb8f39b753/0", "fb9d672124ec8f9e9fd6121afae06f79b8bec6d554d713b4d1393ed8d6dc44ba"⟩, "/us/pl/115/97/tI/s11001/c", d1⟩
def a2 : Amendment := ⟨⟨"US:1/note/id8760d4d1-cef7-11f1-93b7-ecdb8f39b753/1", "fb9d672124ec8f9e9fd6121afae06f79b8bec6d554d713b4d1393ed8d6dc44ba"⟩, "/us/pl/115/97/tI/s11002/e", d1⟩
def d2 : Checked :=
  ⟨⟨.yearStart,.after,⟨2012,12,31⟩⟩,"taxable years beginning","after",20121231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a3 : Amendment := ⟨⟨"US:1/note/id8760d4d3-cef7-11f1-93b7-ecdb8f39b753/0", "3d36519be7b1724aeb8ae99c0e6347149f718298a60f3c8f7fd6a19236e94188"⟩, "/us/pl/112/240/tI/s101/b/3", d2⟩
def d3 : Checked :=
  ⟨⟨.yearStart,.after,⟨2007,5,25⟩⟩,"taxable years beginning","after",20070525,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a4 : Amendment := ⟨⟨"US:1/note/id8760d4d5-cef7-11f1-93b7-ecdb8f39b753/0", "0bcb43e97b084995cb60c3957dc9ad366f7e036bd6a40ab5f53214c55dd45f48"⟩, "/us/pl/110/28/tVIII/s8241/c", d3⟩
def d4 : Checked :=
  ⟨⟨.yearStart,.after,⟨2005,12,31⟩⟩,"taxable years beginning","after",20051231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a5 : Amendment := ⟨⟨"US:1/note/id8760d4d6-cef7-11f1-93b7-ecdb8f39b753/0", "7f64540b33cdfdee421c76a14a622ebc4ba3f35d3934161542aada9c2098c78e"⟩, "/us/pl/109/222/tV/s510/d", d4⟩
def d5 : Checked :=
  ⟨⟨.yearStart,.after,⟨2003,12,31⟩⟩,"taxable years beginning","after",20031231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a6 : Amendment := ⟨⟨"US:1/note/id8760d4d7-cef7-11f1-93b7-ecdb8f39b753/1", "98a1fa6d972de0a0db5292f7168595ccbec25567385026ce765e0a43eb4f2fa1"⟩, "/us/pl/108/311/tI/s101/e", d5⟩
def d6 : Checked :=
  ⟨⟨.yearStart,.after,⟨2002,12,31⟩⟩,"taxable years beginning","after",20021231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a7 : Amendment := ⟨⟨"US:1/note/id8760d4d8-cef7-11f1-93b7-ecdb8f39b753/0", "0dd7bef096c63aaa78e30b75ceb158cc14d7b3274c1ca4b51162dd0fcde18d2e"⟩, "/us/pl/108/27/tI/s102/c", d6⟩
def a8 : Amendment := ⟨⟨"US:1/note/id8760d4d8-cef7-11f1-93b7-ecdb8f39b753/2", "0dd7bef096c63aaa78e30b75ceb158cc14d7b3274c1ca4b51162dd0fcde18d2e"⟩, "/us/pl/108/27/tI/s105/b", d6⟩
def a9 : Amendment := ⟨⟨"US:1/note/id876345d9-cef7-11f1-93b7-ecdb8f39b753/4", "b68350baac8eba5f0585d7d97d64883271589a4cc22fc9f405560da01487f78e"⟩, "/us/pl/108/27/tI/s103/b", d6⟩
def a10 : Amendment := ⟨⟨"US:1/note/id876345d9-cef7-11f1-93b7-ecdb8f39b753/5", "b68350baac8eba5f0585d7d97d64883271589a4cc22fc9f405560da01487f78e"⟩, "/us/pl/108/27/tI/s102/b/2", d6⟩
def d7 : Checked :=
  ⟨⟨.yearStart,.after,⟨1995,12,31⟩⟩,"taxable years beginning","after",19951231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a11 : Amendment := ⟨⟨"US:1/note/id876345dd-cef7-11f1-93b7-ecdb8f39b753/0", "4ada45ce36e40ea9222a4233909f92e22f4e2e90f8bfb623d2019fca647aba3e"⟩, "/us/pl/104/188/tI/s1704/m/4", d7⟩
def d8 : Checked :=
  ⟨⟨.yearStart,.after,⟨1992,12,31⟩⟩,"taxable years beginning","after",19921231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a12 : Amendment := ⟨⟨"US:1/note/id876345de-cef7-11f1-93b7-ecdb8f39b753/0", "c3365e1140c9d1697188a535f00f6ea6a0ba13b92d4a8bb81c8f816f0eeb1396"⟩, "/us/pl/103/66/tXIII/s13201/c", d8⟩
def a13 : Amendment := ⟨⟨"US:1/note/id876345de-cef7-11f1-93b7-ecdb8f39b753/1", "c3365e1140c9d1697188a535f00f6ea6a0ba13b92d4a8bb81c8f816f0eeb1396"⟩, "/us/pl/103/66/tXIII/s13202/c", d8⟩
def a14 : Amendment := ⟨⟨"US:1/note/id876345de-cef7-11f1-93b7-ecdb8f39b753/2", "c3365e1140c9d1697188a535f00f6ea6a0ba13b92d4a8bb81c8f816f0eeb1396"⟩, "/us/pl/103/66/tXIII/s13206/d/3", d8⟩
def d9 : Checked :=
  ⟨⟨.yearStart,.after,⟨1990,12,31⟩⟩,"taxable years beginning","after",19901231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a15 : Amendment := ⟨⟨"US:1/note/id876345df-cef7-11f1-93b7-ecdb8f39b753/0", "a5e321c9f7952646f5dc85cc0bdb0c8b24ea24b5099e8996bb5367fd7a237da9"⟩, "/us/pl/101/508/tXI/s11101/e", d9⟩
def a16 : Amendment := ⟨⟨"US:1/note/id876345df-cef7-11f1-93b7-ecdb8f39b753/1", "a5e321c9f7952646f5dc85cc0bdb0c8b24ea24b5099e8996bb5367fd7a237da9"⟩, "/us/pl/101/508/tXI/s11103/e", d9⟩
def a17 : Amendment := ⟨⟨"US:1/note/id876345df-cef7-11f1-93b7-ecdb8f39b753/2", "a5e321c9f7952646f5dc85cc0bdb0c8b24ea24b5099e8996bb5367fd7a237da9"⟩, "/us/pl/101/508/tXI/s11104/c", d9⟩
def d10 : Checked :=
  ⟨⟨.yearStart,.after,⟨1988,12,31⟩⟩,"taxable years beginning","after",19881231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a18 : Amendment := ⟨⟨"US:1/note/id876345e1-cef7-11f1-93b7-ecdb8f39b753/1", "4c8db4e2b23e92568e0aff940554cbdefd39425c6ce1800c677f8e930e231cb6"⟩, "/us/pl/100/647/tVI/s6006/b", d10⟩
def d11 : Checked :=
  ⟨⟨.yearStart,.after,⟨1986,12,31⟩⟩,"taxable years beginning","after",19861231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a19 : Amendment := ⟨⟨"US:1/note/id876345e2-cef7-11f1-93b7-ecdb8f39b753/1", "cb833ecad2134bfd87f8c5cbea01dfd153b2c723cbf4b8c2020d2a4b11c34f0c"⟩, "/us/pl/99/514/tIII/s302/b", d11⟩
def a20 : Amendment := ⟨⟨"US:1/note/id876345e2-cef7-11f1-93b7-ecdb8f39b753/2", "cb833ecad2134bfd87f8c5cbea01dfd153b2c723cbf4b8c2020d2a4b11c34f0c"⟩, "/us/pl/99/514/tXIV/s1411/c", d11⟩
def d12 : Checked :=
  ⟨⟨.yearStart,.after,⟨1984,12,31⟩⟩,"taxable years beginning","after",19841231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a21 : Amendment := ⟨⟨"US:1/note/id876345e4-cef7-11f1-93b7-ecdb8f39b753/1", "5e6537daef1808c76d210ebf6220d6a0a5dcba0285edb08f533b9d2fa7b61e47"⟩, "/us/pl/97/34/tI/s104/e", d12⟩
def d13 : Checked :=
  ⟨⟨.yearStart,.after,⟨1982,12,31⟩⟩,"taxable years beginning","after",19821231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a22 : Amendment := ⟨⟨"US:2/note/id876a4b46-cef7-11f1-93b7-ecdb8f39b753/0", "f7015f076310c8ae3d62975ea8e91921eb4120b22c6b19667524b7a5935044ea"⟩, "/us/pl/99/514/tXVII/s1708/b", d13⟩
def a23 : Amendment := ⟨⟨"US:2/note/id876a4b47-cef7-11f1-93b7-ecdb8f39b753/0", "e5540b34069f240eeb36920b8073be78a72864d99b5a181bb2be192f4f74eedc"⟩, "/us/pl/98/369/dA/tIV/s423/d", d12⟩
def d14 : Checked :=
  ⟨⟨.yearStart,.after,⟨1978,12,31⟩⟩,"taxable years beginning","after",19781231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a24 : Amendment := ⟨⟨"US:3/note/id876cbc61-cef7-11f1-93b7-ecdb8f39b753/0", "a350a97fd1ef5c1c084042897cb1a51caa06763db130599406f62507575dee9b"⟩, "/us/pl/95/600/tIV/s401/c", d14⟩
def a25 : Amendment := ⟨⟨"US:5/note/id876cbc7d-cef7-11f1-93b7-ecdb8f39b753/0", "f2839967250b77f93454dd032c0caf262c56d80f1b11772087bcda0d932cc1c5"⟩, "/us/pl/97/248/tII/s201/e/1", d13⟩
def d15 : Checked :=
  ⟨⟨.yearStart,.after,⟨2022,12,31⟩⟩,"taxable years beginning","after",20221231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a26 : Amendment := ⟨⟨"US:11/note/id876f2c92-cef7-11f1-93b7-ecdb8f39b753/0", "116d505bab5a56540e16987f6a355c699e97959963b38b4682c71a02dade4677"⟩, "/us/pl/117/169/tI/s10101/f", d15⟩
def a27 : Amendment := ⟨⟨"US:11/note/id876f2c93-cef7-11f1-93b7-ecdb8f39b753/0", "a0d1b7a600aa719467df52301d29813b3ee2bb9f533ce9161b6144ee75b8b6f2"⟩, "/us/pl/115/97/tI/s12001/c", d1⟩
def d16 : Checked :=
  ⟨⟨.yearStart,.after,⟨1987,12,31⟩⟩,"taxable years beginning","after",19871231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a28 : Amendment := ⟨⟨"US:11/note/id876f2c96-cef7-11f1-93b7-ecdb8f39b753/0", "1b0b9056b2a44036801af956782053dde3ffa9e6cf12357f6c7432529a52c7f2"⟩, "/us/pl/100/203/tX/s10224/b", d16⟩
def d17 : Checked :=
  ⟨⟨.yearStart,.after,⟨1981,12,31⟩⟩,"taxable years beginning","after",19811231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a29 : Amendment := ⟨⟨"US:11/note/id876f2c99-cef7-11f1-93b7-ecdb8f39b753/0", "4286bf0781ff9bdfc320530078d149d148a05715d048f24e3c77621f0526b365"⟩, "/us/pl/97/34/tII/s231/c", d17⟩
def a30 : Amendment := ⟨⟨"US:11/note/id876f2c9a-cef7-11f1-93b7-ecdb8f39b753/0", "f9638f4b75cf98ab24b369599eac27f025d37076c9bf7329acb5f5d16de0f4eb"⟩, "/us/pl/95/600/tIII/s301/c", d14⟩
def a31 : Amendment := ⟨⟨"US:21/note/id87717727-cef7-11f1-93b7-ecdb8f39b753/0", "d32cd0ced4b26f50dc18915c9e8d0a6de2218bbbf10d9fd38a5eb8457a7b5e06"⟩, "/us/pl/119/21/tVII/s70405/b", d0⟩
def d18 : Checked :=
  ⟨⟨.yearStart,.after,⟨2020,12,31⟩⟩,"taxable years beginning","after",20201231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a32 : Amendment := ⟨⟨"US:21/note/id87717728-cef7-11f1-93b7-ecdb8f39b753/0", "1c4aa114c9dc166c5c6f373d3b714883687e62e20dddf33a162c1286e2cf3f1d"⟩, "/us/pl/117/2/tIX/s9631/d", d18⟩
def a33 : Amendment := ⟨⟨"US:21/note/id8771772c-cef7-11f1-93b7-ecdb8f39b753/0", "2f9394ce53ac59a0a1104c3e8e396701ba1098e528e4fa050feb8cb39fb9d302"⟩, "/us/pl/107/16/tII/s204/c", d6⟩
def a34 : Amendment := ⟨⟨"US:21/note/id8771772e-cef7-11f1-93b7-ecdb8f39b753/0", "28dcb9d59b0a3ddf3a61e40d00addf6e6dfe3e597d48ce514550e8cb4fb661f8"⟩, "/us/pl/100/485/tVII/s703/d", d10⟩
def a35 : Amendment := ⟨⟨"US:21/note/id87717734-cef7-11f1-93b7-ecdb8f39b753/0", "52131fed76ff6d933f5365809a911444d15249a1ba4b5477264d457d4a4bd736"⟩, "/us/pl/95/600/tI/s121/b", d14⟩
def d19 : Checked :=
  ⟨⟨.yearStart,.after,⟨1963,12,31⟩⟩,"taxable years beginning","after",19631231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a36 : Amendment := ⟨⟨"US:22/note/id8773e767-cef7-11f1-93b7-ecdb8f39b753/1", "e6c823139b1491cc410d045df52945d6e5b02b6b078fd7282d0ae77c5bc1d12b"⟩, "/us/pl/88/272/tII/s202/b", d19⟩
def d20 : Checked :=
  ⟨⟨.yearStart,.after,⟨2024,12,31⟩⟩,"taxable years beginning","after",20241231,
   some false, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a37 : Amendment := ⟨⟨"US:23/note/id8773e7a7-cef7-11f1-93b7-ecdb8f39b753/0", "68f0175d4df6c80334c6071f82fe3cde1f710db6b9098c2e4f31d9c9a5c4b745"⟩, "/us/pl/119/21/tVII/s70402/d", d20⟩
def a38 : Amendment := ⟨⟨"US:23/note/id8773e7a7-cef7-11f1-93b7-ecdb8f39b753/1", "68f0175d4df6c80334c6071f82fe3cde1f710db6b9098c2e4f31d9c9a5c4b745"⟩, "/us/pl/119/21/tVII/s70403/b", d20⟩
def d21 : Checked :=
  ⟨⟨.yearStart,.after,⟨2011,12,31⟩⟩,"taxable years beginning","after",20111231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a39 : Amendment := ⟨⟨"US:23/note/id8773e7a9-cef7-11f1-93b7-ecdb8f39b753/0", "1789fadc6f7cba58bb15088c1612209e853d935ee37dc78b8ab9d6950a4ceb7a"⟩, "/us/pl/112/240/tI/s104/d", d21⟩
def d22 : Checked :=
  ⟨⟨.yearStart,.after,⟨1996,12,31⟩⟩,"taxable years beginning","after",19961231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a40 : Amendment := ⟨⟨"US:23/note/id877658b1-cef7-11f1-93b7-ecdb8f39b753/0", "12fbef859330a5e5524eb57146c9b5b9f16a81320440f3b8e0400205575edd9b"⟩, "/us/pl/104/188/tI/s1807/e", d22⟩
def a41 : Amendment := ⟨⟨"US:24/note/id8778a30f-cef7-11f1-93b7-ecdb8f39b753/0", "0c270611092c7379923965c9cbd19674b3accffebd38b06a1e9e791eae06b5d0"⟩, "/us/pl/119/21/tVII/s70104/f", d20⟩
def a42 : Amendment := ⟨⟨"US:24/note/id8778a310-cef7-11f1-93b7-ecdb8f39b753/0", "b39ce17d57f5a86cfaaaa3044625444c04debb11572e0e806d2cfc066e669ebc"⟩, "/us/pl/117/2/tIX/s9611/c/1", d18⟩
def a43 : Amendment := ⟨⟨"US:24/note/id8778a310-cef7-11f1-93b7-ecdb8f39b753/1", "b39ce17d57f5a86cfaaaa3044625444c04debb11572e0e806d2cfc066e669ebc"⟩, "/us/pl/117/2/tIX/s9612/b", d18⟩
def a44 : Amendment := ⟨⟨"US:24/note/id8778a312-cef7-11f1-93b7-ecdb8f39b753/0", "1926c1aae1598c27266b8cbae1d6ec13222379a3fb7dca9a7ae187768a8adc69"⟩, "/us/pl/115/97/tI/s11022/b", d1⟩
def d23 : Checked :=
  ⟨⟨.yearStart,.after,⟨2015,12,18⟩⟩,"taxable years beginning","after",20151218,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a45 : Amendment := ⟨⟨"US:24/note/id8778a313-cef7-11f1-93b7-ecdb8f39b753/0", "c66d84e0b8fc24f2f6976520057e71194664703285355b10a96a45b6338acd0f"⟩, "/us/pl/114/113/dQ/tI/s101/c", d23⟩
def d24 : Checked :=
  ⟨⟨.yearStart,.after,⟨2015,12,31⟩⟩,"taxable years beginning","after",20151231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a46 : Amendment := ⟨⟨"US:24/note/id8778a313-cef7-11f1-93b7-ecdb8f39b753/2", "c66d84e0b8fc24f2f6976520057e71194664703285355b10a96a45b6338acd0f"⟩, "/us/pl/114/113/dQ/tII/s208/c", d24⟩
def d25 : Checked :=
  ⟨⟨.yearStart,.after,⟨2014,12,31⟩⟩,"taxable years beginning","after",20141231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a47 : Amendment := ⟨⟨"US:24/note/id8778a313-cef7-11f1-93b7-ecdb8f39b753/3", "c66d84e0b8fc24f2f6976520057e71194664703285355b10a96a45b6338acd0f"⟩, "/us/pl/114/27/tVIII/s807/b", d25⟩
def d26 : Checked :=
  ⟨⟨.yearStart,.after,⟨2010,12,31⟩⟩,"taxable years beginning","after",20101231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a48 : Amendment := ⟨⟨"US:24/note/id8778a316-cef7-11f1-93b7-ecdb8f39b753/0", "e5e529d9874bbcedef8fd692cc2ff24e3600ae8bc06f90966f87328d3e6784e1"⟩, "/us/pl/111/312/tI/s103/d", d26⟩
def d27 : Checked :=
  ⟨⟨.yearStart,.after,⟨2008,12,31⟩⟩,"taxable years beginning","after",20081231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a49 : Amendment := ⟨⟨"US:24/note/id8778a317-cef7-11f1-93b7-ecdb8f39b753/0", "56970bd2de565f7ad66dcaf20443813a1a54ffcb12366368a2ea4c790eaabf81"⟩, "/us/pl/111/5/dB/tI/s1003/b", d27⟩
def a50 : Amendment := ⟨⟨"US:24/note/id8778a317-cef7-11f1-93b7-ecdb8f39b753/1", "56970bd2de565f7ad66dcaf20443813a1a54ffcb12366368a2ea4c790eaabf81"⟩, "/us/pl/111/5/dB/tI/s1004/d", d27⟩
def a51 : Amendment := ⟨⟨"US:24/note/id8778a317-cef7-11f1-93b7-ecdb8f39b753/5", "56970bd2de565f7ad66dcaf20443813a1a54ffcb12366368a2ea4c790eaabf81"⟩, "/us/pl/111/5/dB/tI/s1144/c", d27⟩
def a52 : Amendment := ⟨⟨"US:24/note/id8778a318-cef7-11f1-93b7-ecdb8f39b753/0", "76280d728885c4568e4e5d2cb0c25196695dc989b53e5ef656dfbfd7b2158c76"⟩, "/us/pl/110/351/tV/s501/d", d27⟩
def d28 : Checked :=
  ⟨⟨.yearStart,.after,⟨2007,12,31⟩⟩,"taxable years beginning","after",20071231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a53 : Amendment := ⟨⟨"US:24/note/id8778a318-cef7-11f1-93b7-ecdb8f39b753/2", "76280d728885c4568e4e5d2cb0c25196695dc989b53e5ef656dfbfd7b2158c76"⟩, "/us/pl/110/343/dC/tV/s501/b", d28⟩
def a54 : Amendment := ⟨⟨"US:24/note/id8778a31b-cef7-11f1-93b7-ecdb8f39b753/0", "1ae5ecc0b67ceb77d541999a037f67b68e0e328c7bd3578df839d1a874ced6bb"⟩, "/us/pl/108/311/tI/s102/b", d5⟩
def a55 : Amendment := ⟨⟨"US:24/note/id8778a31b-cef7-11f1-93b7-ecdb8f39b753/1", "1ae5ecc0b67ceb77d541999a037f67b68e0e328c7bd3578df839d1a874ced6bb"⟩, "/us/pl/108/311/tI/s104/c/1", d5⟩
def d29 : Checked :=
  ⟨⟨.yearStart,.after,⟨2001,12,31⟩⟩,"taxable years beginning","after",20011231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a56 : Amendment := ⟨⟨"US:24/note/id8778a31e-cef7-11f1-93b7-ecdb8f39b753/2", "e3f26d20addad2a19293c659474c59d9b2fabbebd608692ad6f339ee3ec56774"⟩, "/us/pl/107/16/tVI/s618/d", d29⟩
def d30 : Checked :=
  ⟨⟨.yearStart,.after,⟨1998,12,31⟩⟩,"taxable years beginning","after",19981231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a57 : Amendment := ⟨⟨"US:24/note/id8778a31f-cef7-11f1-93b7-ecdb8f39b753/0", "af9a1c44ccac6bfaa0b6a7f3e218ad933dd8640b4a770f36c08ee76f307f96ec"⟩, "/us/pl/106/170/tV/s501/c", d30⟩
def d31 : Checked :=
  ⟨⟨.yearStart,.after,⟨1997,12,31⟩⟩,"taxable years beginning","after",19971231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a58 : Amendment := ⟨⟨"US:24/note/id8778a320-cef7-11f1-93b7-ecdb8f39b753/0", "b9f55b3ff1bc73a12e7bb3d95d14387dc0fe0df70ddb1ed718cc6bd30edf64d7"⟩, "/us/pl/105/277/dJ/tII/s2001/c", d31⟩
def a59 : Amendment := ⟨⟨"US:24/note/id8778a321-cef7-11f1-93b7-ecdb8f39b753/0", "76423baa94b3b71e10d1660a867ffa698f535253589154b9606a2e4713211298"⟩, "/us/pl/105/34/tI/s101/e", d31⟩
def a60 : Amendment := ⟨⟨"US:25A/note/id877d5dde-cef7-11f1-93b7-ecdb8f39b753/0", "6e912c874c4d7db59466efb08209eea66e577ccc607f0869732ebeff8c4ba3f2"⟩, "/us/pl/119/21/tVII/s70606/c", d0⟩
def a61 : Amendment := ⟨⟨"US:25A/note/id877d5ddf-cef7-11f1-93b7-ecdb8f39b753/0", "51dd590394377946e83092ae56aa1b32b0cfb4cbe900b381d380188971aa3447"⟩, "/us/pl/116/260/dEE/tI/s104/c", d18⟩
def a62 : Amendment := ⟨⟨"US:25A/note/id877d5de2-cef7-11f1-93b7-ecdb8f39b753/0", "8d09457ee8916eee6fd349a9447b0cfd789b831079d010af87c6d1739df76fd9"⟩, "/us/pl/114/113/dQ/tI/s102/c", d23⟩
def a63 : Amendment := ⟨⟨"US:25A/note/id877d5de2-cef7-11f1-93b7-ecdb8f39b753/2", "8d09457ee8916eee6fd349a9447b0cfd789b831079d010af87c6d1739df76fd9"⟩, "/us/pl/114/113/dQ/tII/s211/c/1", d24⟩
def d32 : Checked :=
  ⟨⟨.yearStart,.after,⟨2015,6,29⟩⟩,"taxable years beginning","after",20150629,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a64 : Amendment := ⟨⟨"US:25A/note/id877d5de2-cef7-11f1-93b7-ecdb8f39b753/3", "8d09457ee8916eee6fd349a9447b0cfd789b831079d010af87c6d1739df76fd9"⟩, "/us/pl/114/27/tVIII/s804/d", d32⟩
def a65 : Amendment := ⟨⟨"US:25A/note/id877d5de7-cef7-11f1-93b7-ecdb8f39b753/0", "392d9e6c3b2b1fdcd1f85ba9ee4188d14592739e86d5c79c90ffb2ce41ae6eb6"⟩, "/us/pl/107/16/tIV/s401/h", d29⟩
def d33 : Checked :=
  ⟨⟨.yearStart,.after,⟨2026,12,31⟩⟩,"taxable years beginning","after",20261231,
   some false, some false, some false, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a66 : Amendment := ⟨⟨"US:25B/note/id877d5e1a-cef7-11f1-93b7-ecdb8f39b753/1", "9c208e8fce9719789e9772b2f59aaaaf6162f143298fa9224e0be01fba360603"⟩, "/us/pl/119/21/tVII/s70116/b/2", d33⟩
def d34 : Checked :=
  ⟨⟨.yearStart,.after,⟨2017,12,22⟩⟩,"taxable years beginning","after",20171222,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a67 : Amendment := ⟨⟨"US:25B/note/id877d5e1e-cef7-11f1-93b7-ecdb8f39b753/0", "5eb22989c8b006935a6a0cd3b0dee968693892c3e8b91c4e955f201f42b3e2aa"⟩, "/us/pl/115/97/tI/s11024/c", d34⟩
def d35 : Checked :=
  ⟨⟨.service,.after,⟨2020,12,31⟩⟩,"property placed in service","after",20201231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a68 : Amendment := ⟨⟨"US:25C/note/id877fce7d-cef7-11f1-93b7-ecdb8f39b753/0", "cee3937765467f919bcf6ceb28e6dffa4131fb696c055f81991a749fd72bc361"⟩, "/us/pl/116/260/dEE/tI/s141/b", d35⟩
def d36 : Checked :=
  ⟨⟨.service,.after,⟨2017,12,31⟩⟩,"property placed in service","after",20171231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a69 : Amendment := ⟨⟨"US:25C/note/id877fce7e-cef7-11f1-93b7-ecdb8f39b753/0", "1b92b65aa666e96da82b13248ae7aa339136e12b702c9b3e2d2813a3b91902c9"⟩, "/us/pl/116/94/dQ/tI/s123/c", d36⟩
def d37 : Checked :=
  ⟨⟨.service,.after,⟨2016,12,31⟩⟩,"property placed in service","after",20161231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a70 : Amendment := ⟨⟨"US:25C/note/id877fce7f-cef7-11f1-93b7-ecdb8f39b753/0", "f030ab3c050e2d3fff6928c7d7fbd8d16e315e433966b17749d653f8334e7542"⟩, "/us/pl/115/123/dD/tI/s40401/b", d37⟩
def d38 : Checked :=
  ⟨⟨.service,.after,⟨2013,12,31⟩⟩,"property placed in service","after",20131231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a71 : Amendment := ⟨⟨"US:25C/note/id877fce81-cef7-11f1-93b7-ecdb8f39b753/0", "56d95fda52e27ab88d688cde42b5eedc506994a4bfff5ca8b8f50c3a0c0c7fa4"⟩, "/us/pl/113/295/dA/tI/s151/b", d38⟩
def d39 : Checked :=
  ⟨⟨.service,.after,⟨2011,12,31⟩⟩,"property placed in service","after",20111231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a72 : Amendment := ⟨⟨"US:25C/note/id877fce82-cef7-11f1-93b7-ecdb8f39b753/0", "e91ad472c49a542fff860bad8c3f3ac1b48a0e6cb76bf50fb6310674c98f7e26"⟩, "/us/pl/112/240/tIV/s401/b", d39⟩
def d40 : Checked :=
  ⟨⟨.service,.after,⟨2010,12,31⟩⟩,"property placed in service","after",20101231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a73 : Amendment := ⟨⟨"US:25C/note/id877fce83-cef7-11f1-93b7-ecdb8f39b753/0", "1e0a6b0965dbcada5b7358d39dcbb935b23f47b6dfe172e98a26cb9d87034588"⟩, "/us/pl/111/312/tVII/s710/c", d40⟩
def d41 : Checked :=
  ⟨⟨.service,.after,⟨2005,12,31⟩⟩,"property placed in service","after",20051231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a74 : Amendment := ⟨⟨"US:25C/note/id877fce86-cef7-11f1-93b7-ecdb8f39b753/0", "2863c6054add72d61155d87dac1c3f937291f79b0f44d8b9abafc75b1aa9061f"⟩, "/us/pl/109/58/tXIII/s1333/c", d41⟩
def a75 : Amendment := ⟨⟨"US:25D/note/id87823fbf-cef7-11f1-93b7-ecdb8f39b753/0", "613f711bfde475bf0f3fac4802c5d2290bd18981a2f5ad7638e54f7fe832ace7"⟩, "/us/pl/116/260/dEE/tI/s148/c/1", d35⟩
def a76 : Amendment := ⟨⟨"US:25D/note/id87823fc0-cef7-11f1-93b7-ecdb8f39b753/0", "1a544b03fa54c7e0f1adad6c97b689f3f076fc4e288562d5ff909e35edb030e7"⟩, "/us/pl/115/123/dD/tI/s40402/c", d37⟩
def a77 : Amendment := ⟨⟨"US:25D/note/id87823fc3-cef7-11f1-93b7-ecdb8f39b753/0", "d1778234ee8fecb5fa44a5312f7a5e0e7cb8207d78df851eb350e0461c4c0c69"⟩, "/us/pl/111/5/dB/tI/s1122/b", d27⟩
def d42 : Checked :=
  ⟨⟨.yearStart,.after,⟨2009,12,31⟩⟩,"taxable years beginning","after",20091231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a78 : Amendment := ⟨⟨"US:26/note/id87848943-cef7-11f1-93b7-ecdb8f39b753/0", "4ba7cb714e214b1eadde9476b08d864c16561e4b353a84cdefb761edc4cf1ff6"⟩, "/us/pl/111/312/tII/s202/b", d42⟩
def a79 : Amendment := ⟨⟨"US:26/note/id87848944-cef7-11f1-93b7-ecdb8f39b753/0", "989616272b4946a5c6c04f3e05c5288498dc8ca29a958f6cf874db53d7562e49"⟩, "/us/pl/111/5/dB/tI/s1011/b", d27⟩
def a80 : Amendment := ⟨⟨"US:26/note/id87848945-cef7-11f1-93b7-ecdb8f39b753/0", "0a5049bdba685413f0d4b75a04d34e1d4b9d3cb8974c1e71238c0eef8436c5f0"⟩, "/us/pl/110/343/dC/tI/s101/b", d28⟩
def d43 : Checked :=
  ⟨⟨.yearStart,.after,⟨2006,12,31⟩⟩,"taxable years beginning","after",20061231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a81 : Amendment := ⟨⟨"US:26/note/id87848946-cef7-11f1-93b7-ecdb8f39b753/0", "542826e07a2a1dd5eccde92cbc2bdc87a4f302444f8bd287caf2e772ab47b68b"⟩, "/us/pl/110/166/s3/b", d43⟩
def a82 : Amendment := ⟨⟨"US:26/note/id87848947-cef7-11f1-93b7-ecdb8f39b753/0", "d873b49505f01ede797db0a64379cecea3cc717bf0e45e65f6683fa7bcbe1c67"⟩, "/us/pl/109/222/tIII/s302/b", d4⟩
def a83 : Amendment := ⟨⟨"US:26/note/id87848949-cef7-11f1-93b7-ecdb8f39b753/0", "44b67430ecf982cc5f3acb8cce9a9b4e3b61615c0d04bead1a3c448e6b113382"⟩, "/us/pl/108/311/tIII/s312/c", d5⟩
def a84 : Amendment := ⟨⟨"US:26/note/id8784894a-cef7-11f1-93b7-ecdb8f39b753/1", "052e02b8bfa748836c5596b1cddd08ef710ec7edd1bfd4803715fc6ac9173b94"⟩, "/us/pl/107/147/tVI/s601/c", d29⟩
def a85 : Amendment := ⟨⟨"US:26/note/id8784894e-cef7-11f1-93b7-ecdb8f39b753/0", "6ed83965ad895128beff95d958fff1b7f2e3685056d683a187c5972f8852ac6a"⟩, "/us/pl/105/34/tII/s213/f", d31⟩
def a86 : Amendment := ⟨⟨"US:26/note/id87848952-cef7-11f1-93b7-ecdb8f39b753/0", "b4a73849eec1bf392d14ce03afd6d540c3faf337327b5d1620f6a5701e70bee2"⟩, "/us/pl/99/499/tV/s516/c", d11⟩
def d44 : Checked :=
  ⟨⟨.service,.after,⟨2009,2,17⟩⟩,"property placed in service","after",20090217,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a87 : Amendment := ⟨⟨"US:30B/note/id8786fb27-cef7-11f1-93b7-ecdb8f39b753/1", "20f5c13ed40b085b40c0d0598d158a434a97d2161859350af9a6230c503e3ddf"⟩, "/us/pl/111/5/dB/tI/s1143/d", d44⟩
def a88 : Amendment := ⟨⟨"US:30C/note/id87896b6d-cef7-11f1-93b7-ecdb8f39b753/0", "e2f873215b3739e0dff6696f1377c3e78104a4e8e4e3e0ebf74200e344758373"⟩, "/us/pl/116/260/dEE/tI/s143/b", d35⟩
def a89 : Amendment := ⟨⟨"US:30C/note/id87896b6e-cef7-11f1-93b7-ecdb8f39b753/0", "0c44e436c72bc0c144e35c40dae98d26aa44b2b8d0c4faa9d2bc01e62284da4b"⟩, "/us/pl/116/94/dQ/tI/s125/b", d36⟩
def a90 : Amendment := ⟨⟨"US:30C/note/id87896b6f-cef7-11f1-93b7-ecdb8f39b753/0", "fd3f2ce6b3f42dc70fafcca98b606b37edcaa184baffd6096dc173daaec9d18e"⟩, "/us/pl/115/123/dD/tI/s40404/b", d37⟩
def d45 : Checked :=
  ⟨⟨.service,.after,⟨2014,12,31⟩⟩,"property placed in service","after",20141231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a91 : Amendment := ⟨⟨"US:30C/note/id87896b70-cef7-11f1-93b7-ecdb8f39b753/0", "f0dfb3e60a15d455924f424c0714d97f00d2996d34134b918bf8d2872c4f96e4"⟩, "/us/pl/114/113/dQ/tI/s182/b", d45⟩
def a92 : Amendment := ⟨⟨"US:30C/note/id87896b71-cef7-11f1-93b7-ecdb8f39b753/0", "1293eada8184c2a893b71ed93230fcffa1dd25f5f154e3b97ec3c9e32fe3cc85"⟩, "/us/pl/113/295/dA/tI/s161/b", d38⟩
def a93 : Amendment := ⟨⟨"US:30C/note/id87896b72-cef7-11f1-93b7-ecdb8f39b753/0", "254f16e8aba83549719945e33455f93c1162e490fd1d52ac12eae4440d1d0f78"⟩, "/us/pl/112/240/tIV/s402/b", d39⟩
def a94 : Amendment := ⟨⟨"US:30C/note/id87896b73-cef7-11f1-93b7-ecdb8f39b753/0", "3eed8318f83f3e5544be0733767b5eb58501e21cc6bae8f6c596fe962a67fec8"⟩, "/us/pl/111/312/tVII/s711/b", d40⟩
def a95 : Amendment := ⟨⟨"US:30C/note/id87896b74-cef7-11f1-93b7-ecdb8f39b753/0", "bc35fed150c10c80c26bcd2975fd5c23611cd369979f142581db51f7d6767de3"⟩, "/us/pl/111/5/dB/tI/s1123/b", d27⟩
def a96 : Amendment := ⟨⟨"US:32/note/id878e2686-cef7-11f1-93b7-ecdb8f39b753/0", "8ea3626222ffc590fb18ea6ee60142002ae2687f88d057ff4c2770253e1aed5c"⟩, "/us/pl/117/2/tIX/s9621/c", d18⟩
def a97 : Amendment := ⟨⟨"US:32/note/id878e2686-cef7-11f1-93b7-ecdb8f39b753/1", "8ea3626222ffc590fb18ea6ee60142002ae2687f88d057ff4c2770253e1aed5c"⟩, "/us/pl/117/2/tIX/s9622/b", d18⟩
def a98 : Amendment := ⟨⟨"US:32/note/id878e2686-cef7-11f1-93b7-ecdb8f39b753/2", "8ea3626222ffc590fb18ea6ee60142002ae2687f88d057ff4c2770253e1aed5c"⟩, "/us/pl/117/2/tIX/s9623/c", d18⟩
def a99 : Amendment := ⟨⟨"US:32/note/id878e2686-cef7-11f1-93b7-ecdb8f39b753/3", "8ea3626222ffc590fb18ea6ee60142002ae2687f88d057ff4c2770253e1aed5c"⟩, "/us/pl/117/2/tIX/s9624/c", d18⟩
def a100 : Amendment := ⟨⟨"US:32/note/id87907079-cef7-11f1-93b7-ecdb8f39b753/0", "780f1e158dc64414d23cf06abca07863c469e75d396a1316b1faced94ea6f3d5"⟩, "/us/pl/114/113/dQ/tI/s103/d", d24⟩
def a101 : Amendment := ⟨⟨"US:32/note/id8790707d-cef7-11f1-93b7-ecdb8f39b753/0", "0b43d572eca2345babbd4ea5f07aea158272141e23092fac26ab70a132b53932"⟩, "/us/pl/111/5/dB/tI/s1002/b", d27⟩
def d46 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2007,12,31⟩⟩,"taxable years ending","after",20071231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a102 : Amendment := ⟨⟨"US:32/note/id8790707e-cef7-11f1-93b7-ecdb8f39b753/0", "e22e5e0a24df538e0c1ba149c7ba5f4ea57205d2f241e3dc349bcc2e1b8f1ed9"⟩, "/us/pl/110/245/tI/s102/d", d46⟩
def a103 : Amendment := ⟨⟨"US:32/note/id8790707f-cef7-11f1-93b7-ecdb8f39b753/0", "d0d495e66c49106cf58525ea048a6238829d909962f8120ac04c6b43767411a2"⟩, "/us/pl/109/432/dA/tI/s106/b", d43⟩
def a104 : Amendment := ⟨⟨"US:32/note/id87907080-cef7-11f1-93b7-ecdb8f39b753/0", "9b62840dfd7c54bfe8ab18683390992d0b0b67101d0912ddbd0f058beac41d63"⟩, "/us/pl/109/135/tIII/s302/b", d4⟩
def d47 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2004,10,4⟩⟩,"taxable years ending","after",20041004,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a105 : Amendment := ⟨⟨"US:32/note/id87907081-cef7-11f1-93b7-ecdb8f39b753/1", "18accd4f266eafdb35e51916fa785ffb0ce039d4e6d52d5802e57d5069df1a4b"⟩, "/us/pl/108/311/tI/s104/c/2", d47⟩
def d48 : Checked :=
  ⟨⟨.yearStart,.after,⟨1999,12,31⟩⟩,"taxable years beginning","after",19991231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a106 : Amendment := ⟨⟨"US:32/note/id87907084-cef7-11f1-93b7-ecdb8f39b753/0", "5d25ba29e9b97f010c277283905d08db4522315da929c6bfd1933781571043a8"⟩, "/us/pl/106/170/tIV/s412/b", d48⟩
def a107 : Amendment := ⟨⟨"US:32/note/id87907088-cef7-11f1-93b7-ecdb8f39b753/0", "9eb691a9ea802220b61892f1e77d1c2baeb663ef0f439f0f9aa5e1e0b92f7efc"⟩, "/us/pl/104/7/s4/b", d7⟩
def d49 : Checked :=
  ⟨⟨.yearStart,.after,⟨1994,12,31⟩⟩,"taxable years beginning","after",19941231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a108 : Amendment := ⟨⟨"US:32/note/id87907089-cef7-11f1-93b7-ecdb8f39b753/0", "5264efdd856ef52898f8f216d05d70390f18b2f4b53e4066a89c95ec5b0474f4"⟩, "/us/pl/103/465/tVII/s721/d/1", d49⟩
def a109 : Amendment := ⟨⟨"US:32/note/id87907089-cef7-11f1-93b7-ecdb8f39b753/1", "5264efdd856ef52898f8f216d05d70390f18b2f4b53e4066a89c95ec5b0474f4"⟩, "/us/pl/103/465/tVII/s722/b", d49⟩
def d50 : Checked :=
  ⟨⟨.yearStart,.after,⟨1993,12,31⟩⟩,"taxable years beginning","after",19931231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a110 : Amendment := ⟨⟨"US:32/note/id87907089-cef7-11f1-93b7-ecdb8f39b753/2", "5264efdd856ef52898f8f216d05d70390f18b2f4b53e4066a89c95ec5b0474f4"⟩, "/us/pl/103/465/tVII/s723/b", d50⟩
def a111 : Amendment := ⟨⟨"US:32/note/id8790708a-cef7-11f1-93b7-ecdb8f39b753/0", "062dac433e77902ed8d25625f7b066d14c441fe77bf3570e450177babdad7296"⟩, "/us/pl/103/66/tXIII/s13131/e", d50⟩
def a112 : Amendment := ⟨⟨"US:32/note/id8790708b-cef7-11f1-93b7-ecdb8f39b753/0", "e74825541eeac8c7e9621b5b838f9036fbf791937616bcad7cf09e94348dbfe1"⟩, "/us/pl/101/508/tXI/s11111/f", d9⟩
def a113 : Amendment := ⟨⟨"US:32/note/id8790708e-cef7-11f1-93b7-ecdb8f39b753/0", "1b4846e78cda10d62d7d60dbf68d1c362730d7976573ad3d9671179c98de599e"⟩, "/us/pl/98/369/dA/tX/s1042/e", d12⟩
def d51 : Checked :=
  ⟨⟨.yearStart,.after,⟨1977,12,31⟩⟩,"taxable years beginning","after",19771231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a114 : Amendment := ⟨⟨"US:32/note/id87907091-cef7-11f1-93b7-ecdb8f39b753/0", "a699e86f487f95760866641a2d885117fda42300a43f8b27cd1cf20bc682f7d0"⟩, "/us/pl/96/222/tI/s101/b/1/A", d51⟩
def a115 : Amendment := ⟨⟨"US:32/note/id87907092-cef7-11f1-93b7-ecdb8f39b753/0", "62b548401cbffeffe1d151f9a2355c32a33e851652714cccab9becdda4f319bd"⟩, "/us/pl/95/600/tI/s104/f", d14⟩
def a116 : Amendment := ⟨⟨"US:35/note/id8792e231-cef7-11f1-93b7-ecdb8f39b753/0", "f155b6e89c89db2fb2cd5bdde8784d9fa9bd12d7aa9f1f8f75740d4a30e7b2d6"⟩, "/us/pl/119/21/tVII/s71305/c", d0⟩
def d52 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2021,3,11⟩⟩,"taxable years ending","after",20210311,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a117 : Amendment := ⟨⟨"US:35/note/id8792e232-cef7-11f1-93b7-ecdb8f39b753/0", "85c8a2b61af24c334e0fb034f45bb9a660e5b7ab1252c9b7d08c2f907c8917b3"⟩, "/us/pl/117/2/tIX/s9501/b/3/B", d52⟩
def d53 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2009,2,17⟩⟩,"taxable years ending","after",20090217,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a118 : Amendment := ⟨⟨"US:35/note/id8792e239-cef7-11f1-93b7-ecdb8f39b753/4", "f53214854ba62c644479119c3d8db700e2a9577d42381e5172838dab3f3e06eb"⟩, "/us/pl/111/5/dB/tIII/s3001/a/14/B", d53⟩
def a119 : Amendment := ⟨⟨"US:36B/note/id87979d08-cef7-11f1-93b7-ecdb8f39b753/1", "702f8a97bf02b4d5c44792e3ce5368a12b2c1e4fa2b12b9448d126ac6a2ca46d"⟩, "/us/pl/119/21/tVII/s71302/b", d0⟩
def d54 : Checked :=
  ⟨⟨.yearStart,.after,⟨2027,12,31⟩⟩,"taxable years beginning","after",20271231,
   some false, some false, some false, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a120 : Amendment := ⟨⟨"US:36B/note/id87979d08-cef7-11f1-93b7-ecdb8f39b753/2", "702f8a97bf02b4d5c44792e3ce5368a12b2c1e4fa2b12b9448d126ac6a2ca46d"⟩, "/us/pl/119/21/tVII/s71303/c", d54⟩
def a121 : Amendment := ⟨⟨"US:36B/note/id87979d09-cef7-11f1-93b7-ecdb8f39b753/0", "d6089f059e172acc2d4b7341b485ca48eaca88a8d7144307b6661aa31c1af3a3"⟩, "/us/pl/117/169/tI/s12001/c", d15⟩
def a122 : Amendment := ⟨⟨"US:36B/note/id87979d0a-cef7-11f1-93b7-ecdb8f39b753/0", "a34d1ca191b6b9c7e8431c4d19cc28b91b728d2bbdeb65005cb0f3a9864555cb"⟩, "/us/pl/117/2/tIX/s9661/c", d18⟩
def d55 : Checked :=
  ⟨⟨.yearStart,.after,⟨2019,12,31⟩⟩,"taxable years beginning","after",20191231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a123 : Amendment := ⟨⟨"US:36B/note/id87979d0a-cef7-11f1-93b7-ecdb8f39b753/1", "a34d1ca191b6b9c7e8431c4d19cc28b91b728d2bbdeb65005cb0f3a9864555cb"⟩, "/us/pl/117/2/tIX/s9662/b", d55⟩
def a124 : Amendment := ⟨⟨"US:36B/note/id87979d0a-cef7-11f1-93b7-ecdb8f39b753/2", "a34d1ca191b6b9c7e8431c4d19cc28b91b728d2bbdeb65005cb0f3a9864555cb"⟩, "/us/pl/117/2/tIX/s9663/b", d18⟩
def d56 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2013,12,31⟩⟩,"taxable years ending","after",20131231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a125 : Amendment := ⟨⟨"US:36B/note/id87979d0d-cef7-11f1-93b7-ecdb8f39b753/2", "cb9e7d8ac470228ab25ee1f86dfce7503db9941f69476168885fef4cc268d4f1"⟩, "/us/pl/112/9/s4/b", d56⟩
def d57 : Checked :=
  ⟨⟨.yearStart,.after,⟨2013,12,31⟩⟩,"taxable years beginning","after",20131231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a126 : Amendment := ⟨⟨"US:36B/note/id87979d0e-cef7-11f1-93b7-ecdb8f39b753/0", "8ce75cd1cca91faf8577c328a7073e8b9668c96dfd6ced8d66f99b388049380f"⟩, "/us/pl/111/309/tII/s208/c", d57⟩
def a127 : Amendment := ⟨⟨"US:36B/note/id87979d0e-cef7-11f1-93b7-ecdb8f39b753/1", "8ce75cd1cca91faf8577c328a7073e8b9668c96dfd6ced8d66f99b388049380f"⟩, "/us/pl/111/148/tX/s10108/h/2", d57⟩
def a128 : Amendment := ⟨⟨"US:36B/note/id87979d0f-cef7-11f1-93b7-ecdb8f39b753/0", "15b759f02a111fa121256b22dc37c76e06562fead94ded372a172cf5024a2d22"⟩, "/us/pl/111/148/tI/s1401/e", d56⟩
def d58 : Checked :=
  ⟨⟨.yearStart,.after,⟨2022,12,29⟩⟩,"taxable years beginning","after",20221229,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a129 : Amendment := ⟨⟨"US:38/note/id879c7e87-cef7-11f1-93b7-ecdb8f39b753/0", "4140ac1e9fc0372f3aba858230f8da178c51797d6a2cbc241d852c683ae370bf"⟩, "/us/pl/117/328/dT/tI/s112/e", d58⟩
def a130 : Amendment := ⟨⟨"US:38/note/id879c7e88-cef7-11f1-93b7-ecdb8f39b753/0", "bdd14a92cff57b1deb26dbf7c58af08f0e001399c6c75fd9ab39f82272848cba"⟩, "/us/pl/116/94/dO/tI/s105/d", d55⟩
def d59 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2008,6,18⟩⟩,"amounts paid or incurred","after",20080618,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a131 : Amendment := ⟨⟨"US:38/note/id879c7e8e-cef7-11f1-93b7-ecdb8f39b753/4", "e8f2e9400787fb4426f4ddcedfcf445bef88ba02f9434992292cb063f612a094"⟩, "/us/pl/110/246/s4/a", d59⟩
def a132 : Amendment := ⟨⟨"US:38/note/id879c7e90-cef7-11f1-93b7-ecdb8f39b753/0", "6ee32e980860db755a81e68f5da2a0678c846eced4de38e7c1407d34369d270a"⟩, "/us/pl/109/432/dA/tIV/s405/e", d4⟩
def d60 : Checked :=
  ⟨⟨.yearStart,.after,⟨2005,9,30⟩⟩,"taxable years beginning","after",20050930,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a133 : Amendment := ⟨⟨"US:38/note/id879c7e91-cef7-11f1-93b7-ecdb8f39b753/0", "ceb0df52dbdfeaf99fce54bf654d8543ec5b1a5ec84a535057150df4a67c3ccf"⟩, "/us/pl/109/59/tXI/s11126/d", d60⟩
def d61 : Checked :=
  ⟨⟨.yearStart,.after,⟨2004,12,31⟩⟩,"taxable years beginning","after",20041231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a134 : Amendment := ⟨⟨"US:38/note/id879c7e92-cef7-11f1-93b7-ecdb8f39b753/0", "4f4ce5980b3c1b5a266ab15646add64812b1b2e7207360cd1a915401f42c8d78"⟩, "/us/pl/108/357/tII/s245/e", d61⟩
def d62 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2001,12,31⟩⟩,"taxable years ending","after",20011231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a135 : Amendment := ⟨⟨"US:38/note/id879c7e93-cef7-11f1-93b7-ecdb8f39b753/0", "64eba40bf189f22866291b6ba52a612046e72ce8d5a8cd48271902cd00285987"⟩, "/us/pl/107/147/tIII/s301/b/3", d62⟩
def a136 : Amendment := ⟨⟨"US:38/note/id879c7e94-cef7-11f1-93b7-ecdb8f39b753/0", "edb8f3d78566c8dfe18ae479c5b2a0d82cd142308bf2c8347b3a01db9a894eb9"⟩, "/us/pl/107/16/tII/s205/c", d29⟩
def d63 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1992,12,31⟩⟩,"taxable years ending","after",19921231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a137 : Amendment := ⟨⟨"US:38/note/id879c7e98-cef7-11f1-93b7-ecdb8f39b753/0", "bb067b44d3d0dc41797ca4725c6b31d49c222c63f74b955ed20562200cb4d308"⟩, "/us/pl/102/486/tXIX/s1914/e", d63⟩
def d64 : Checked :=
  ⟨⟨.yearStart,.after,⟨1985,12,31⟩⟩,"taxable years beginning","after",19851231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a138 : Amendment := ⟨⟨"US:38/note/id879c7e9b-cef7-11f1-93b7-ecdb8f39b753/0", "fddafdff4a1d52082cdd6a370450a8191aea3a0ccd0bc48a15013acf2ecc8e25"⟩, "/us/pl/99/514/tII/s221/b", d64⟩
def d65 : Checked :=
  ⟨⟨.fuel,.after,⟨2008,12,31⟩⟩,"fuel sold or used","after",20081231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a139 : Amendment := ⟨⟨"US:40/note/id87a1395d-cef7-11f1-93b7-ecdb8f39b753/3", "f4dc95c5f1d535c15b14cbc1615635f3f5be63f327b9fa83cc9ce7fcaab93fab"⟩, "/us/pl/110/246/s4/a", d65⟩
def d66 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2005,8,8⟩⟩,"taxable years ending","after",20050808,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a140 : Amendment := ⟨⟨"US:40/note/id87a1395e-cef7-11f1-93b7-ecdb8f39b753/0", "656a4a341a49809cd0a90f8f08a1220c2e13f2159a554640e0e2a60d31c8e4ce"⟩, "/us/pl/109/58/tXIII/s1347/c", d66⟩
def d67 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2004,10,22⟩⟩,"taxable years ending","after",20041022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a141 : Amendment := ⟨⟨"US:40/note/id87a1395f-cef7-11f1-93b7-ecdb8f39b753/1", "044b44b63f2cbdd3b1ad38cc81c7e27f0cb881b56c31e2c3951b777a0d91acec"⟩, "/us/pl/108/357/tIII/s313/b", d67⟩
def d68 : Checked :=
  ⟨⟨.sale,.after,⟨1988,3,31⟩⟩,"sales","after",19880331,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a142 : Amendment := ⟨⟨"US:40/note/id87a13963-cef7-11f1-93b7-ecdb8f39b753/0", "8235203377d000e62892e6e059e454923dfbc3c121c8b1224eec8da8ed200b7b"⟩, "/us/pl/100/203/tX/s10502/e", d68⟩
def d69 : Checked :=
  ⟨⟨.fuel,.after,⟨2025,6,30⟩⟩,"fuel sold or used","after",20250630,
   some false, none, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a143 : Amendment := ⟨⟨"US:40A/note/id87a383ac-cef7-11f1-93b7-ecdb8f39b753/0", "66ce7bc5fa2bd09c0d0e27f0b0337b45cb26c7310627cff87e8f5e4e8df9b68e"⟩, "/us/pl/119/21/tVII/s70521/j/3", d69⟩
def d70 : Checked :=
  ⟨⟨.fuel,.after,⟨2021,12,31⟩⟩,"fuel sold or used","after",20211231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a144 : Amendment := ⟨⟨"US:40A/note/id87a383ad-cef7-11f1-93b7-ecdb8f39b753/0", "ca630ced2157ae5c89f0105d4358db9cafe0ded8e3d58ecb7bc08242054cef49"⟩, "/us/pl/117/169/tI/s13201/f", d70⟩
def d71 : Checked :=
  ⟨⟨.fuel,.after,⟨2017,12,31⟩⟩,"fuel sold or used","after",20171231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a145 : Amendment := ⟨⟨"US:40A/note/id87a383ae-cef7-11f1-93b7-ecdb8f39b753/0", "2b07abf74a9e38f028f74041239b1d660ae6728859d35453d3fda3fd14b70eb4"⟩, "/us/pl/116/94/dQ/tI/s121/a/2", d71⟩
def d72 : Checked :=
  ⟨⟨.fuel,.after,⟨2016,12,31⟩⟩,"fuel sold or used","after",20161231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a146 : Amendment := ⟨⟨"US:40A/note/id87a383af-cef7-11f1-93b7-ecdb8f39b753/0", "a8125990fccf2f7195e8b8d648e219e3b1c084aed4202ee2c8af6a5c4b0d2abd"⟩, "/us/pl/115/123/dD/tI/s40407/a/2", d72⟩
def d73 : Checked :=
  ⟨⟨.fuel,.after,⟨2014,12,31⟩⟩,"fuel sold or used","after",20141231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a147 : Amendment := ⟨⟨"US:40A/note/id87a383b0-cef7-11f1-93b7-ecdb8f39b753/0", "25218308a00977bd060187976134f516e0b4f5d52bba1f69afe903ac18f35517"⟩, "/us/pl/114/113/dQ/tI/s185/a/2", d73⟩
def d74 : Checked :=
  ⟨⟨.fuel,.after,⟨2013,12,31⟩⟩,"fuel sold or used","after",20131231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a148 : Amendment := ⟨⟨"US:40A/note/id87a383b1-cef7-11f1-93b7-ecdb8f39b753/0", "701747ec726410e7c8ce681f6b3b933eabf061ccecc457822761395b5c94a4a2"⟩, "/us/pl/113/295/dA/tI/s153/b", d74⟩
def d75 : Checked :=
  ⟨⟨.fuel,.after,⟨2011,12,31⟩⟩,"fuel sold or used","after",20111231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a149 : Amendment := ⟨⟨"US:40A/note/id87a383b2-cef7-11f1-93b7-ecdb8f39b753/0", "d6003af7c4f57378301d506fa935aae97bd9fb666c1f05d163b13f75782c772d"⟩, "/us/pl/112/240/tIV/s405/c", d75⟩
def d76 : Checked :=
  ⟨⟨.fuel,.after,⟨2009,12,31⟩⟩,"fuel sold or used","after",20091231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a150 : Amendment := ⟨⟨"US:40A/note/id87a383b3-cef7-11f1-93b7-ecdb8f39b753/0", "602542d7171bd230e5e8d7653f6f174b0194fd369702eb2437ebb82c52670a82"⟩, "/us/pl/111/312/tVII/s701/d", d76⟩
def a151 : Amendment := ⟨⟨"US:40A/note/id87a383b5-cef7-11f1-93b7-ecdb8f39b753/1", "cbf4ec68a4cbab5bc3e528c70b785bbd925393dbb1a781bc6c027f7fc018613d"⟩, "/us/pl/109/58/tXIII/s1345/e", d66⟩
def d77 : Checked :=
  ⟨⟨.fuel,.after,⟨2022,12,31⟩⟩,"fuel sold or used","after",20221231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a152 : Amendment := ⟨⟨"US:40B/note/id87a383e2-cef7-11f1-93b7-ecdb8f39b753/0", "ffcc214afc2b6340289849943cbbf0665faba1943adeed661c60c20a7e05f7b5"⟩, "/us/pl/117/169/tI/s13203/f", d77⟩
def a153 : Amendment := ⟨⟨"US:41/note/id87a86504-cef7-11f1-93b7-ecdb8f39b753/0", "b99e74fe02e0e37f0f67ad3c58d9ec112135c7709fc5e945924bca4482b23236"⟩, "/us/pl/117/169/tI/s13902/d", d15⟩
def d78 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2013,12,31⟩⟩,"amounts paid or incurred","after",20131231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a154 : Amendment := ⟨⟨"US:41/note/id87a86508-cef7-11f1-93b7-ecdb8f39b753/0", "a39b0f660a306bf55920fa7ea0c41d595b6aaa39b045ba0c10a0a9fdec3da80f"⟩, "/us/pl/113/295/dA/tI/s111/c", d78⟩
def d79 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2009,12,31⟩⟩,"amounts paid or incurred","after",20091231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a155 : Amendment := ⟨⟨"US:41/note/id87a8650a-cef7-11f1-93b7-ecdb8f39b753/0", "414ea8bd491a7ddb46115dc2d31ab5498b9c9197ed28bda2d57de17c627f9a65"⟩, "/us/pl/111/312/tVII/s731/c", d79⟩
def d80 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2005,12,31⟩⟩,"amounts paid or incurred","after",20051231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a156 : Amendment := ⟨⟨"US:41/note/id87a8650d-cef7-11f1-93b7-ecdb8f39b753/0", "cd1246e8a6937c3115eecea78b166cd9b72775ee0ccc5d6ea498360e25cf0de8"⟩, "/us/pl/109/432/dA/tI/s104/a/3", d80⟩
def d81 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2004,6,30⟩⟩,"amounts paid or incurred","after",20040630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a157 : Amendment := ⟨⟨"US:41/note/id87a8650f-cef7-11f1-93b7-ecdb8f39b753/0", "5a34ee5d90b29893185ed3e7d8eaa51bd96f6d4476295f23efd669ce38496909"⟩, "/us/pl/108/311/tIII/s301/b", d81⟩
def d82 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨1999,6,30⟩⟩,"amounts paid or incurred","after",19990630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a158 : Amendment := ⟨⟨"US:41/note/id87a86510-cef7-11f1-93b7-ecdb8f39b753/0", "433ec34ad41245632fa6d6d6c38901c32620aedd48f333ca89b3ccb656874be2"⟩, "/us/pl/106/170/tV/s502/a/3", d82⟩
def d83 : Checked :=
  ⟨⟨.yearStart,.after,⟨1999,6,30⟩⟩,"taxable years beginning","after",19990630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a159 : Amendment := ⟨⟨"US:41/note/id87a86510-cef7-11f1-93b7-ecdb8f39b753/1", "433ec34ad41245632fa6d6d6c38901c32620aedd48f333ca89b3ccb656874be2"⟩, "/us/pl/106/170/tV/s502/b/2", d83⟩
def a160 : Amendment := ⟨⟨"US:41/note/id87a86510-cef7-11f1-93b7-ecdb8f39b753/2", "433ec34ad41245632fa6d6d6c38901c32620aedd48f333ca89b3ccb656874be2"⟩, "/us/pl/106/170/tV/s502/c/3", d82⟩
def d84 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨1998,6,30⟩⟩,"amounts paid or incurred","after",19980630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a161 : Amendment := ⟨⟨"US:41/note/id87a86511-cef7-11f1-93b7-ecdb8f39b753/0", "aef44abc3e6a374b431c4735ab3dfb307912988424584363a0e4f8d19acbc9b9"⟩, "/us/pl/105/277/dJ/tI/s1001/c", d84⟩
def d85 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨1997,5,31⟩⟩,"amounts paid or incurred","after",19970531,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a162 : Amendment := ⟨⟨"US:41/note/id87a86512-cef7-11f1-93b7-ecdb8f39b753/0", "a757bf494c2f53546cefa4e4bcc3eb409773580f642aeea400a7dbbfd2263f5e"⟩, "/us/pl/105/34/tVI/s601/c", d85⟩
def a163 : Amendment := ⟨⟨"US:41/note/id87a86514-cef7-11f1-93b7-ecdb8f39b753/0", "e5f2aba91f86e1c47f399345e2522479f0d14bea218511f02c6b98e98ad3267f"⟩, "/us/pl/103/66/tXIII/s13112/c", d50⟩
def a164 : Amendment := ⟨⟨"US:41/note/id87a86518-cef7-11f1-93b7-ecdb8f39b753/0", "3b7075f601a2ca4b35d3b73022a048de45ef064c84657cfa285cedac33abc2bf"⟩, "/us/pl/100/647/tIV/s4008/d", d10⟩
def a165 : Amendment := ⟨⟨"US:45A/note/id87bb7814-cef7-11f1-93b7-ecdb8f39b753/0", "1f69e19b153da7990551751838908663c2e65516a34b87e9ce9874b51c7dfe40"⟩, "/us/pl/116/260/dEE/tI/s135/b", d18⟩
def a166 : Amendment := ⟨⟨"US:45A/note/id87bb7815-cef7-11f1-93b7-ecdb8f39b753/0", "4497f022b43688bc1283040a41b5f563de338006a54185a4bb3cb903d506c4a2"⟩, "/us/pl/116/94/dQ/tI/s111/b", d1⟩
def d86 : Checked :=
  ⟨⟨.yearStart,.after,⟨2016,12,31⟩⟩,"taxable years beginning","after",20161231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a167 : Amendment := ⟨⟨"US:45A/note/id87bb7816-cef7-11f1-93b7-ecdb8f39b753/0", "75837494fd93912d6e4756e1986654225ede7baa0329cabfce2a256ee409bc5b"⟩, "/us/pl/115/123/dD/tI/s40301/b", d86⟩
def a168 : Amendment := ⟨⟨"US:45A/note/id87bb7817-cef7-11f1-93b7-ecdb8f39b753/0", "33aa99badbe3ef8227ae51599f012090f32a8b2192a9f1b4b75e2e7a087a8fb2"⟩, "/us/pl/114/113/dQ/tI/s161/b", d25⟩
def a169 : Amendment := ⟨⟨"US:45A/note/id87bb7818-cef7-11f1-93b7-ecdb8f39b753/0", "ed5724542ed32a005c71c47d4a951ae995c93e5b9709f611975db6f7ac2d54b8"⟩, "/us/pl/113/295/dA/tI/s114/b", d57⟩
def a170 : Amendment := ⟨⟨"US:45A/note/id87bb7819-cef7-11f1-93b7-ecdb8f39b753/0", "b98fca8e8fa2dd6b86cbd435fb025fb1a19f52b7d36f6657bf3cb182c37de57a"⟩, "/us/pl/112/240/tIII/s304/b", d21⟩
def a171 : Amendment := ⟨⟨"US:45A/note/id87bb781a-cef7-11f1-93b7-ecdb8f39b753/0", "9238825702f0876afef810cdb0c25088ae5a54dd0d61ff2eb400408c4c66487a"⟩, "/us/pl/111/312/tVII/s732/b", d42⟩
def a172 : Amendment := ⟨⟨"US:45A/note/id87bb781b-cef7-11f1-93b7-ecdb8f39b753/0", "03b9486156a69d93f7452340015371679fe595ec4ee5a45d3efee39b1d1711e8"⟩, "/us/pl/110/343/dC/tIII/s314/b", d28⟩
def a173 : Amendment := ⟨⟨"US:45A/note/id87bb781c-cef7-11f1-93b7-ecdb8f39b753/0", "747a7692d1dc91bb6de2c985ddcbedda7197b77e17c1e02d072e50ce8ecc4449"⟩, "/us/pl/109/432/dA/tI/s111/b", d4⟩
def a174 : Amendment := ⟨⟨"US:45B/note/id87bb7835-cef7-11f1-93b7-ecdb8f39b753/0", "fa1d41ec818e3b30b97c0b2a580f87ede45319837775577c947e8bc127c5416c"⟩, "/us/pl/119/21/tVII/s70201/j", d20⟩
def a175 : Amendment := ⟨⟨"US:45C/note/id87bb785c-cef7-11f1-93b7-ecdb8f39b753/0", "f33122adfabc4bf4782b260c3708e990a07661336fcceda54bd41ec6047a6b90"⟩, "/us/pl/115/97/tI/s13401/c", d1⟩
def a176 : Amendment := ⟨⟨"US:45C/note/id87bb7866-cef7-11f1-93b7-ecdb8f39b753/0", "e853e1e5f395ea89ac13e23926127bb8f1f0dc88c3832835e0131a1225aade16"⟩, "/us/pl/105/34/tVI/s604/b", d85⟩
def d87 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1992,6,30⟩⟩,"taxable years ending","after",19920630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a177 : Amendment := ⟨⟨"US:45C/note/id87bb7868-cef7-11f1-93b7-ecdb8f39b753/0", "80a4f571d8124eb276151f34b4fe063f196d381512a9bb2fbd668862281837b0"⟩, "/us/pl/103/66/tXIII/s13111/c", d87⟩
def d88 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1991,12,31⟩⟩,"taxable years ending","after",19911231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a178 : Amendment := ⟨⟨"US:45C/note/id87bb7869-cef7-11f1-93b7-ecdb8f39b753/0", "ce1d60a5ab523286119f9e76f3067c6a36cd48ae80ffd9067016a45df81cd826"⟩, "/us/pl/102/227/tI/s102/c", d88⟩
def a179 : Amendment := ⟨⟨"US:45C/note/id87bb7869-cef7-11f1-93b7-ecdb8f39b753/1", "ce1d60a5ab523286119f9e76f3067c6a36cd48ae80ffd9067016a45df81cd826"⟩, "/us/pl/102/227/tI/s111/b", d88⟩
def d89 : Checked :=
  ⟨⟨.yearStart,.after,⟨1989,12,31⟩⟩,"taxable years beginning","after",19891231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a180 : Amendment := ⟨⟨"US:45C/note/id87bb786a-cef7-11f1-93b7-ecdb8f39b753/0", "b35adccbfc619483430591b7438b3de25d995df7ae2ce4c9e59181944d2b75fd"⟩, "/us/pl/101/508/tXI/s11402/c", d89⟩
def a181 : Amendment := ⟨⟨"US:45E/note/id87bdc20a-cef7-11f1-93b7-ecdb8f39b753/0", "d9835c427a0900d90f4f65faafeeb4f5bcda6b2ab6d4048319773d6443c560c1"⟩, "/us/pl/117/328/dT/tI/s102/d", d15⟩
def a182 : Amendment := ⟨⟨"US:45E/note/id87bdc20b-cef7-11f1-93b7-ecdb8f39b753/0", "0a565801b1ac6e7aeb4d97590069a51634fbb4f18c2773b4dbbc157240f8e507"⟩, "/us/pl/116/94/dO/tI/s104/b", d55⟩
def d90 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2025,12,31⟩⟩,"amounts paid or incurred","after",20251231,
   some false, some false, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a183 : Amendment := ⟨⟨"US:45F/note/id87bdc250-cef7-11f1-93b7-ecdb8f39b753/0", "f133d1a3387c71d67d2ade6065812b1b0aa96a820eae466bd91c88026d41683b"⟩, "/us/pl/119/21/tVII/s70401/g", d90⟩
def d91 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2020,12,27⟩⟩,"taxable years ending","after",20201227,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a184 : Amendment := ⟨⟨"US:45G/note/id87c0336c-cef7-11f1-93b7-ecdb8f39b753/0", "68fa9366e287c04747a5b04f9f33f492d0da0933af7970acc8c1305a4e47b86a"⟩, "/us/pl/116/260/dEE/tI/s105/c", d91⟩
def a185 : Amendment := ⟨⟨"US:45K/note/id87c2a46a-cef7-11f1-93b7-ecdb8f39b753/1", "77819183c9d9100bb1687ff737d1b7afebe9e4e5bf5ee18144bc73d28644cfae"⟩, "/us/pl/101/508/tXI/s11501/c/2", d9⟩
def d92 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1979,12,31⟩⟩,"taxable years ending","after",19791231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a186 : Amendment := ⟨⟨"US:45K/note/id87c2a46c-cef7-11f1-93b7-ecdb8f39b753/0", "a92a927d7692f95991c10a413a7e656b8e7c150aad55a72256d87c93ee4078bc"⟩, "/us/pl/98/369/tVII/s722/d/3", d92⟩
def a187 : Amendment := ⟨⟨"US:45K/note/id87c2a46f-cef7-11f1-93b7-ecdb8f39b753/0", "c35670fe0d650a9cbc3d685139e368d27466eebb6762bca1413dee359efc1878"⟩, "/us/pl/97/34/tVI/s611/b", d92⟩
def a188 : Amendment := ⟨⟨"US:45K/note/id87c2a470-cef7-11f1-93b7-ecdb8f39b753/0", "80ecd5fa6b381c6fa27a6d4da06f43bd50c19d1a5ba2c332683c17ab541c1bab"⟩, "/us/pl/96/223/tII/s231/c", d92⟩
def a189 : Amendment := ⟨⟨"US:45N/note/id87c4edbb-cef7-11f1-93b7-ecdb8f39b753/0", "e273711cc480724b33ee28a09efae8687a12bf1ce862099c2acb85ff63325ae6"⟩, "/us/pl/116/260/dEE/tI/s136/b", d18⟩
def a190 : Amendment := ⟨⟨"US:45N/note/id87c4edbc-cef7-11f1-93b7-ecdb8f39b753/0", "81161290aeb7be2390cce3141536f0af4aaa77dad36bafa21fac571379461ade"⟩, "/us/pl/116/94/dQ/tI/s113/b", d1⟩
def a191 : Amendment := ⟨⟨"US:45N/note/id87c4edbd-cef7-11f1-93b7-ecdb8f39b753/0", "2b4ddadbf8c10f90e64cde952b66ecdbcb6c0d6aa5d06c67acbb5f2f5a7cfc5b"⟩, "/us/pl/115/123/dD/tI/s40303/b", d86⟩
def a192 : Amendment := ⟨⟨"US:45N/note/id87c4edbe-cef7-11f1-93b7-ecdb8f39b753/0", "fa79c48ccb82fdabcad05f0c6c42bda96a19fad7a2ac05530b9491f636455250"⟩, "/us/pl/114/113/dQ/tI/s163/b", d25⟩
def a193 : Amendment := ⟨⟨"US:45N/note/id87c4edbf-cef7-11f1-93b7-ecdb8f39b753/0", "242bd183ab5cdfb9e3cec5887b8ef259c573ea23bc634576db3742dc8908cdf3"⟩, "/us/pl/113/295/dA/tI/s117/b", d57⟩
def a194 : Amendment := ⟨⟨"US:45N/note/id87c4edc0-cef7-11f1-93b7-ecdb8f39b753/0", "6e6dd1cc61516805ac5a08cb016ea6c2853ad6960117adac98b7516e3065ba11"⟩, "/us/pl/112/240/tIII/s307/b", d21⟩
def a195 : Amendment := ⟨⟨"US:45N/note/id87c4edc1-cef7-11f1-93b7-ecdb8f39b753/0", "9706cf51119842680f8a1bb57e554ab1dcd4bac63429885fa72894d62ef63cac"⟩, "/us/pl/111/312/tVII/s735/b", d42⟩
def d93 : Checked :=
  ⟨⟨.payment,.after,⟨2013,12,31⟩⟩,"payments made","after",20131231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a196 : Amendment := ⟨⟨"US:45P/note/id87c4edfa-cef7-11f1-93b7-ecdb8f39b753/0", "7aaaf56d1228ad7927984360ccf4687560e3dbcfcd98bca147bc477261e563aa"⟩, "/us/pl/113/295/dA/tI/s118/b", d93⟩
def d94 : Checked :=
  ⟨⟨.payment,.after,⟨2011,12,31⟩⟩,"payments made","after",20111231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a197 : Amendment := ⟨⟨"US:45P/note/id87c4edfb-cef7-11f1-93b7-ecdb8f39b753/0", "bc7ede91cb9035f1efcc50cfe5e928d18d8d227861c958537b41cb5b4a78403a"⟩, "/us/pl/112/240/tIII/s308/b", d94⟩
def d95 : Checked :=
  ⟨⟨.payment,.after,⟨2009,12,31⟩⟩,"payments made","after",20091231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a198 : Amendment := ⟨⟨"US:45P/note/id87c4edfc-cef7-11f1-93b7-ecdb8f39b753/0", "f5db7967c3b88f3c572877195626d0f5f23685ab4e4b67f9088158c1e173283e"⟩, "/us/pl/111/312/tVII/s736/b", d95⟩
def a199 : Amendment := ⟨⟨"US:45Q/note/id87c75e93-cef7-11f1-93b7-ecdb8f39b753/0", "6e5dbd76cb28e011473792ba5b082a7f9f54f33762d808f245fd7f09004eee10"⟩, "/us/pl/115/123/dD/tII/s41119/b", d1⟩
def a200 : Amendment := ⟨⟨"US:45S/note/id87c75f19-cef7-11f1-93b7-ecdb8f39b753/0", "1fffc1aa5693d47f7eda4bf16c927efe8e4bdce79e8b2f077c63e33cf4c4ed85"⟩, "/us/pl/119/21/tVII/s70304/c", d0⟩
def d96 : Checked :=
  ⟨⟨.yearStart,.after,⟨2025,7,4⟩⟩,"taxable years beginning","after",20250704,
   some false, some false, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a201 : Amendment := ⟨⟨"US:45U/note/id87c9d056-cef7-11f1-93b7-ecdb8f39b753/0", "141a3e740bb8b638bae21812ea90348febb8dd90bc59437e07dc1d62318e52d5"⟩, "/us/pl/119/21/tVII/s70510/b", d96⟩
def a202 : Amendment := ⟨⟨"US:45Z/note/id87ce8ad7-cef7-11f1-93b7-ecdb8f39b753/4", "d2af3b3e2fedd55c69bb07a152e7ba1aa7925d3c99971c3298837004eb969c5d"⟩, "/us/pl/119/21/tVII/s70521/k/2", d96⟩
def a203 : Amendment := ⟨⟨"US:46/note/id87d345f9-cef7-11f1-93b7-ecdb8f39b753/0", "8d778278e3bc9121e29610d508e1d5c0e1816b0e3c32502c464a23fe3b2c693e"⟩, "/us/pl/97/248/tII/s205/c/2", d13⟩
def d97 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1978,12,31⟩⟩,"taxable years ending","after",19781231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a204 : Amendment := ⟨⟨"US:46/note/id87d345fc-cef7-11f1-93b7-ecdb8f39b753/0", "30f4122b119656690a975c7a15a16d9d6b0c71cd625ef38da152eaeed055fd25"⟩, "/us/pl/95/600/tIII/s312/d", d97⟩
def d98 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1978,10,31⟩⟩,"taxable years ending","after",19781031,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a205 : Amendment := ⟨⟨"US:46/note/id87d345fc-cef7-11f1-93b7-ecdb8f39b753/2", "30f4122b119656690a975c7a15a16d9d6b0c71cd625ef38da152eaeed055fd25"⟩, "/us/pl/95/600/tIII/s316/c", d98⟩
def d99 : Checked :=
  ⟨⟨.yearStart,.after,⟨1975,12,31⟩⟩,"taxable years beginning","after",19751231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a206 : Amendment := ⟨⟨"US:46/note/id87d345fd-cef7-11f1-93b7-ecdb8f39b753/0", "e156db435f1431ae2bf3c9da4f9c53847dc8d69bfae37242545d9a8f259f38f5"⟩, "/us/pl/94/455/tVIII/s802/c", d99⟩
def d100 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1976,3,31⟩⟩,"taxable years ending","after",19760331,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a207 : Amendment := ⟨⟨"US:47/note/id87d5b669-cef7-11f1-93b7-ecdb8f39b753/0", "c5c3e2b8653f5f0a1fd64304e29adb3eaafdf9447bec7beb6d69af0f79ef0eae"⟩, "/us/pl/95/600/tIII/s317/b", d100⟩
def d101 : Checked :=
  ⟨⟨.yearStart,.after,⟨1980,12,31⟩⟩,"taxable years beginning","after",19801231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a208 : Amendment := ⟨⟨"US:48/note/id87dce278-cef7-11f1-93b7-ecdb8f39b753/0", "f10dd7d989353ced5fadc52b7aa98a7009960cb7b5b730aaf359f35c8be5d181"⟩, "/us/pl/97/448/tI/s102/g", d101⟩
def d102 : Checked :=
  ⟨⟨.yearStart,.after,⟨1979,12,31⟩⟩,"taxable years beginning","after",19791231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a209 : Amendment := ⟨⟨"US:48/note/id87dce279-cef7-11f1-93b7-ecdb8f39b753/0", "9953c0e99ad2de09b5d62b49d5054f33446f8b97bd3f67c7edb971502c65faaf"⟩, "/us/pl/96/605/tI/s109/b", d102⟩
def d103 : Checked :=
  ⟨⟨.service,.after,⟨2025,12,31⟩⟩,"property placed in service","after",20251231,
   some false, some false, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a210 : Amendment := ⟨⟨"US:48D/note/id87e19dc2-cef7-11f1-93b7-ecdb8f39b753/0", "bfb30cbcd1830e0be9f6851b64b1676184ad347da80ffd62eebf1d8f73f1b137"⟩, "/us/pl/119/21/tVII/s70308/b", d103⟩
def d104 : Checked :=
  ⟨⟨.service,.after,⟨2024,12,31⟩⟩,"property placed in service","after",20241231,
   some false, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a211 : Amendment := ⟨⟨"US:48E/note/id87e3e749-cef7-11f1-93b7-ecdb8f39b753/0", "fae70d0bd1f8b995e9f952db7f18b88059ae00acfab9d457147ec2d7fbe0ed3e"⟩, "/us/pl/117/169/tI/s13702/c", d104⟩
def a212 : Amendment := ⟨⟨"US:53/note/id87eb13f9-cef7-11f1-93b7-ecdb8f39b753/0", "25608e7a8dfafc6f0c1b32f37443d217acba5d634c849bb2633d64d642002cca"⟩, "/us/pl/116/136/dA/tII/s2305/c", d1⟩
def d105 : Checked :=
  ⟨⟨.yearStart,.after,⟨2006,12,20⟩⟩,"taxable years beginning","after",20061220,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a213 : Amendment := ⟨⟨"US:53/note/id87eb13ff-cef7-11f1-93b7-ecdb8f39b753/0", "fe3c2e863fc09acd9cba2b74f34fec82ec5029a4040a3f8e885812891c3ca031"⟩, "/us/pl/109/432/dA/tIV/s402/c", d105⟩
def a214 : Amendment := ⟨⟨"US:53/note/id87eb1401-cef7-11f1-93b7-ecdb8f39b753/0", "7bf7a64a8eeed54ef69f33b0d45b7645d1ca3bb46b5b82030ec8a875ecc2a27b"⟩, "/us/pl/108/357/tIV/s421/b", d61⟩
def d106 : Checked :=
  ⟨⟨.stock,.after,⟨1993,8,10⟩⟩,"stock issued","after",19930810,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a215 : Amendment := ⟨⟨"US:53/note/id87eb1403-cef7-11f1-93b7-ecdb8f39b753/0", "730e84e071db21006426ebb343b25b973a57e558f929ed901fca73dd2502894f"⟩, "/us/pl/103/66/tXIII/s13113/e", d106⟩
def d107 : Checked :=
  ⟨⟨.service,.after,⟨1993,6,30⟩⟩,"property placed in service","after",19930630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a216 : Amendment := ⟨⟨"US:53/note/id87eb1404-cef7-11f1-93b7-ecdb8f39b753/1", "d6a36242f0954917adcf7148e7eb8e25b5b4e9d4a8fda757e2b6485b239c342e"⟩, "/us/pl/102/486/tXIX/s1913/c", d107⟩
def d108 : Checked :=
  ⟨⟨.bond,.after,⟨2017,12,31⟩⟩,"bonds issued","after",20171231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a217 : Amendment := ⟨⟨"US:54/note/id87ed8510-cef7-11f1-93b7-ecdb8f39b753/0", "62ce28aa6c1617d65a71c16fcd07dd34e306506ce82592129d65cab695ab5963"⟩, "/us/pl/115/97/tI/s13404/d", d108⟩
def a218 : Amendment := ⟨⟨"US:55/note/id87ed8584-cef7-11f1-93b7-ecdb8f39b753/0", "b29f31f29ec336411501bee300cf61543c184f6d7bd105f0bbdc57114bde1e4d"⟩, "/us/pl/119/21/tVII/s70107/d", d0⟩
def a219 : Amendment := ⟨⟨"US:55/note/id87eff587-cef7-11f1-93b7-ecdb8f39b753/0", "6392f417ef504897bb87f5b96e42c8582397799d641325d8d8bb3df8510584a2"⟩, "/us/pl/115/97/tI/s12003/b", d1⟩
def a220 : Amendment := ⟨⟨"US:55/note/id87eff588-cef7-11f1-93b7-ecdb8f39b753/0", "9b4ff6a9afbd0034604c253a5c65bd7a40a760a16a2af6ac93baa145263283c4"⟩, "/us/pl/114/113/dQ/tIII/s334/c", d24⟩
def a221 : Amendment := ⟨⟨"US:55/note/id87eff58b-cef7-11f1-93b7-ecdb8f39b753/0", "193aeadee0afefcc0ccb48e95571632ba2eb569de6f2d87dbb08dc21a70e52e2"⟩, "/us/pl/111/312/tII/s201/b", d42⟩
def a222 : Amendment := ⟨⟨"US:55/note/id87eff58c-cef7-11f1-93b7-ecdb8f39b753/0", "817fc5ef1a5b67f40a2cb6947009b564d0292f5aa1698394f033a1bbd8b19f14"⟩, "/us/pl/111/5/dB/tI/s1012/b", d27⟩
def a223 : Amendment := ⟨⟨"US:55/note/id87eff58d-cef7-11f1-93b7-ecdb8f39b753/0", "6ec360326f317d023e66b7df5ee0331dcda0f3d1892994f8c0256df107f2993e"⟩, "/us/pl/110/343/dC/tI/s102/b", d28⟩
def a224 : Amendment := ⟨⟨"US:55/note/id87eff58e-cef7-11f1-93b7-ecdb8f39b753/0", "84c1dd375c722878c710d0d44dd51081a44014f6a0f68d193b8bbafdb7b22f06"⟩, "/us/pl/110/166/s2/b", d43⟩
def a225 : Amendment := ⟨⟨"US:55/note/id87eff58f-cef7-11f1-93b7-ecdb8f39b753/0", "27599a254ac778fe3125543997d318b41ee3c6f63960a67d0b41a4a845b43013"⟩, "/us/pl/109/222/tIII/s301/b", d4⟩
def a226 : Amendment := ⟨⟨"US:55/note/id87eff591-cef7-11f1-93b7-ecdb8f39b753/0", "e0d38f7445217d4f826ac99b5e7402bb3098abcb35e26252a2e16a6b212b9d3e"⟩, "/us/pl/108/357/tIII/s314/c", d5⟩
def a227 : Amendment := ⟨⟨"US:55/note/id87eff591-cef7-11f1-93b7-ecdb8f39b753/1", "e0d38f7445217d4f826ac99b5e7402bb3098abcb35e26252a2e16a6b212b9d3e"⟩, "/us/pl/108/311/tI/s103/b", d61⟩
def a228 : Amendment := ⟨⟨"US:55/note/id87eff592-cef7-11f1-93b7-ecdb8f39b753/0", "fde3771ab759db7eec7e02cfe172442f01a38cc78609df5b78a4564d1c6e7057"⟩, "/us/pl/108/27/tI/s106/b", d6⟩
def d109 : Checked :=
  ⟨⟨.yearStart,.after,⟨2000,12,31⟩⟩,"taxable years beginning","after",20001231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a229 : Amendment := ⟨⟨"US:55/note/id87eff593-cef7-11f1-93b7-ecdb8f39b753/0", "a1d16f406ff567e644e96bf5162d06c417ef993eec2f10859934a9633fbfeb2f"⟩, "/us/pl/107/16/tVII/s701/c", d109⟩
def a230 : Amendment := ⟨⟨"US:55/note/id87eff595-cef7-11f1-93b7-ecdb8f39b753/0", "dec4a00342c7ac71acbb8c5a5d22da1d9cca5c8369873a98c11d85a1a4907d6c"⟩, "/us/pl/105/34/tIV/s401/b", d31⟩
def a231 : Amendment := ⟨⟨"US:55/note/id87eff597-cef7-11f1-93b7-ecdb8f39b753/0", "17affb1f585bbbacda4d115cdb3e113fa74f515fd30500d4c3e60be014c08bf1"⟩, "/us/pl/103/66/tXIII/s13203/d", d8⟩
def a232 : Amendment := ⟨⟨"US:55/note/id87eff599-cef7-11f1-93b7-ecdb8f39b753/0", "95d6e9529c7e0b27d7aceb56f2b210b674d92bd65af433e0d28cfdc266c453db"⟩, "/us/pl/101/508/tXI/s11102/b", d9⟩
def d110 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2018,12,31⟩⟩,"taxable years ending","after",20181231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a233 : Amendment := ⟨⟨"US:56/note/id87f23fe8-cef7-11f1-93b7-ecdb8f39b753/0", "cf2f51828d4c3fbf07030af74e44a4696ad7e40807c4d610873560841ce7d93d"⟩, "/us/pl/116/94/dQ/tI/s103/c", d110⟩
def a234 : Amendment := ⟨⟨"US:56/note/id87f23fe9-cef7-11f1-93b7-ecdb8f39b753/0", "c6baa7db637da7f052a04266fa4b260b1f5e82e94c0b1dfb57a2c0e01ecafee6"⟩, "/us/pl/115/97/tI/s11027/c", d86⟩
def a235 : Amendment := ⟨⟨"US:56/note/id87f23feb-cef7-11f1-93b7-ecdb8f39b753/0", "2dc2425b6aef664b7c8fd20c5b315ea6857ba8523a0588b304aedc409719008a"⟩, "/us/pl/111/148/tIX/s9013/d", d2⟩
def d111 : Checked :=
  ⟨⟨.bond,.after,⟨2008,7,30⟩⟩,"bonds issued","after",20080730,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a236 : Amendment := ⟨⟨"US:56/note/id87f23fed-cef7-11f1-93b7-ecdb8f39b753/2", "31ab4ace21d62cce6dd0fb4c297c24f389f7ab585b16594143d7533baf7768f1"⟩, "/us/pl/110/289/dC/tI/s3022/d/1", d111⟩
def d112 : Checked :=
  ⟨⟨.transaction,.after,⟨2004,12,31⟩⟩,"transactions","after",20041231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a237 : Amendment := ⟨⟨"US:56/note/id87f23fef-cef7-11f1-93b7-ecdb8f39b753/0", "6727048968418a64fefb76c89c1f30db7c16dafc66fd2d349e345a9ff0c03fd9"⟩, "/us/pl/108/357/tI/s101/c", d112⟩
def d113 : Checked :=
  ⟨⟨.yearStart,.after,⟨2004,10,22⟩⟩,"taxable years beginning","after",20041022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a238 : Amendment := ⟨⟨"US:56/note/id87f23fef-cef7-11f1-93b7-ecdb8f39b753/2", "6727048968418a64fefb76c89c1f30db7c16dafc66fd2d349e345a9ff0c03fd9"⟩, "/us/pl/108/357/tII/s248/c", d113⟩
def d114 : Checked :=
  ⟨⟨.yearEnd,.from,⟨2004,10,22⟩⟩,"taxable years ending","on or after",20041022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a239 : Amendment := ⟨⟨"US:56/note/id87f23fef-cef7-11f1-93b7-ecdb8f39b753/3", "6727048968418a64fefb76c89c1f30db7c16dafc66fd2d349e345a9ff0c03fd9"⟩, "/us/pl/108/357/tIV/s422/d", d114⟩
def d115 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2003,12,8⟩⟩,"taxable years ending","after",20031208,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a240 : Amendment := ⟨⟨"US:56/note/id87f23ff0-cef7-11f1-93b7-ecdb8f39b753/0", "ac194112be248fdf6128a6ce7f02de38619913574cc56c69a6c32aa411b6f73b"⟩, "/us/pl/108/173/tXII/s1202/d", d115⟩
def d116 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1990,12,31⟩⟩,"taxable years ending","after",19901231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a241 : Amendment := ⟨⟨"US:56/note/id87f23ff1-cef7-11f1-93b7-ecdb8f39b753/0", "da371b8af377c9b55c7486458183d781d2c3039fc65c900fe3cd765d70435b3b"⟩, "/us/pl/108/311/tIV/s403/b/3", d116⟩
def d117 : Checked :=
  ⟨⟨.yearStart,.after,⟨2006,5,17⟩⟩,"taxable years beginning","after",20060517,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a242 : Amendment := ⟨⟨"US:56/note/id87f23ff2-cef7-11f1-93b7-ecdb8f39b753/2", "f649e00f4ab1fdd11b602b9f7508e27ff1ec25fc337496fa6847e2b642f4cdf4"⟩, "/us/pl/109/222/tV/s513/c", d117⟩
def a243 : Amendment := ⟨⟨"US:56/note/id87f4b0f3-cef7-11f1-93b7-ecdb8f39b753/1", "bf5700cc7107c1a25c5302b135213b4f6228942c92ef2a2ad319b768ce1ba2d5"⟩, "/us/pl/105/34/tXII/s1212/b", d31⟩
def a244 : Amendment := ⟨⟨"US:56/note/id87f4b0f6-cef7-11f1-93b7-ecdb8f39b753/0", "11c4dbe21204021f5eecf517b8e122b7b90e86801d2bd9b3d8890df0b580e894"⟩, "/us/pl/102/486/tXIX/s1915/d", d8⟩
def a245 : Amendment := ⟨⟨"US:56/note/id87f4b0f7-cef7-11f1-93b7-ecdb8f39b753/1", "2ed8c328238fb4da2c37ee1ae1052f34f5771c40d53ddb7d75081258428ff190"⟩, "/us/pl/101/508/tXI/s11531/c", d9⟩
def a246 : Amendment := ⟨⟨"US:56/note/id87f4b0f8-cef7-11f1-93b7-ecdb8f39b753/3", "66d460f7ef35686799388fa39edf783fa88de65228abafa0f25b56d4db4560a6"⟩, "/us/pl/101/239/tVII/s7612/d/2", d9⟩
def a247 : Amendment := ⟨⟨"US:56/note/id87f4b0f9-cef7-11f1-93b7-ecdb8f39b753/4", "9d97f1d1fbede886bad1fdcbaf9d256caca8be4c8055ffe5f8435da0f1b2b92a"⟩, "/us/pl/100/647/tVI/s6303/b", d11⟩
def a248 : Amendment := ⟨⟨"US:56/note/id87f4b0fa-cef7-11f1-93b7-ecdb8f39b753/0", "cb7ef5f2e76a7fdbae1f134bbd99aa681d15a924aff953afd0d224768a3014e2"⟩, "/us/pl/100/203/tX/s10243/b", d16⟩
def a249 : Amendment := ⟨⟨"US:56A/note/id87f4b14c-cef7-11f1-93b7-ecdb8f39b753/0", "da8f2fc4975ab89d515c9c249425da8154fc68b21f5f637657312951463190da"⟩, "/us/pl/119/21/tVII/s70523/b", d0⟩
def d118 : Checked :=
  ⟨⟨.yearStart,.after,⟨1997,8,5⟩⟩,"taxable years beginning","after",19970805,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a250 : Amendment := ⟨⟨"US:59/note/id87f96b0a-cef7-11f1-93b7-ecdb8f39b753/0", "46d7775dc71f5c30076648f25378c64bb1f7315f2a9e70e412e6143d253f3c71"⟩, "/us/pl/105/34/tX/s1057/b", d118⟩
def a251 : Amendment := ⟨⟨"US:59/note/id87f96b0a-cef7-11f1-93b7-ecdb8f39b753/1", "46d7775dc71f5c30076648f25378c64bb1f7315f2a9e70e412e6143d253f3c71"⟩, "/us/pl/105/34/tXI/s1103/b", d31⟩
def a252 : Amendment := ⟨⟨"US:59/note/id87f96b0a-cef7-11f1-93b7-ecdb8f39b753/2", "46d7775dc71f5c30076648f25378c64bb1f7315f2a9e70e412e6143d253f3c71"⟩, "/us/pl/105/34/tXII/s1201/c", d31⟩
def a253 : Amendment := ⟨⟨"US:59/note/id87f96b0f-cef7-11f1-93b7-ecdb8f39b753/0", "6944a15c547f562c2c110ecbf7e3fc91563d6b6046c9109962e716ed1b212360"⟩, "/us/pl/100/647/tI/s1014/e/5/B", d10⟩
def a254 : Amendment := ⟨⟨"US:59A/note/id87f96b8e-cef7-11f1-93b7-ecdb8f39b753/0", "bf9fe819f0af7e20bcfdd16e0a42cef937d0da024f3ca2e5e136c3256358a9a2"⟩, "/us/pl/119/21/tVII/s70331/d", d0⟩
def a255 : Amendment := ⟨⟨"US:62/note/id87fe260f-cef7-11f1-93b7-ecdb8f39b753/0", "7201453b33c1c32c30b15c308b7c260347b85a9fc13cd2448008fa135acb15ec"⟩, "/us/pl/116/260/dEE/tII/s212/d", d18⟩
def a256 : Amendment := ⟨⟨"US:62/note/id87fe260f-cef7-11f1-93b7-ecdb8f39b753/1", "7201453b33c1c32c30b15c308b7c260347b85a9fc13cd2448008fa135acb15ec"⟩, "/us/pl/116/136/dA/tII/s2204/c", d55⟩
def a257 : Amendment := ⟨⟨"US:62/note/id87fe2610-cef7-11f1-93b7-ecdb8f39b753/1", "2525218b092f4c980fc95fa946950b6f5becdd92a8cf2612bb07c4dfeb311d42"⟩, "/us/pl/115/123/dD/tII/s41107/b", d1⟩
def a258 : Amendment := ⟨⟨"US:62/note/id87fe2611-cef7-11f1-93b7-ecdb8f39b753/0", "fab8dafe5a0126ab37564bfd26a1e8dc657802a0304204ae980eef59318d8b82"⟩, "/us/pl/115/97/tI/s11011/e", d1⟩
def a259 : Amendment := ⟨⟨"US:62/note/id87fe2613-cef7-11f1-93b7-ecdb8f39b753/0", "0d528d39ad9db60f923bb1135fad3a8a846758287ee23e3b0bf88f114dd9b095"⟩, "/us/pl/113/295/dA/tI/s101/b", d57⟩
def a260 : Amendment := ⟨⟨"US:62/note/id87fe2614-cef7-11f1-93b7-ecdb8f39b753/0", "835a94f4ff0860310791ced9b157775947ee635f49bafad09323265af3c06df5"⟩, "/us/pl/112/240/tII/s201/b", d21⟩
def a261 : Amendment := ⟨⟨"US:62/note/id87fe2615-cef7-11f1-93b7-ecdb8f39b753/0", "f1365145296798ef98ae55c1e13d8fafbee99342044231054e46aacce0d9e2eb"⟩, "/us/pl/111/312/tVII/s721/b", d42⟩
def a262 : Amendment := ⟨⟨"US:62/note/id87fe2616-cef7-11f1-93b7-ecdb8f39b753/0", "80a8d34233e3a93a65544737bc507d0d2eca29d558047237474df79b8897ed1a"⟩, "/us/pl/110/343/dC/tII/s203/b", d28⟩
def a263 : Amendment := ⟨⟨"US:62/note/id87fe2617-cef7-11f1-93b7-ecdb8f39b753/0", "28812f3f40312610465d90d03173ae2caf49be5952ce3feaf0b604f5e266dcb0"⟩, "/us/pl/109/432/dA/tI/s108/b", d4⟩
def a264 : Amendment := ⟨⟨"US:62/note/id87fe2619-cef7-11f1-93b7-ecdb8f39b753/0", "9fd1c35566937d93a854af2d4deee22d939a1bb2b6553b4b6cbf47cdfffe1bf4"⟩, "/us/pl/108/173/tXII/s1201/k", d5⟩
def a265 : Amendment := ⟨⟨"US:62/note/id87fe261a-cef7-11f1-93b7-ecdb8f39b753/0", "637b11684304d99a4d263a00abafa43a1712ddd82f1c0e70a58d4901948862f1"⟩, "/us/pl/107/147/tIV/s406/c", d29⟩
def a266 : Amendment := ⟨⟨"US:62/note/id87fe261d-cef7-11f1-93b7-ecdb8f39b753/0", "7a4878ad0f7c1690385ee49c4fe342865c65933441c0c2c0104130f85fdc20f3"⟩, "/us/pl/104/191/tIII/s301/j", d22⟩
def a267 : Amendment := ⟨⟨"US:62/note/id87fe2620-cef7-11f1-93b7-ecdb8f39b753/1", "afab5d4270c5f1797eac535b0246f527288ae2a48e581cd434dcbb24553f61d2"⟩, "/us/pl/100/485/tVII/s702/b", d10⟩
def a268 : Amendment := ⟨⟨"US:62/note/id87fe2621-cef7-11f1-93b7-ecdb8f39b753/0", "d9e3a84be42e0c55871324f10fd3c10d18ccf27aa77ad4c3418f5ce0ee909c39"⟩, "/us/pl/99/514/tIII/s301/c", d11⟩
def a269 : Amendment := ⟨⟨"US:62/note/id87fe2624-cef7-11f1-93b7-ecdb8f39b753/0", "5df97bd455966a39a6eb4fb1ab30e089c95564cedc257b22c1152984ef2fcbff"⟩, "/us/pl/97/34/tI/s103/d", d17⟩
def d119 : Checked :=
  ⟨⟨.yearStart,.after,⟨1976,12,31⟩⟩,"taxable years beginning","after",19761231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a270 : Amendment := ⟨⟨"US:62/note/id87fe2627-cef7-11f1-93b7-ecdb8f39b753/0", "9edcd36afbf49d7e64ca82b3b38d889fb940d84be453215c753f7ddf6b31d87d"⟩, "/us/pl/94/455/tV/s502/c", d119⟩
def a271 : Amendment := ⟨⟨"US:63/note/id88009779-cef7-11f1-93b7-ecdb8f39b753/0", "f3f1e5756c006de60ec050203cd6eb5fb5d480b91dc5aa9749e014bd6b9482d6"⟩, "/us/pl/119/21/tVII/s70102/c", d20⟩
def a272 : Amendment := ⟨⟨"US:63/note/id88009779-cef7-11f1-93b7-ecdb8f39b753/1", "f3f1e5756c006de60ec050203cd6eb5fb5d480b91dc5aa9749e014bd6b9482d6"⟩, "/us/pl/119/21/tVII/s70202/g", d20⟩
def a273 : Amendment := ⟨⟨"US:63/note/id8800977c-cef7-11f1-93b7-ecdb8f39b753/0", "8d2dccc775f47b92251cb077b8a7dbebe0e1ab4eb069b1faa76bf86f828330b8"⟩, "/us/pl/115/97/tI/s11021/b", d1⟩
def a274 : Amendment := ⟨⟨"US:63/note/id8800977f-cef7-11f1-93b7-ecdb8f39b753/0", "e0f8040a579b6406eb4fc602d09f0d2f96bdd0707ede493c140a6c25bfde10b3"⟩, "/us/pl/110/343/dC/tII/s204/b", d27⟩
def a275 : Amendment := ⟨⟨"US:63/note/id8800977f-cef7-11f1-93b7-ecdb8f39b753/1", "e0f8040a579b6406eb4fc602d09f0d2f96bdd0707ede493c140a6c25bfde10b3"⟩, "/us/pl/110/289/dC/tI/s3012/c", d28⟩
def a276 : Amendment := ⟨⟨"US:63/note/id88009781-cef7-11f1-93b7-ecdb8f39b753/0", "b0c2b88a60303780c599e0f47e1ffe7b2841e71016448afc4deeea795310ab85"⟩, "/us/pl/108/27/tI/s103/c", d6⟩
def a277 : Amendment := ⟨⟨"US:67/note/id880097dc-cef7-11f1-93b7-ecdb8f39b753/0", "9a1354afa42c072e47e5556433afd83adc72e4dfc5012f216d2f5bd1867791e8"⟩, "/us/pl/119/21/tVII/s70110/c", d0⟩
def a278 : Amendment := ⟨⟨"US:67/note/id880097dd-cef7-11f1-93b7-ecdb8f39b753/0", "d07dbb5e4ade64ea6f2bb5966831b5ccae1c866f3d8a71be89a41bb9e7952676"⟩, "/us/pl/115/97/tI/s11045/b", d1⟩
def a279 : Amendment := ⟨⟨"US:67/note/id880097de-cef7-11f1-93b7-ecdb8f39b753/0", "86764c780ea363c4b59d82ff9ef5c6997ac8318418634b4eee55216e74154636"⟩, "/us/pl/105/277/dJ/tIV/s4004/c/2", d11⟩
def a280 : Amendment := ⟨⟨"US:67/note/id880097e1-cef7-11f1-93b7-ecdb8f39b753/0", "f08dbfea594b4a40df8c3b113560c73a89ea80261744586ccfab22ec2b2082e8"⟩, "/us/pl/100/647/tIV/s4011/b", d16⟩
def a281 : Amendment := ⟨⟨"US:68/note/id880307ef-cef7-11f1-93b7-ecdb8f39b753/0", "c2ae1e01bde68e648b884d25a3b2b43e1f17b50b916624294ead281621d9b4ee"⟩, "/us/pl/119/21/tVII/s70111/c", d0⟩
def a282 : Amendment := ⟨⟨"US:68/note/id880307f0-cef7-11f1-93b7-ecdb8f39b753/0", "489a795dc456c0620d61e93f1ed927ecc3e4683f5aa0326e04db04129eda6aae"⟩, "/us/pl/115/97/tI/s11046/b", d1⟩
def a283 : Amendment := ⟨⟨"US:68/note/id880307f2-cef7-11f1-93b7-ecdb8f39b753/0", "8b99f702b8948315b109b4342df1a8aa3140b52cf621b136131f5f3f2408de2f"⟩, "/us/pl/107/16/tI/s103/b", d4⟩
def a284 : Amendment := ⟨⟨"US:68/note/id880307f3-cef7-11f1-93b7-ecdb8f39b753/0", "f254bc27f8b07dfae0acabc581b7144461d77bfb6a4a7611cb80dee765ddb82d"⟩, "/us/pl/105/277/dJ/tIV/s4004/c/3", d9⟩
def d120 : Checked :=
  ⟨⟨.distribution,.after,⟨2023,12,31⟩⟩,"distributions made","after",20231231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a285 : Amendment := ⟨⟨"US:72/note/id880c7dde-cef7-11f1-93b7-ecdb8f39b753/0", "a462dd656d767e4d60512aee46493528218cdef860e5ddec2381be2b4696e635"⟩, "/us/pl/117/328/dT/tI/s115/c", d120⟩
def d121 : Checked :=
  ⟨⟨.plan,.after,⟨2023,12,31⟩⟩,"plan years beginning","after",20231231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a286 : Amendment := ⟨⟨"US:72/note/id880c7dde-cef7-11f1-93b7-ecdb8f39b753/1", "a462dd656d767e4d60512aee46493528218cdef860e5ddec2381be2b4696e635"⟩, "/us/pl/117/328/dT/tI/s127/g", d121⟩
def d122 : Checked :=
  ⟨⟨.distribution,.after,⟨2022,12,29⟩⟩,"distributions made","after",20221229,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a287 : Amendment := ⟨⟨"US:72/note/id880c7dde-cef7-11f1-93b7-ecdb8f39b753/2", "a462dd656d767e4d60512aee46493528218cdef860e5ddec2381be2b4696e635"⟩, "/us/pl/117/328/dT/tIII/s308/c", d122⟩
def a288 : Amendment := ⟨⟨"US:72/note/id880c7dde-cef7-11f1-93b7-ecdb8f39b753/4", "a462dd656d767e4d60512aee46493528218cdef860e5ddec2381be2b4696e635"⟩, "/us/pl/117/328/dT/tIII/s314/b", d120⟩
def a289 : Amendment := ⟨⟨"US:72/note/id880c7dde-cef7-11f1-93b7-ecdb8f39b753/6", "a462dd656d767e4d60512aee46493528218cdef860e5ddec2381be2b4696e635"⟩, "/us/pl/117/328/dT/tIII/s326/b", d122⟩
def a290 : Amendment := ⟨⟨"US:72/note/id880c7dde-cef7-11f1-93b7-ecdb8f39b753/7", "a462dd656d767e4d60512aee46493528218cdef860e5ddec2381be2b4696e635"⟩, "/us/pl/117/328/dT/tIII/s329/b", d122⟩
def a291 : Amendment := ⟨⟨"US:72/note/id880c7dde-cef7-11f1-93b7-ecdb8f39b753/8", "a462dd656d767e4d60512aee46493528218cdef860e5ddec2381be2b4696e635"⟩, "/us/pl/117/328/dT/tIII/s330/b", d122⟩
def a292 : Amendment := ⟨⟨"US:72/note/id880c7dde-cef7-11f1-93b7-ecdb8f39b753/12", "a462dd656d767e4d60512aee46493528218cdef860e5ddec2381be2b4696e635"⟩, "/us/pl/117/328/dT/tIII/s332/c", d121⟩
def d123 : Checked :=
  ⟨⟨.distribution,.after,⟨2019,12,31⟩⟩,"distributions made","after",20191231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a293 : Amendment := ⟨⟨"US:72/note/id880c7ddf-cef7-11f1-93b7-ecdb8f39b753/1", "1514069f2a20cbce722e0e887ea5cc27540290d74648462bf280b0c05e49b437"⟩, "/us/pl/116/94/dO/tI/s113/b", d123⟩
def a294 : Amendment := ⟨⟨"US:72/note/id880c7de6-cef7-11f1-93b7-ecdb8f39b753/0", "b39274d1f211d7fb8190298db2940664cd8e28359f19a6532dc1bd9f4c2a85b6"⟩, "/us/pl/107/16/tIV/s402/h", d29⟩
def a295 : Amendment := ⟨⟨"US:72/note/id880c7de9-cef7-11f1-93b7-ecdb8f39b753/2", "d2301a4862eb615e691c23817c86cd6874cb46d3ba94ede918ecf86f0fbc9501"⟩, "/us/pl/104/188/tI/s1421/e", d22⟩
def a296 : Amendment := ⟨⟨"US:72/note/id880c7de9-cef7-11f1-93b7-ecdb8f39b753/3", "d2301a4862eb615e691c23817c86cd6874cb46d3ba94ede918ecf86f0fbc9501"⟩, "/us/pl/104/188/tI/s1463/b", d22⟩
def d124 : Checked :=
  ⟨⟨.payment,.after,⟨1986,10,22⟩⟩,"payments made","after",19861022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a297 : Amendment := ⟨⟨"US:72/note/id880c7ded-cef7-11f1-93b7-ecdb8f39b753/6", "24fa7c91a333583e91b326aab47196f7622e448735178e594c49b50ee08fcee6"⟩, "/us/pl/99/514/tXVIII/s1898/c/1/C", d124⟩
def d125 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1962,12,31⟩⟩,"taxable years ending","after",19621231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a298 : Amendment := ⟨⟨"US:72/note/id880c7df8-cef7-11f1-93b7-ecdb8f39b753/0", "b5c6a19fb8f194ac7c32b3e151999f9382448ac1bd82b6e66252004705b156c0"⟩, "/us/pl/87/834/s11/c/2", d125⟩
def a299 : Amendment := ⟨⟨"US:74/note/id880eef1e-cef7-11f1-93b7-ecdb8f39b753/0", "21548a9a9fac90af704e458b486796f4fa9dcf618db689d58b2baa1b17fd5def"⟩, "/us/pl/117/2/tIX/s9042/c", d55⟩
def a300 : Amendment := ⟨⟨"US:79/note/id880eef82-cef7-11f1-93b7-ecdb8f39b753/0", "1e767f3610d819b5b17cd5cb9a78680294d319699889f7660aea76bbf459cf62"⟩, "/us/pl/100/647/tV/s5013/b", d10⟩
def d126 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1986,10,22⟩⟩,"taxable years ending","after",19861022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a301 : Amendment := ⟨⟨"US:79/note/id880eef83-cef7-11f1-93b7-ecdb8f39b753/1", "833afc89cd8973522509e54e812ebbc543ce82553ed52db1b94a776597371355"⟩, "/us/pl/99/514/tXVIII/s1827/a/2", d126⟩
def d127 : Checked :=
  ⟨⟨.yearStart,.after,⟨1983,12,31⟩⟩,"taxable years beginning","after",19831231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a302 : Amendment := ⟨⟨"US:79/note/id88113975-cef7-11f1-93b7-ecdb8f39b753/0", "41f2a7eace7dd9812bdf1f635d0522c101641337436b0fcf313276be7d141346"⟩, "/us/pl/97/248/tII/s244/b", d127⟩
def a303 : Amendment := ⟨⟨"US:85/note/id8813aa29-cef7-11f1-93b7-ecdb8f39b753/0", "27c0ca74726a3269c94a2b8e4746887a882a17d0b46da25b25961aefb36148e9"⟩, "/us/pl/111/5/dB/tI/s1007/b", d27⟩
def a304 : Amendment := ⟨⟨"US:86/note/id8813aa76-cef7-11f1-93b7-ecdb8f39b753/0", "ae8494b4fc89b91d0ea8deeef9a9db5b564765baee85d6ca9252ac532fdad16f"⟩, "/us/pl/100/647/tVI/s6009/d", d89⟩
def d128 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1978,8,8⟩⟩,"taxable years ending","after",19780808,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a305 : Amendment := ⟨⟨"US:103/note/id881ad67f-cef7-11f1-93b7-ecdb8f39b753/0", "936264163a92d90d99f191cfaff2a892cf2b872930cc1703c5f6dff32bc524b6"⟩, "/us/pl/95/339/tII/s201/c", d128⟩
def d129 : Checked :=
  ⟨⟨.yearEnd,.from,⟨2001,9,11⟩⟩,"taxable years ending","on or after",20010911,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a306 : Amendment := ⟨⟨"US:104/note/id881d20b5-cef7-11f1-93b7-ecdb8f39b753/0", "c99c4f2118beb8a9fc1b4f1e430bb1a4e519570429714b7743d8ca8063c925b3"⟩, "/us/pl/107/134/tI/s113/c", d129⟩
def a307 : Amendment := ⟨⟨"US:104/note/id881d20b6-cef7-11f1-93b7-ecdb8f39b753/0", "f318aad4cbe120e7a21ac8b0fd946ed2828d6c8de425a0ccc899d3b30110a4d9"⟩, "/us/pl/104/191/tIII/s311/c", d22⟩
def a308 : Amendment := ⟨⟨"US:104/note/id881d20b9-cef7-11f1-93b7-ecdb8f39b753/0", "120885c63a166c7be8eb62d9329da07b475a81633be7cd424591fa62ea82aa3c"⟩, "/us/pl/94/455/tV/s505/e/2", d119⟩
def a309 : Amendment := ⟨⟨"US:105/note/id881f9103-cef7-11f1-93b7-ecdb8f39b753/0", "f344173751bd4f709f27985696cb4369282d6e72c0be478ebaf0b6c1a2e0489d"⟩, "/us/pl/95/30/tIII/s301/a", d119⟩
def a310 : Amendment := ⟨⟨"US:117/note/id8826bdb2-cef7-11f1-93b7-ecdb8f39b753/0", "b833432065bc4f6be508bba79166eaa757c9d0b7b73d86a87303574c76de42e9"⟩, "/us/pl/100/647/tIV/s4001/c", d16⟩
def a311 : Amendment := ⟨⟨"US:117/note/id8826bdb5-cef7-11f1-93b7-ecdb8f39b753/0", "d0c4e5aa5cdaf766d3c87447114a4ff1a8d9f4a8a5243f99f6d60e0e99fdc8f5"⟩, "/us/pl/96/541/s5/a/2", d101⟩
def d130 : Checked :=
  ⟨⟨.contribution,.after,⟨2020,12,31⟩⟩,"contributions made","after",20201231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a312 : Amendment := ⟨⟨"US:118/note/id8826bde4-cef7-11f1-93b7-ecdb8f39b753/0", "a6aa06e6f46baaca210f3ba3a19cee84a0c733356daf65403db57d22ffe6742b"⟩, "/us/pl/117/58/dH/tVI/s80601/b", d130⟩
def d131 : Checked :=
  ⟨⟨.contribution,.after,⟨1976,1,31⟩⟩,"contributions made","after",19760131,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a313 : Amendment := ⟨⟨"US:118/note/id88292dea-cef7-11f1-93b7-ecdb8f39b753/0", "4a07b2af34ba3af42ff56165366e4d725604266217bf1a88f677cea2f8ac2586"⟩, "/us/pl/95/600/tIII/s364/b", d131⟩
def a314 : Amendment := ⟨⟨"US:119/note/id88292e1a-cef7-11f1-93b7-ecdb8f39b753/0", "debb4e039f2e2df9458c8e6519dd2a6d63c232c2192ea6f9ef18f8d94aef9dcc"⟩, "/us/pl/104/188/tI/s1123/b", d7⟩
def a315 : Amendment := ⟨⟨"US:119/note/id88292e1c-cef7-11f1-93b7-ecdb8f39b753/0", "90aa3f4804015f98c2fa4960ddb704534c84b9ec9d80b1d2641ec7ff1efc680e"⟩, "/us/pl/99/514/tXI/s1164/b", d64⟩
def a316 : Amendment := ⟨⟨"US:121/note/id882b7786-cef7-11f1-93b7-ecdb8f39b753/1", "578a377cf1d9e0125a2338cfde52f537ef605da3081534e2b56c8e8ded8ada86"⟩, "/us/pl/110/245/tI/s110/b", d28⟩
def a317 : Amendment := ⟨⟨"US:121/note/id882b7792-cef7-11f1-93b7-ecdb8f39b753/0", "6d83f72443c3de7438566030e988675914f282fe261f77eddc0816220aa4aec4"⟩, "/us/pl/94/455/tXIV/s1404/b", d119⟩
def a318 : Amendment := ⟨⟨"US:125/note/id882de924-cef7-11f1-93b7-ecdb8f39b753/0", "697eed42a840fe027cdf9f7707ce5fe582749156fee15739f9caffeef8301033"⟩, "/us/pl/111/148/tI/s1515/c", d57⟩
def a319 : Amendment := ⟨⟨"US:125/note/id882de924-cef7-11f1-93b7-ecdb8f39b753/1", "697eed42a840fe027cdf9f7707ce5fe582749156fee15739f9caffeef8301033"⟩, "/us/pl/111/148/tIX/s9005/b", d26⟩
def a320 : Amendment := ⟨⟨"US:125/note/id882de924-cef7-11f1-93b7-ecdb8f39b753/3", "697eed42a840fe027cdf9f7707ce5fe582749156fee15739f9caffeef8301033"⟩, "/us/pl/111/152/tI/s1403/a", d2⟩
def d132 : Checked :=
  ⟨⟨.distribution,.after,⟨2008,6,17⟩⟩,"distributions made","after",20080617,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a321 : Amendment := ⟨⟨"US:125/note/id882de925-cef7-11f1-93b7-ecdb8f39b753/0", "3d9502ebff8f8edbca645b5078275e6b7f8363a5fb35579d94f5096dec0d01d4"⟩, "/us/pl/110/245/tI/s114/b", d132⟩
def d133 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1987,12,31⟩⟩,"taxable years ending","after",19871231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a322 : Amendment := ⟨⟨"US:125/note/id882de92a-cef7-11f1-93b7-ecdb8f39b753/0", "7b7cd9763b16d139777e3aa541bc0c5f6cd7b874c320eaf73dea3161ee6ea052"⟩, "/us/pl/100/647/tIV/s4002/c", d133⟩
def d134 : Checked :=
  ⟨⟨.plan,.after,⟨1978,12,31⟩⟩,"plan years beginning","after",19781231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a323 : Amendment := ⟨⟨"US:125/note/id882de92e-cef7-11f1-93b7-ecdb8f39b753/0", "0a1f3fe11bc2fe5d8009a56dc9cb4b33d9f56fefaeb6b39143920857da54ab07"⟩, "/us/pl/96/222/tI/s101/a/6/B", d134⟩
def d135 : Checked :=
  ⟨⟨.payment,.after,⟨2025,12,31⟩⟩,"payments made","after",20251231,
   some false, some false, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a324 : Amendment := ⟨⟨"US:127/note/id882de979-cef7-11f1-93b7-ecdb8f39b753/0", "26c06ed23368ad90daf7dbd4c2e8dfb2cd51a5fb4fac106b2c98962cfa7a821a"⟩, "/us/pl/119/21/tVII/s70412/c", d135⟩
def d136 : Checked :=
  ⟨⟨.payment,.after,⟨2020,12,31⟩⟩,"payments made","after",20201231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a325 : Amendment := ⟨⟨"US:127/note/id882de97a-cef7-11f1-93b7-ecdb8f39b753/0", "2508c02547cd9efd65913c3bf9c7002eea18a9862c540e8258243e79635f70fe"⟩, "/us/pl/116/260/dEE/tI/s120/b", d136⟩
def d137 : Checked :=
  ⟨⟨.payment,.after,⟨2020,3,27⟩⟩,"payments made","after",20200327,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a326 : Amendment := ⟨⟨"US:127/note/id882de97a-cef7-11f1-93b7-ecdb8f39b753/1", "2508c02547cd9efd65913c3bf9c7002eea18a9862c540e8258243e79635f70fe"⟩, "/us/pl/116/136/dA/tII/s2206/c", d137⟩
def a327 : Amendment := ⟨⟨"US:127/note/id882de97d-cef7-11f1-93b7-ecdb8f39b753/0", "17ff3e6b4a5038e66341cc1c9c0ae8067c6f24347927c19acd5874372fa08bf1"⟩, "/us/pl/105/34/tII/s221/b", d22⟩
def a328 : Amendment := ⟨⟨"US:127/note/id8830326f-cef7-11f1-93b7-ecdb8f39b753/0", "391994914de9d4238a30d118ed104a075880207d4f3d27a2a202baf0f365aff6"⟩, "/us/pl/103/66/tXIII/s13101/c/1", d87⟩
def d138 : Checked :=
  ⟨⟨.yearStart,.after,⟨1991,12,31⟩⟩,"taxable years beginning","after",19911231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a329 : Amendment := ⟨⟨"US:127/note/id88303270-cef7-11f1-93b7-ecdb8f39b753/0", "79de86afc4d73ec0eb1bfd964a6de1e01dab53fba52d05fa5802bdcbc9825f42"⟩, "/us/pl/102/227/tI/s103/b", d138⟩
def a330 : Amendment := ⟨⟨"US:127/note/id88303272-cef7-11f1-93b7-ecdb8f39b753/0", "de8a452c3037826b871aa857ca23c0623e6fe5cb0a018e13d1475a504d058019"⟩, "/us/pl/101/239/tVII/s7101/c", d10⟩
def a331 : Amendment := ⟨⟨"US:128/note/id8830328b-cef7-11f1-93b7-ecdb8f39b753/0", "960deca74c2b54c138c8ff40536e1f4188f9be96621b524f6292295a319a3183"⟩, "/us/pl/119/21/tVII/s70204/e", d0⟩
def a332 : Amendment := ⟨⟨"US:129/note/id883032c3-cef7-11f1-93b7-ecdb8f39b753/0", "fb227f8f6d26a20e04d5b2c8cd6bd7b9a35afe1d368b4a80ceb98fc435526b2a"⟩, "/us/pl/119/21/tVII/s70404/b", d0⟩
def a333 : Amendment := ⟨⟨"US:129/note/id883032c4-cef7-11f1-93b7-ecdb8f39b753/0", "c4b217e2a991d1d9e3b3a210ed41743f4e6e49ecc40322927e5194d86e900d6d"⟩, "/us/pl/117/2/tIX/s9632/b", d18⟩
def a334 : Amendment := ⟨⟨"US:129/note/id883032c9-cef7-11f1-93b7-ecdb8f39b753/0", "6ff2113b7bcade26e944f8f935dc6b8bb09b774024d965c8f7d79710d886d4b2"⟩, "/us/pl/99/514/tXI/s1163/c", d11⟩
def d139 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1982,12,31⟩⟩,"taxable years ending","after",19821231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a335 : Amendment := ⟨⟨"US:130/note/id883032ec-cef7-11f1-93b7-ecdb8f39b753/0", "6cb4bfab837e81e6e519fe1b61a7157ebfa07333dee24c10152836a32224f2f5"⟩, "/us/pl/97/473/tI/s101/c", d139⟩
def a336 : Amendment := ⟨⟨"US:131/note/id8832a40d-cef7-11f1-93b7-ecdb8f39b753/0", "8b7fb942fbbb1313561b243bbcba2c72127f33f5b9e2231b922007fd3109bb1b"⟩, "/us/pl/107/147/tIV/s404/d", d29⟩
def a337 : Amendment := ⟨⟨"US:131/note/id8832a40e-cef7-11f1-93b7-ecdb8f39b753/0", "7252ef2938b06633c34e79e2c25b1133c5a5ae0445a41ef9dc048ade2bcd3994"⟩, "/us/pl/99/514/tXVII/s1707/b", d64⟩
def a338 : Amendment := ⟨⟨"US:131/note/id8832a40f-cef7-11f1-93b7-ecdb8f39b753/0", "fb84ad7802cceb5d7252fa24501f3c90dee62b7bb8a58c066278db2c8416bfcd"⟩, "/us/pl/97/473/tI/s102/c", d14⟩
def a339 : Amendment := ⟨⟨"US:132/note/id8832a492-cef7-11f1-93b7-ecdb8f39b753/0", "d92bbc8a0d9a79d9a8e47887f572ce68106b86ca9f2f5633c244c1a4d36479e3"⟩, "/us/pl/119/21/tVII/s70112/d", d0⟩
def a340 : Amendment := ⟨⟨"US:132/note/id8832a492-cef7-11f1-93b7-ecdb8f39b753/1", "d92bbc8a0d9a79d9a8e47887f572ce68106b86ca9f2f5633c244c1a4d36479e3"⟩, "/us/pl/119/21/tVII/s70113/e", d0⟩
def a341 : Amendment := ⟨⟨"US:132/note/id8832a494-cef7-11f1-93b7-ecdb8f39b753/0", "2092fee232ce21f2394924fecd3058f443d0869cb97febd106d3a583e0a03d82"⟩, "/us/pl/115/97/tI/s11047/b", d1⟩
def a342 : Amendment := ⟨⟨"US:132/note/id8832a494-cef7-11f1-93b7-ecdb8f39b753/1", "2092fee232ce21f2394924fecd3058f443d0869cb97febd106d3a583e0a03d82"⟩, "/us/pl/115/97/tI/s11048/b", d1⟩
def a343 : Amendment := ⟨⟨"US:132/note/id8832a49a-cef7-11f1-93b7-ecdb8f39b753/0", "24994c1cd27797c73f8e88caee0bc594816d51de0d88991eba2be83e02bb5c7a"⟩, "/us/pl/110/343/dB/tII/s211/e", d27⟩
def d140 : Checked :=
  ⟨⟨.payment,.after,⟨2003,11,11⟩⟩,"payments made","after",20031111,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a344 : Amendment := ⟨⟨"US:132/note/id8832a49c-cef7-11f1-93b7-ecdb8f39b753/0", "139cbbc0e36060f86c01604c55ff7f5465cdc3db25162e9f0b39d32f89ec0c1d"⟩, "/us/pl/108/121/tI/s103/c", d140⟩
def a345 : Amendment := ⟨⟨"US:132/note/id8832a49e-cef7-11f1-93b7-ecdb8f39b753/0", "e85875916b775128fb423c92bfe05414c9a8d17c89527ca0fd9c9ab0df3509f1"⟩, "/us/pl/105/178/tIX/s9010/a/2", d31⟩
def a346 : Amendment := ⟨⟨"US:132/note/id8832a49e-cef7-11f1-93b7-ecdb8f39b753/1", "e85875916b775128fb423c92bfe05414c9a8d17c89527ca0fd9c9ab0df3509f1"⟩, "/us/pl/105/178/tIX/s9010/b/3", d30⟩
def a347 : Amendment := ⟨⟨"US:132/note/id8832a49e-cef7-11f1-93b7-ecdb8f39b753/2", "e85875916b775128fb423c92bfe05414c9a8d17c89527ca0fd9c9ab0df3509f1"⟩, "/us/pl/105/178/tIX/s9010/c/3", d29⟩
def a348 : Amendment := ⟨⟨"US:132/note/id8832a49f-cef7-11f1-93b7-ecdb8f39b753/0", "e315987fca94952eea0f285c9cf32234a8371964d1fa7a3e6192e28af1f79993"⟩, "/us/pl/105/34/tIX/s970/b", d31⟩
def a349 : Amendment := ⟨⟨"US:132/note/id8832a49f-cef7-11f1-93b7-ecdb8f39b753/1", "e315987fca94952eea0f285c9cf32234a8371964d1fa7a3e6192e28af1f79993"⟩, "/us/pl/105/34/tX/s1072/b", d31⟩
def a350 : Amendment := ⟨⟨"US:132/note/id8832a4a0-cef7-11f1-93b7-ecdb8f39b753/0", "4bb375a5d75472c1f5c99ee714c47775fa8036f0e89e47653e8f0b5d2bc1a226"⟩, "/us/pl/103/66/tXIII/s13101/c/2", d10⟩
def a351 : Amendment := ⟨⟨"US:134/note/id88351502-cef7-11f1-93b7-ecdb8f39b753/1", "e8d93ca45ec87bd0daa28ee27555315557c5e542235f7aa5a0e5b533d93a2955"⟩, "/us/pl/108/121/tI/s106/c", d6⟩
def a352 : Amendment := ⟨⟨"US:134/note/id88351503-cef7-11f1-93b7-ecdb8f39b753/0", "80ead5a07861a8c2d540a992234ef6212bfcc81309fc019ff2559657173f6653"⟩, "/us/pl/100/647/tI/s1011B/f/2/B", d11⟩
def a353 : Amendment := ⟨⟨"US:134/note/id88351504-cef7-11f1-93b7-ecdb8f39b753/0", "65549a9c75639be535af0c8482153992c340b2ad95892acb3815fce6febe48b4"⟩, "/us/pl/100/647/tI/s1011B/f/4", d12⟩
def a354 : Amendment := ⟨⟨"US:138/note/id88375e96-cef7-11f1-93b7-ecdb8f39b753/0", "91372caa4254420a27aa3104549532fdc31a23abfb5b5e9b8416c06858009727"⟩, "/us/pl/105/33/tIV/s4006/c", d30⟩
def a355 : Amendment := ⟨⟨"US:139/note/id88375eb4-cef7-11f1-93b7-ecdb8f39b753/0", "64221ea3e67f8665801211272ddfb5f3145bfc32eeeccd1a3ad4095bdbaefce8"⟩, "/us/pl/107/134/tI/s111/c", d129⟩
def a356 : Amendment := ⟨⟨"US:139A/note/id88375ebd-cef7-11f1-93b7-ecdb8f39b753/0", "7c34c0fb069fa46d006c76499c9089f1dbc227680ac55ac43dd4a069bce65ae3"⟩, "/us/pl/111/152/tI/s1407", d2⟩
def a357 : Amendment := ⟨⟨"US:139B/note/id88375ed3-cef7-11f1-93b7-ecdb8f39b753/0", "57e74939dbebf4f8eb84f1dff8df2c2d5d11f900d927be5c767db7264392a406"⟩, "/us/pl/116/260/dEE/tI/s103/b", d18⟩
def a358 : Amendment := ⟨⟨"US:139B/note/id88375ed4-cef7-11f1-93b7-ecdb8f39b753/0", "54146cbf4e8d3b02544ea770a1d871b815b0b8b070d989db1d39e47d151115b5"⟩, "/us/pl/116/94/dO/tIII/s301/d", d55⟩
def a359 : Amendment := ⟨⟨"US:139B/note/id88375ed5-cef7-11f1-93b7-ecdb8f39b753/0", "34b6de1c366bff0cb20759019f5268951b36390c856c6252fdb1ce63062012f7"⟩, "/us/pl/110/142/s5/c", d28⟩
def a360 : Amendment := ⟨⟨"US:139G/note/id8839d038-cef7-11f1-93b7-ecdb8f39b753/0", "a72df41e60c9aac64c4bb2c8858526fff1c8a6f34f27f69eb782f98a257de038"⟩, "/us/pl/115/97/tI/s13821/a/3", d86⟩
def a361 : Amendment := ⟨⟨"US:139I/note/id8839d044-cef7-11f1-93b7-ecdb8f39b753/0", "8b17f18607e38974fe9e95c0f07ddf3f0048cfc8e7a337a229696ee910fdfc99"⟩, "/us/pl/117/2/tIX/s9501/b/4/C", d52⟩
def d141 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2025,7,4⟩⟩,"taxable years ending","after",20250704,
   some false, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a362 : Amendment := ⟨⟨"US:139L/note/id8839d075-cef7-11f1-93b7-ecdb8f39b753/0", "bb635cea5abf34075e63033f13996a32a082c7d3089de4a2931f0d99d5c20477"⟩, "/us/pl/119/21/tVII/s70435/c", d141⟩
def d142 : Checked :=
  ⟨⟨.bond,.after,⟨1987,6,10⟩⟩,"bonds issued","after",19870610,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a363 : Amendment := ⟨⟨"US:141/note/id8839d0fc-cef7-11f1-93b7-ecdb8f39b753/4", "b442ae3cf754d1ec88517568ddd81ba7c7bed5984322cf3d913f4c32b8729289"⟩, "/us/pl/100/647/tI/s1013/e/2/B", d142⟩
def d143 : Checked :=
  ⟨⟨.bond,.after,⟨2021,11,15⟩⟩,"bonds issued","after",20211115,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a364 : Amendment := ⟨⟨"US:142/note/id8845b717-cef7-11f1-93b7-ecdb8f39b753/1", "11ea5990926c059eda00e5c7247a79697855b0b4bb55435d18e55a523b7f4cd8"⟩, "/us/pl/117/58/dH/tIV/s80403/b", d143⟩
def d144 : Checked :=
  ⟨⟨.bond,.after,⟨2004,12,31⟩⟩,"bonds issued","after",20041231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a365 : Amendment := ⟨⟨"US:142/note/id8845b71c-cef7-11f1-93b7-ecdb8f39b753/0", "f6f6c5c6a71a311fc5437434e4349fe29ece8a791c078b69dba099b1d556d2a9"⟩, "/us/pl/108/357/tVII/s701/e", d144⟩
def d145 : Checked :=
  ⟨⟨.bond,.after,⟨2001,12,31⟩⟩,"bonds issued","after",20011231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a366 : Amendment := ⟨⟨"US:142/note/id8845b71d-cef7-11f1-93b7-ecdb8f39b753/0", "0eb4cf3d5239a3f9d314c7d769a3a583104ca3accabda5aeef950c06757762d4"⟩, "/us/pl/107/16/tIV/s422/f", d145⟩
def d146 : Checked :=
  ⟨⟨.bond,.after,⟨1992,10,24⟩⟩,"bonds issued","after",19921024,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a367 : Amendment := ⟨⟨"US:142/note/id8845b71e-cef7-11f1-93b7-ecdb8f39b753/1", "cbe784c9e93186293dfdd99bf5a4c1e9a78c4d99174ec6ec215c667ca1d00c0e"⟩, "/us/pl/102/486/tXIX/s1921/c", d146⟩
def d147 : Checked :=
  ⟨⟨.bond,.after,⟨1988,11,10⟩⟩,"bonds issued","after",19881110,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a368 : Amendment := ⟨⟨"US:142/note/id8845b720-cef7-11f1-93b7-ecdb8f39b753/0", "f133a16c7640656f4a248d12b8e2c880cc9aa36a9055c67d52770327f30f6fd5"⟩, "/us/pl/100/647/tVI/s6180/c", d147⟩
def a369 : Amendment := ⟨⟨"US:143/note/id884a714f-cef7-11f1-93b7-ecdb8f39b753/1", "6bc3235c524bdb41b17efd3129505448c0853de2444173d98165949ec2f0fc26"⟩, "/us/pl/110/289/dC/tI/s3021/c", d111⟩
def d148 : Checked :=
  ⟨⟨.bond,.after,⟨2008,5,1⟩⟩,"bonds issued","after",20080501,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a370 : Amendment := ⟨⟨"US:143/note/id884a714f-cef7-11f1-93b7-ecdb8f39b753/2", "6bc3235c524bdb41b17efd3129505448c0853de2444173d98165949ec2f0fc26"⟩, "/us/pl/110/289/dC/tI/s3026/b", d148⟩
def d149 : Checked :=
  ⟨⟨.bond,.after,⟨2007,12,31⟩⟩,"bonds issued","after",20071231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a371 : Amendment := ⟨⟨"US:143/note/id884a714f-cef7-11f1-93b7-ecdb8f39b753/3", "6bc3235c524bdb41b17efd3129505448c0853de2444173d98165949ec2f0fc26"⟩, "/us/pl/110/245/tI/s103/d", d149⟩
def d150 : Checked :=
  ⟨⟨.bond,.after,⟨2006,12,20⟩⟩,"bonds issued","after",20061220,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a372 : Amendment := ⟨⟨"US:143/note/id884a7150-cef7-11f1-93b7-ecdb8f39b753/1", "a9925d9cf8ce1987f38fd6d2589fdc374ac89a7fbe9205883cef13c1d272e85d"⟩, "/us/pl/109/432/dA/tIV/s416/b", d150⟩
def d151 : Checked :=
  ⟨⟨.bond,.from,⟨2006,5,17⟩⟩,"bonds issued","on or after",20060517,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a373 : Amendment := ⟨⟨"US:143/note/id884a7150-cef7-11f1-93b7-ecdb8f39b753/2", "a9925d9cf8ce1987f38fd6d2589fdc374ac89a7fbe9205883cef13c1d272e85d"⟩, "/us/pl/109/222/tII/s203/a/2", d151⟩
def d152 : Checked :=
  ⟨⟨.bond,.after,⟨1992,6,30⟩⟩,"bonds issued","after",19920630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a374 : Amendment := ⟨⟨"US:143/note/id884a7153-cef7-11f1-93b7-ecdb8f39b753/0", "74666b85a8de85252d17a0f6d731faf7fefccde743e7e9db8fcf140d2718f781"⟩, "/us/pl/103/66/tXIII/s13141/f/1", d152⟩
def d153 : Checked :=
  ⟨⟨.bond,.after,⟨1991,12,31⟩⟩,"bonds issued","after",19911231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a375 : Amendment := ⟨⟨"US:143/note/id884a7154-cef7-11f1-93b7-ecdb8f39b753/0", "d2983ac524d2c464aeb77fa6024b8dce8ce7740b74792961e300e8f3a2f2b0d1"⟩, "/us/pl/102/227/tI/s108/c/1", d153⟩
def a376 : Amendment := ⟨⟨"US:144/note/id884ce2ec-cef7-11f1-93b7-ecdb8f39b753/0", "e00adbfc348315a5eb0a6697169ede2aa2a466bfe65405b31a8fed83d7bc8a5d"⟩, "/us/pl/103/66/tXIII/s13122/b", d152⟩
def a377 : Amendment := ⟨⟨"US:144/note/id884ce2ed-cef7-11f1-93b7-ecdb8f39b753/0", "aacbaec04de894d537b2f741ddf50b5666ff8bd130c88bc3ad60edfa4fc0b7ef"⟩, "/us/pl/102/227/tI/s109/b", d153⟩
def d154 : Checked :=
  ⟨⟨.bond,.after,⟨1990,9,30⟩⟩,"bonds issued","after",19900930,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a378 : Amendment := ⟨⟨"US:144/note/id884ce2ee-cef7-11f1-93b7-ecdb8f39b753/0", "fc4c4c449a98781625e399ff3a0147f7f617051e0d79d25eb2ba2424a4d241b1"⟩, "/us/pl/101/508/tXI/s11409/b", d154⟩
def d155 : Checked :=
  ⟨⟨.bond,.after,⟨1993,12,31⟩⟩,"bonds issued","after",19931231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a379 : Amendment := ⟨⟨"US:146/note/id884ce3a1-cef7-11f1-93b7-ecdb8f39b753/0", "f1a158d23e0c3c7ec4684b7af2152591a7817be3a99c24c48801311aa54fb035"⟩, "/us/pl/103/66/tXIII/s13121/b", d155⟩
def d156 : Checked :=
  ⟨⟨.bond,.after,⟨2008,6,18⟩⟩,"bonds issued","after",20080618,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a380 : Amendment := ⟨⟨"US:147/note/id884f541c-cef7-11f1-93b7-ecdb8f39b753/0", "d51ed07e3d71f4a6f21d82d03be38b9bae25bcca46a5cd46e58bedf9f2c859eb"⟩, "/us/pl/110/246/s4/a", d156⟩
def d157 : Checked :=
  ⟨⟨.bond,.after,⟨1996,8,20⟩⟩,"bonds issued","after",19960820,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a381 : Amendment := ⟨⟨"US:147/note/id884f541e-cef7-11f1-93b7-ecdb8f39b753/0", "7eecb823192e450c998d5b60577e7bcec0bb10d33bd1dc12b89791babf7bb31a"⟩, "/us/pl/104/188/tI/s1117/c", d157⟩
def d158 : Checked :=
  ⟨⟨.bond,.after,⟨1987,6,30⟩⟩,"bonds issued","after",19870630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a382 : Amendment := ⟨⟨"US:147/note/id884f5421-cef7-11f1-93b7-ecdb8f39b753/0", "424b6093c4184f04fc370d4614f31131b61e934e01fe51815a6198743882b063"⟩, "/us/pl/100/647/tI/s1013/a/13/C", d158⟩
def d159 : Checked :=
  ⟨⟨.bond,.after,⟨2006,5,17⟩⟩,"bonds issued","after",20060517,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a383 : Amendment := ⟨⟨"US:148/note/id88519dc9-cef7-11f1-93b7-ecdb8f39b753/0", "4724f86cb5ec1dae28defeb0355c9804a182f22e4e2534f4c2a652744d2b0879"⟩, "/us/pl/109/222/tV/s508/e", d159⟩
def d160 : Checked :=
  ⟨⟨.bond,.after,⟨1997,12,31⟩⟩,"bonds issued","after",19971231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a384 : Amendment := ⟨⟨"US:148/note/id88519dcc-cef7-11f1-93b7-ecdb8f39b753/0", "ac9f27a71682e13f8e265f788b90770d30ec3fda82148d88bd5903a15373495c"⟩, "/us/pl/105/34/tII/s223/b", d160⟩
def d161 : Checked :=
  ⟨⟨.bond,.after,⟨1989,12,19⟩⟩,"bonds issued","after",19891219,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a385 : Amendment := ⟨⟨"US:148/note/id88519dce-cef7-11f1-93b7-ecdb8f39b753/0", "827ffc6d7085e581a45c26ba0af38a9cb407c3cce02514e5883477756ea61baa"⟩, "/us/pl/101/239/tVII/s7652/e", d161⟩
def a386 : Amendment := ⟨⟨"US:148/note/id88519dcf-cef7-11f1-93b7-ecdb8f39b753/0", "584130456d3981b86d23d7b6035cdc0aa08d361d5eda0ca291216ec53d1ee21a"⟩, "/us/pl/100/647/tI/s1013/a/16/B", d158⟩
def a387 : Amendment := ⟨⟨"US:148/note/id88519dcf-cef7-11f1-93b7-ecdb8f39b753/3", "584130456d3981b86d23d7b6035cdc0aa08d361d5eda0ca291216ec53d1ee21a"⟩, "/us/pl/100/647/tVI/s6177/c", d147⟩
def d162 : Checked :=
  ⟨⟨.bond,.after,⟨1988,12,31⟩⟩,"bonds issued","after",19881231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a388 : Amendment := ⟨⟨"US:148/note/id88519dcf-cef7-11f1-93b7-ecdb8f39b753/5", "584130456d3981b86d23d7b6035cdc0aa08d361d5eda0ca291216ec53d1ee21a"⟩, "/us/pl/100/647/tVI/s6183/b", d162⟩
def d163 : Checked :=
  ⟨⟨.bond,.after,⟨1988,10,21⟩⟩,"bonds issued","after",19881021,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a389 : Amendment := ⟨⟨"US:150/note/id88540eb8-cef7-11f1-93b7-ecdb8f39b753/0", "a415f356ccbb4d73b226ab408e1dcc3e100ec1121daa4d594f4ae0c1dae7b4e8"⟩, "/us/pl/100/647/tI/s1013/a/24/B", d163⟩
def a390 : Amendment := ⟨⟨"US:150/note/id88540eb8-cef7-11f1-93b7-ecdb8f39b753/1", "a415f356ccbb4d73b226ab408e1dcc3e100ec1121daa4d594f4ae0c1dae7b4e8"⟩, "/us/pl/100/647/tVI/s6182/c", d147⟩
def a391 : Amendment := ⟨⟨"US:151/note/id88567fe4-cef7-11f1-93b7-ecdb8f39b753/0", "c31362e8318358838ae4173f319f29b9f0552ca901f924bf3b2d739ada779b5c"⟩, "/us/pl/119/21/tVII/s70103/c", d20⟩
def a392 : Amendment := ⟨⟨"US:151/note/id88567fe9-cef7-11f1-93b7-ecdb8f39b753/0", "be122846cdc7ff422ab913c97f1ef2c3a2fd879187e50bb32c54d4e3daf1b7c6"⟩, "/us/pl/107/16/tI/s102/b", d4⟩
def d164 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2000,12,21⟩⟩,"taxable years ending","after",20001221,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a393 : Amendment := ⟨⟨"US:151/note/id88567fea-cef7-11f1-93b7-ecdb8f39b753/0", "e6164b75f1a63ceb8563b672e8da443bd65040138f168ff672148c0fc695a88e"⟩, "/us/pl/106/554/s1/a/7/tIII/s306/b", d164⟩
def a394 : Amendment := ⟨⟨"US:151/note/id88567fee-cef7-11f1-93b7-ecdb8f39b753/0", "b4c2b46c2ee59968b136080fd22074cd938a620a54eb79f231faf4895810f4bd"⟩, "/us/pl/100/647/tVI/s6010/b", d10⟩
def a395 : Amendment := ⟨⟨"US:151/note/id88567ff0-cef7-11f1-93b7-ecdb8f39b753/0", "947d7aadea53944112485160a19b5e6e2c41d366e856333b853161ab85a337fe"⟩, "/us/pl/98/369/dA/tIV/s426/b", d12⟩
def d165 : Checked :=
  ⟨⟨.yearStart,.after,⟨1976,10,4⟩⟩,"taxable years beginning","after",19761004,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a396 : Amendment := ⟨⟨"US:152/note/id8856807e-cef7-11f1-93b7-ecdb8f39b753/0", "ed1bc683a125b7e1d074a47dabaf28d99acdb611df71155f4266b46bfdd0a276"⟩, "/us/pl/94/455/tXXI/s2139/b", d165⟩
def d166 : Checked :=
  ⟨⟨.yearStart,.after,⟨1958,12,31⟩⟩,"taxable years beginning","after",19581231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a397 : Amendment := ⟨⟨"US:152/note/id88568082-cef7-11f1-93b7-ecdb8f39b753/0", "b984a109cfdfadafe763c924544f4c6efc42c5a2dfe4a1d206c83d40c1d0253b"⟩, "/us/pl/86/376/s1/b", d166⟩
def a398 : Amendment := ⟨⟨"US:162/note/id885b3a6e-cef7-11f1-93b7-ecdb8f39b753/0", "f4fd185107d307c3cf097b0c2840440d9c140080ece610e97fc54d1d92dc17cf"⟩, "/us/pl/119/21/tVII/s70603/b", d0⟩
def d167 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2017,12,22⟩⟩,"amounts paid or incurred","after",20171222,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a399 : Amendment := ⟨⟨"US:162/note/id885b3a6f-cef7-11f1-93b7-ecdb8f39b753/1", "713d190e0e436a2dbf279a5e896a1e624cfae9406b4e9015436a76a3e78d7a78"⟩, "/us/pl/115/97/tI/s13307/b", d167⟩
def d168 : Checked :=
  ⟨⟨.paidIncurred,.from,⟨2017,12,22⟩⟩,"amounts paid or incurred","on or after",20171222,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a400 : Amendment := ⟨⟨"US:162/note/id885b3a6f-cef7-11f1-93b7-ecdb8f39b753/2", "713d190e0e436a2dbf279a5e896a1e624cfae9406b4e9015436a76a3e78d7a78"⟩, "/us/pl/115/97/tI/s13308/c", d168⟩
def a401 : Amendment := ⟨⟨"US:162/note/id885b3a6f-cef7-11f1-93b7-ecdb8f39b753/3", "713d190e0e436a2dbf279a5e896a1e624cfae9406b4e9015436a76a3e78d7a78"⟩, "/us/pl/115/97/tI/s13311/b", d34⟩
def a402 : Amendment := ⟨⟨"US:162/note/id885b3a6f-cef7-11f1-93b7-ecdb8f39b753/4", "713d190e0e436a2dbf279a5e896a1e624cfae9406b4e9015436a76a3e78d7a78"⟩, "/us/pl/115/97/tI/s13531/b", d1⟩
def a403 : Amendment := ⟨⟨"US:162/note/id885d8462-cef7-11f1-93b7-ecdb8f39b753/0", "580f488a2a4e66d9c0a2969f1e17df07790a831217691e9958e847a94a6748c0"⟩, "/us/pl/111/240/tII/s2042/b", d42⟩
def d169 : Checked :=
  ⟨⟨.yearEnd,.from,⟨2008,10,3⟩⟩,"taxable years ending","on or after",20081003,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a404 : Amendment := ⟨⟨"US:162/note/id885d8463-cef7-11f1-93b7-ecdb8f39b753/0", "f9247d0a7d91b86015cf260794011601e95718190e6ad8d3b54d7bdccff86f42"⟩, "/us/pl/110/343/dA/tIII/s302/c/1", d169⟩
def a405 : Amendment := ⟨⟨"US:162/note/id885d8464-cef7-11f1-93b7-ecdb8f39b753/0", "d34cfbee676f20f798b82e073527ac8809b0c98c664f72b3f2a01a364753714c"⟩, "/us/pl/108/357/tIII/s318/c", d5⟩
def a406 : Amendment := ⟨⟨"US:162/note/id885d8466-cef7-11f1-93b7-ecdb8f39b753/0", "c5f060f4b5448d09bfa97abaddd9d470574b25208ca846668e35fdfce2ed0b49"⟩, "/us/pl/105/277/dJ/tII/s2002/b", d30⟩
def a407 : Amendment := ⟨⟨"US:162/note/id885d8467-cef7-11f1-93b7-ecdb8f39b753/0", "fabacbe3f60411a562e91b0a42493bd3e2ffecd76b3880e4a13bf828e9a254fc"⟩, "/us/pl/105/34/tIX/s934/b", d22⟩
def a408 : Amendment := ⟨⟨"US:162/note/id885d8467-cef7-11f1-93b7-ecdb8f39b753/1", "fabacbe3f60411a562e91b0a42493bd3e2ffecd76b3880e4a13bf828e9a254fc"⟩, "/us/pl/105/34/tXII/s1203/c", d31⟩
def a409 : Amendment := ⟨⟨"US:162/note/id885d8468-cef7-11f1-93b7-ecdb8f39b753/0", "b40359fbfb57262b52d656f2725fb2c5e5e2d48d97e2ae7e1bbf9df558fdd32e"⟩, "/us/pl/104/191/tIII/s322/c", d22⟩
def a410 : Amendment := ⟨⟨"US:162/note/id885d846a-cef7-11f1-93b7-ecdb8f39b753/0", "88b0e980c6e3b4556afca90dd680e5438f3a086cac4b21f46dd20ffe01e9a556"⟩, "/us/pl/103/66/tXIII/s13174/a/3", d87⟩
def a411 : Amendment := ⟨⟨"US:162/note/id885d846a-cef7-11f1-93b7-ecdb8f39b753/1", "88b0e980c6e3b4556afca90dd680e5438f3a086cac4b21f46dd20ffe01e9a556"⟩, "/us/pl/103/66/tXIII/s13174/b/2", d8⟩
def d170 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨1993,12,31⟩⟩,"amounts paid or incurred","after",19931231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a412 : Amendment := ⟨⟨"US:162/note/id885d846a-cef7-11f1-93b7-ecdb8f39b753/3", "88b0e980c6e3b4556afca90dd680e5438f3a086cac4b21f46dd20ffe01e9a556"⟩, "/us/pl/103/66/tXIII/s13222/e", d170⟩
def a413 : Amendment := ⟨⟨"US:162/note/id885d846c-cef7-11f1-93b7-ecdb8f39b753/0", "bc3c163286a3282967060f10fedc029dfdc8d3a4cb7773c26e40a9d5f038c3e7"⟩, "/us/pl/102/227/tI/s110/b", d138⟩
def a414 : Amendment := ⟨⟨"US:162/note/id885d846d-cef7-11f1-93b7-ecdb8f39b753/0", "9af21ec59dbba728748b0f7f3bda6ee7fac640fc2a654183ef2304ace50e471a"⟩, "/us/pl/101/508/tXI/s11410/c", d89⟩
def a415 : Amendment := ⟨⟨"US:162/note/id885d846e-cef7-11f1-93b7-ecdb8f39b753/1", "cad0fcfdb1a0be252d883fe2914fc3fc5970f66d5b699d8774687e16d5385185"⟩, "/us/pl/101/239/tVII/s7107/c", d89⟩
def d171 : Checked :=
  ⟨⟨.yearStart,.after,⟨1984,10,30⟩⟩,"taxable years beginning","after",19841030,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a416 : Amendment := ⟨⟨"US:162/note/id885d8471-cef7-11f1-93b7-ecdb8f39b753/0", "6c4cddf2c95fa2ab9db948d3c871cb94bc595f7b3a26e47a8fc5b74c174f9f96"⟩, "/us/pl/98/573/tII/s232/b", d171⟩
def d172 : Checked :=
  ⟨⟨.payment,.after,⟨1982,9,3⟩⟩,"payments made","after",19820903,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a417 : Amendment := ⟨⟨"US:162/note/id885d8472-cef7-11f1-93b7-ecdb8f39b753/0", "d127ccbac0ffd76c68cd2a80329c8bd200a71316938cee762c3259a1a8357e23"⟩, "/us/pl/97/248/tII/s288/c", d172⟩
def a418 : Amendment := ⟨⟨"US:162/note/id885d8472-cef7-11f1-93b7-ecdb8f39b753/1", "d127ccbac0ffd76c68cd2a80329c8bd200a71316938cee762c3259a1a8357e23"⟩, "/us/pl/97/216/tII/s215/d", d17⟩
def a419 : Amendment := ⟨⟨"US:162/note/id885d8473-cef7-11f1-93b7-ecdb8f39b753/0", "aa88d9fd436356ba2323b3b5b514f58c93e1054a992e0388c9a47a590b4b8104"⟩, "/us/pl/97/92/s133a", d101⟩
def d173 : Checked :=
  ⟨⟨.yearStart,.from,⟨1976,1,1⟩⟩,"taxable years beginning","on or after",19760101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a420 : Amendment := ⟨⟨"US:162/note/id885d8473-cef7-11f1-93b7-ecdb8f39b753/2", "aa88d9fd436356ba2323b3b5b514f58c93e1054a992e0388c9a47a590b4b8104"⟩, "/us/pl/97/34/tI/s127/b", d173⟩
def d174 : Checked :=
  ⟨⟨.yearStart,.after,⟨1962,12,31⟩⟩,"taxable years beginning","after",19621231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a421 : Amendment := ⟨⟨"US:162/note/id885d8477-cef7-11f1-93b7-ecdb8f39b753/1", "af14d93441c81a40cbb41cee6999929939066d9b69c378f4d2df61870fa00062"⟩, "/us/pl/87/834/s3/b", d174⟩
def a422 : Amendment := ⟨⟨"US:163/note/id886266be-cef7-11f1-93b7-ecdb8f39b753/0", "31e0025f48393a952e2ec8ccd317ae85c3f8fab88a35693ccf6c483c6692561b"⟩, "/us/pl/119/21/tVII/s70108/b", d0⟩
def a423 : Amendment := ⟨⟨"US:163/note/id886266be-cef7-11f1-93b7-ecdb8f39b753/2", "31e0025f48393a952e2ec8ccd317ae85c3f8fab88a35693ccf6c483c6692561b"⟩, "/us/pl/119/21/tVII/s70341/d", d0⟩
def a424 : Amendment := ⟨⟨"US:163/note/id886266be-cef7-11f1-93b7-ecdb8f39b753/3", "31e0025f48393a952e2ec8ccd317ae85c3f8fab88a35693ccf6c483c6692561b"⟩, "/us/pl/119/21/tVII/s70342/b", d0⟩
def d175 : Checked :=
  ⟨⟨.yearStart,.after,⟨2018,12,31⟩⟩,"taxable years beginning","after",20181231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a425 : Amendment := ⟨⟨"US:163/note/id886266bf-cef7-11f1-93b7-ecdb8f39b753/1", "918d05ed346176d7df78c2cc577f08a4870300f50d14a9cb56325cbc37e3ac23"⟩, "/us/pl/116/136/dA/tII/s2306/b", d175⟩
def a426 : Amendment := ⟨⟨"US:163/note/id886266c2-cef7-11f1-93b7-ecdb8f39b753/0", "ba84a08368cfa9e5ca4760ad24d2872c85a6c7ee3ea4c14bed5c42c6755226a7"⟩, "/us/pl/115/97/tI/s11043/b", d1⟩
def a427 : Amendment := ⟨⟨"US:163/note/id886266c2-cef7-11f1-93b7-ecdb8f39b753/1", "ba84a08368cfa9e5ca4760ad24d2872c85a6c7ee3ea4c14bed5c42c6755226a7"⟩, "/us/pl/115/97/tI/s13301/c", d1⟩
def d176 : Checked :=
  ⟨⟨.yearStart,.from,⟨2006,5,17⟩⟩,"taxable years beginning","on or after",20060517,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a428 : Amendment := ⟨⟨"US:163/note/id886266c9-cef7-11f1-93b7-ecdb8f39b753/1", "70278c27dbb8283fc0bdca1b20d85e1dd64a20c1f382e0305950f5cebbeb7cd1"⟩, "/us/pl/109/222/tV/s501/c", d176⟩
def a429 : Amendment := ⟨⟨"US:163/note/id886266d5-cef7-11f1-93b7-ecdb8f39b753/0", "1e1dc6ac1c8a82ac31d98ef3d878b16f1f7622e07e8d75d078b2c0d292d80650"⟩, "/us/pl/100/203/tX/s10102/c", d16⟩
def a430 : Amendment := ⟨⟨"US:163/note/id886266d6-cef7-11f1-93b7-ecdb8f39b753/0", "3d407dad87afbfda0568e77a5b81dd0e6c8614cfbceab67427c399dad4750130"⟩, "/us/pl/99/514/tV/s511/e", d11⟩
def d177 : Checked :=
  ⟨⟨.yearStart,.after,⟨1971,12,31⟩⟩,"taxable years beginning","after",19711231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a431 : Amendment := ⟨⟨"US:163/note/id8864b0cb-cef7-11f1-93b7-ecdb8f39b753/0", "9398add287667005e07dc9a31618da7f5244acd63e806574230e91a750a84798"⟩, "/us/pl/91/172/tII/s221/b", d177⟩
def a432 : Amendment := ⟨⟨"US:164/note/id8864b126-cef7-11f1-93b7-ecdb8f39b753/0", "0419391d50a132ca1a8fb90b29ee51f98c579153618827ef6b34cdd49e61a799"⟩, "/us/pl/119/21/tVII/s70120/c", d20⟩
def a433 : Amendment := ⟨⟨"US:164/note/id8864b127-cef7-11f1-93b7-ecdb8f39b753/0", "3c83fd8005f1d419117ad0641202005923292a8707ca0a4fbc7e0ad47e328f5a"⟩, "/us/pl/117/169/tI/s13903/a/2", d15⟩
def a434 : Amendment := ⟨⟨"US:164/note/id8864b127-cef7-11f1-93b7-ecdb8f39b753/1", "3c83fd8005f1d419117ad0641202005923292a8707ca0a4fbc7e0ad47e328f5a"⟩, "/us/pl/117/169/tI/s13904/b/2", d15⟩
def a435 : Amendment := ⟨⟨"US:164/note/id8864b128-cef7-11f1-93b7-ecdb8f39b753/0", "2b451a6424daf582ed388d220795212a859a8f603652e59a840daccb03113d85"⟩, "/us/pl/115/97/tI/s11042/b", d86⟩
def a436 : Amendment := ⟨⟨"US:164/note/id8864b129-cef7-11f1-93b7-ecdb8f39b753/0", "70e29e9ff5cf9264fd9839108131b649536f521ddc68644d64c46153579ba46a"⟩, "/us/pl/114/113/dQ/tI/s106/b", d25⟩
def a437 : Amendment := ⟨⟨"US:164/note/id8864b12a-cef7-11f1-93b7-ecdb8f39b753/0", "989effe407eb7b65514011d7d3c895e37f8f677d4fc422a89e66a04c94e6bcb5"⟩, "/us/pl/113/295/dA/tI/s105/b", d57⟩
def a438 : Amendment := ⟨⟨"US:164/note/id8864b12b-cef7-11f1-93b7-ecdb8f39b753/0", "88183faccad24ba809c00265c943fb65cdb6fd25a86e356455a6eb8ad2084ac3"⟩, "/us/pl/112/240/tII/s205/b", d21⟩
def a439 : Amendment := ⟨⟨"US:164/note/id8864b12c-cef7-11f1-93b7-ecdb8f39b753/0", "83a4c484ca79bea9c568cdf33f982c1876f5122e1b158fd145d511b902ec0d7c"⟩, "/us/pl/111/312/tVII/s722/b", d42⟩
def a440 : Amendment := ⟨⟨"US:164/note/id8864b12e-cef7-11f1-93b7-ecdb8f39b753/0", "311feac6affda9af988bcade85e31d505920f7599eba9fdd5e3bc8a18cdfffca"⟩, "/us/pl/110/343/dC/tII/s201/b", d28⟩
def a441 : Amendment := ⟨⟨"US:164/note/id8864b12f-cef7-11f1-93b7-ecdb8f39b753/0", "13b95f0c760d63f19962ab81a668a118d304a94e0f3fd1d03b50a976f2fe3cef"⟩, "/us/pl/109/432/dA/tI/s103/b", d4⟩
def a442 : Amendment := ⟨⟨"US:164/note/id8864b131-cef7-11f1-93b7-ecdb8f39b753/0", "56d7f534a5b3d6a1ff73ab1c1bfdd951078c240842ccd2cc48d2b36797d65819"⟩, "/us/pl/108/357/tV/s501/b", d5⟩
def a443 : Amendment := ⟨⟨"US:164/note/id8864b137-cef7-11f1-93b7-ecdb8f39b753/0", "c3124f110dba22a5ec9a129d7979b8e1ee62e9b4ffd2ae309dbe6fcf9b618a6f"⟩, "/us/pl/95/600/tI/s111/c", d14⟩
def d178 : Checked :=
  ⟨⟨.yearEnd,.from,⟨1971,1,1⟩⟩,"taxable years ending","on or after",19710101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a444 : Amendment := ⟨⟨"US:164/note/id8864b139-cef7-11f1-93b7-ecdb8f39b753/0", "6fe77e689133a1b499a7aeac8c17dbe8d6012dcc30736f54c09d1ae94a798386"⟩, "/us/pl/92/580/s4/b", d178⟩
def a445 : Amendment := ⟨⟨"US:165/note/id886721b4-cef7-11f1-93b7-ecdb8f39b753/0", "f352c64574a1987f808178e887903fd64d51467e9a815eea96157aa7ebcb2755"⟩, "/us/pl/119/21/tVII/s70109/c", d0⟩
def a446 : Amendment := ⟨⟨"US:165/note/id886721b4-cef7-11f1-93b7-ecdb8f39b753/1", "f352c64574a1987f808178e887903fd64d51467e9a815eea96157aa7ebcb2755"⟩, "/us/pl/119/21/tVII/s70114/b", d0⟩
def a447 : Amendment := ⟨⟨"US:165/note/id886721b5-cef7-11f1-93b7-ecdb8f39b753/1", "9187eb51c0dfab203f590c1d51c5d97e3a724447fd0455c6ddfdfeb92a08e5b1"⟩, "/us/pl/115/97/tI/s11050/b", d1⟩
def a448 : Amendment := ⟨⟨"US:165/note/id886721b9-cef7-11f1-93b7-ecdb8f39b753/0", "c6bd9263d67bf4d6b42b56e990f0e5ebed8c09fdc7d6b8b672c93f23e1691e29"⟩, "/us/pl/106/554/s1/a/7/tIII/s318/b/3", d12⟩
def a449 : Amendment := ⟨⟨"US:165/note/id886721bd-cef7-11f1-93b7-ecdb8f39b753/0", "becd535f8a16ee9697eba69133cbb9af0c5203036bb74498148ab0177d666a8a"⟩, "/us/pl/98/369/dA/tVII/s711/c/2/A/v", d127⟩
def a450 : Amendment := ⟨⟨"US:166/note/id886992e5-cef7-11f1-93b7-ecdb8f39b753/1", "6bdd71bebd2d6d308d44b09ed8f02851ed62e12b99f27a638606643db375e503"⟩, "/us/pl/99/514/tIX/s901/e", d11⟩
def d179 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2007,12,19⟩⟩,"amounts paid or incurred","after",20071219,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a451 : Amendment := ⟨⟨"US:167/note/id886bdc4a-cef7-11f1-93b7-ecdb8f39b753/0", "d938a56076e8bd4a9035f141f3bea7307af088d42d77e80103546a5c44e1557b"⟩, "/us/pl/110/140/tXV/s1502/b", d179⟩
def d180 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2006,5,17⟩⟩,"amounts paid or incurred","after",20060517,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a452 : Amendment := ⟨⟨"US:167/note/id886bdc4b-cef7-11f1-93b7-ecdb8f39b753/1", "fb12acf3ab9ebff90ee6a6221a1e15c39e5f79bde09bed7863740444d4168af7"⟩, "/us/pl/109/222/tV/s503/b", d180⟩
def d181 : Checked :=
  ⟨⟨.service,.after,⟨2004,10,22⟩⟩,"property placed in service","after",20041022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a453 : Amendment := ⟨⟨"US:167/note/id886bdc4d-cef7-11f1-93b7-ecdb8f39b753/0", "0bee1a4be62c4a264d62156113adbfb9b346d090ea877410eefd03143613547b"⟩, "/us/pl/108/357/tII/s242/c", d181⟩
def d182 : Checked :=
  ⟨⟨.service,.after,⟨1997,8,5⟩⟩,"property placed in service","after",19970805,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a454 : Amendment := ⟨⟨"US:167/note/id886bdc4e-cef7-11f1-93b7-ecdb8f39b753/0", "bebc719ac358b54ed529111dc18617f90f1a3c0fe1c50c19a50e44270c95b1f6"⟩, "/us/pl/105/34/tX/s1086/c", d182⟩
def d183 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1978,11,9⟩⟩,"taxable years ending","after",19781109,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a455 : Amendment := ⟨⟨"US:167/note/id886bdc58-cef7-11f1-93b7-ecdb8f39b753/1", "671a887d6f64562b10090401d5e404f5eebabfdb22ee9ff31220bf9c51f322db"⟩, "/us/pl/95/618/tIII/s301/e/2", d183⟩
def d184 : Checked :=
  ⟨⟨.service,.after,⟨1970,12,31⟩⟩,"property placed in service","after",19701231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a456 : Amendment := ⟨⟨"US:167/note/id886bdc5b-cef7-11f1-93b7-ecdb8f39b753/0", "75500eb1819013fc7ef84c8253f4662fd7424c9aad574d737e948d05ff9f19ce"⟩, "/us/pl/92/178/tI/s109/d/1", d184⟩
def d185 : Checked :=
  ⟨⟨.service,.after,⟨2025,7,4⟩⟩,"property placed in service","after",20250704,
   some false, none, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a457 : Amendment := ⟨⟨"US:168/note/id8877c3a2-cef7-11f1-93b7-ecdb8f39b753/1", "cf8bfe6b879caa601ed08a44be4406a98d18bd1f804e51220e9427656e9cab64"⟩, "/us/pl/119/21/tVII/s70307/c", d185⟩
def a458 : Amendment := ⟨⟨"US:168/note/id8877c3a4-cef7-11f1-93b7-ecdb8f39b753/0", "d1741de8ad0a698d1b76d01ed0ea75c5c9551c67dd66be36a47507c5510ce179"⟩, "/us/pl/116/260/dEE/tI/s115/b", d35⟩
def a459 : Amendment := ⟨⟨"US:168/note/id8877c3a4-cef7-11f1-93b7-ecdb8f39b753/1", "d1741de8ad0a698d1b76d01ed0ea75c5c9551c67dd66be36a47507c5510ce179"⟩, "/us/pl/116/260/dEE/tI/s137/b", d35⟩
def a460 : Amendment := ⟨⟨"US:168/note/id8877c3a4-cef7-11f1-93b7-ecdb8f39b753/2", "d1741de8ad0a698d1b76d01ed0ea75c5c9551c67dd66be36a47507c5510ce179"⟩, "/us/pl/116/260/dEE/tI/s138/b", d35⟩
def a461 : Amendment := ⟨⟨"US:168/note/id8877c3a5-cef7-11f1-93b7-ecdb8f39b753/0", "047f92332272bb9459ad32dfa6ab245e6235a24750ff152cfbf01108809239bc"⟩, "/us/pl/116/94/dQ/tI/s114/b", d36⟩
def a462 : Amendment := ⟨⟨"US:168/note/id8877c3a5-cef7-11f1-93b7-ecdb8f39b753/1", "047f92332272bb9459ad32dfa6ab245e6235a24750ff152cfbf01108809239bc"⟩, "/us/pl/116/94/dQ/tI/s115/b", d36⟩
def a463 : Amendment := ⟨⟨"US:168/note/id8877c3a5-cef7-11f1-93b7-ecdb8f39b753/2", "047f92332272bb9459ad32dfa6ab245e6235a24750ff152cfbf01108809239bc"⟩, "/us/pl/116/94/dQ/tI/s116/b", d36⟩
def a464 : Amendment := ⟨⟨"US:168/note/id8877c3a5-cef7-11f1-93b7-ecdb8f39b753/3", "047f92332272bb9459ad32dfa6ab245e6235a24750ff152cfbf01108809239bc"⟩, "/us/pl/116/94/dQ/tI/s130/b", d36⟩
def d186 : Checked :=
  ⟨⟨.service,.after,⟨2018,3,23⟩⟩,"property placed in service","after",20180323,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a465 : Amendment := ⟨⟨"US:168/note/id8877c3a6-cef7-11f1-93b7-ecdb8f39b753/1", "ca9f13efa26b43b5880344c967d7bb567da35bbb76986f2d1971da42913052b1"⟩, "/us/pl/115/141/dU/tIII/s302/b", d186⟩
def a466 : Amendment := ⟨⟨"US:168/note/id8877c3a6-cef7-11f1-93b7-ecdb8f39b753/3", "ca9f13efa26b43b5880344c967d7bb567da35bbb76986f2d1971da42913052b1"⟩, "/us/pl/115/123/dD/tI/s40304/b", d37⟩
def a467 : Amendment := ⟨⟨"US:168/note/id8877c3a6-cef7-11f1-93b7-ecdb8f39b753/4", "ca9f13efa26b43b5880344c967d7bb567da35bbb76986f2d1971da42913052b1"⟩, "/us/pl/115/123/dD/tI/s40305/b", d37⟩
def a468 : Amendment := ⟨⟨"US:168/note/id8877c3a6-cef7-11f1-93b7-ecdb8f39b753/5", "ca9f13efa26b43b5880344c967d7bb567da35bbb76986f2d1971da42913052b1"⟩, "/us/pl/115/123/dD/tI/s40306/b", d37⟩
def a469 : Amendment := ⟨⟨"US:168/note/id8877c3a6-cef7-11f1-93b7-ecdb8f39b753/6", "ca9f13efa26b43b5880344c967d7bb567da35bbb76986f2d1971da42913052b1"⟩, "/us/pl/115/123/dD/tI/s40412/b", d37⟩
def a470 : Amendment := ⟨⟨"US:168/note/id8877c3a7-cef7-11f1-93b7-ecdb8f39b753/3", "d1d3d7a01be4aa98ad9e0781b8c84f8598d1d9dc8702eacbc3dd942090bd3c49"⟩, "/us/pl/115/97/tI/s13205/b", d1⟩
def a471 : Amendment := ⟨⟨"US:168/note/id8877c3a8-cef7-11f1-93b7-ecdb8f39b753/0", "cfa88efee6e5d3bf75e5fac921820c61830683876639938c3780373e44b22355"⟩, "/us/pl/114/113/dQ/tI/s123/c", d45⟩
def a472 : Amendment := ⟨⟨"US:168/note/id8877c3a8-cef7-11f1-93b7-ecdb8f39b753/3", "cfa88efee6e5d3bf75e5fac921820c61830683876639938c3780373e44b22355"⟩, "/us/pl/114/113/dQ/tI/s165/b", d45⟩
def a473 : Amendment := ⟨⟨"US:168/note/id8877c3a8-cef7-11f1-93b7-ecdb8f39b753/4", "cfa88efee6e5d3bf75e5fac921820c61830683876639938c3780373e44b22355"⟩, "/us/pl/114/113/dQ/tI/s166/b", d45⟩
def a474 : Amendment := ⟨⟨"US:168/note/id8877c3a8-cef7-11f1-93b7-ecdb8f39b753/6", "cfa88efee6e5d3bf75e5fac921820c61830683876639938c3780373e44b22355"⟩, "/us/pl/114/113/dQ/tI/s189/b", d45⟩
def a475 : Amendment := ⟨⟨"US:168/note/id8877c3a9-cef7-11f1-93b7-ecdb8f39b753/0", "739407b11037c12d53f49b2999fc296b8522fb0f72ac36940cb3b6f135f4ed20"⟩, "/us/pl/113/295/dA/tI/s121/b", d38⟩
def a476 : Amendment := ⟨⟨"US:168/note/id8877c3a9-cef7-11f1-93b7-ecdb8f39b753/1", "739407b11037c12d53f49b2999fc296b8522fb0f72ac36940cb3b6f135f4ed20"⟩, "/us/pl/113/295/dA/tI/s122/b", d38⟩
def a477 : Amendment := ⟨⟨"US:168/note/id8877c3a9-cef7-11f1-93b7-ecdb8f39b753/2", "739407b11037c12d53f49b2999fc296b8522fb0f72ac36940cb3b6f135f4ed20"⟩, "/us/pl/113/295/dA/tI/s123/b", d38⟩
def a478 : Amendment := ⟨⟨"US:168/note/id8877c3a9-cef7-11f1-93b7-ecdb8f39b753/3", "739407b11037c12d53f49b2999fc296b8522fb0f72ac36940cb3b6f135f4ed20"⟩, "/us/pl/113/295/dA/tI/s124/b", d38⟩
def a479 : Amendment := ⟨⟨"US:168/note/id8877c3a9-cef7-11f1-93b7-ecdb8f39b753/5", "739407b11037c12d53f49b2999fc296b8522fb0f72ac36940cb3b6f135f4ed20"⟩, "/us/pl/113/295/dA/tI/s157/b", d38⟩
def a480 : Amendment := ⟨⟨"US:168/note/id8877c3aa-cef7-11f1-93b7-ecdb8f39b753/0", "950dbda8ed3184e4b7f77faabba402ff8724bb18b3eba952921d607378a66d62"⟩, "/us/pl/112/240/tIII/s311/b", d39⟩
def a481 : Amendment := ⟨⟨"US:168/note/id8877c3aa-cef7-11f1-93b7-ecdb8f39b753/1", "950dbda8ed3184e4b7f77faabba402ff8724bb18b3eba952921d607378a66d62"⟩, "/us/pl/112/240/tIII/s312/b", d39⟩
def a482 : Amendment := ⟨⟨"US:168/note/id8877c3aa-cef7-11f1-93b7-ecdb8f39b753/2", "950dbda8ed3184e4b7f77faabba402ff8724bb18b3eba952921d607378a66d62"⟩, "/us/pl/112/240/tIII/s313/b", d39⟩
def d187 : Checked :=
  ⟨⟨.service,.after,⟨2012,12,31⟩⟩,"property placed in service","after",20121231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a483 : Amendment := ⟨⟨"US:168/note/id8877c3aa-cef7-11f1-93b7-ecdb8f39b753/4", "950dbda8ed3184e4b7f77faabba402ff8724bb18b3eba952921d607378a66d62"⟩, "/us/pl/112/240/tIV/s410/a/2", d187⟩
def d188 : Checked :=
  ⟨⟨.service,.after,⟨2013,1,2⟩⟩,"property placed in service","after",20130102,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a484 : Amendment := ⟨⟨"US:168/note/id8877c3aa-cef7-11f1-93b7-ecdb8f39b753/5", "950dbda8ed3184e4b7f77faabba402ff8724bb18b3eba952921d607378a66d62"⟩, "/us/pl/112/240/tIV/s410/b/3", d188⟩
def d189 : Checked :=
  ⟨⟨.service,.after,⟨2009,12,31⟩⟩,"property placed in service","after",20091231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a485 : Amendment := ⟨⟨"US:168/note/id8877c3ab-cef7-11f1-93b7-ecdb8f39b753/1", "03e0cfaf5abd36970ab8ddc37711c50a27c8a9f54a219adc2759d8b99306b9e1"⟩, "/us/pl/111/312/tVII/s737/c", d189⟩
def a486 : Amendment := ⟨⟨"US:168/note/id8877c3ab-cef7-11f1-93b7-ecdb8f39b753/2", "03e0cfaf5abd36970ab8ddc37711c50a27c8a9f54a219adc2759d8b99306b9e1"⟩, "/us/pl/111/312/tVII/s738/b", d189⟩
def a487 : Amendment := ⟨⟨"US:168/note/id8877c3ab-cef7-11f1-93b7-ecdb8f39b753/3", "03e0cfaf5abd36970ab8ddc37711c50a27c8a9f54a219adc2759d8b99306b9e1"⟩, "/us/pl/111/312/tVII/s739/b", d189⟩
def d190 : Checked :=
  ⟨⟨.service,.after,⟨2008,10,3⟩⟩,"property placed in service","after",20081003,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a488 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/1", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/343/dB/tIII/s306/d", d190⟩
def d191 : Checked :=
  ⟨⟨.service,.after,⟨2008,8,31⟩⟩,"property placed in service","after",20080831,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a489 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/2", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/343/dB/tIII/s308/b", d191⟩
def d192 : Checked :=
  ⟨⟨.service,.after,⟨2007,12,31⟩⟩,"property placed in service","after",20071231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a490 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/3", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/343/dC/tIII/s305/a/2", d192⟩
def d193 : Checked :=
  ⟨⟨.service,.after,⟨2008,12,31⟩⟩,"property placed in service","after",20081231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a491 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/4", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/343/dC/tIII/s305/b/2", d193⟩
def a492 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/5", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/343/dC/tIII/s305/c/5", d193⟩
def a493 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/6", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/343/dC/tIII/s315/b", d192⟩
def a494 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/7", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/343/dC/tIII/s317/b", d192⟩
def a495 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/8", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/343/dC/tV/s505/c", d193⟩
def d194 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2008,3,31⟩⟩,"taxable years ending","after",20080331,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a496 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/10", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/289/dC/tIII/s3081/d", d194⟩
def a497 : Amendment := ⟨⟨"US:168/note/id8877c3ad-cef7-11f1-93b7-ecdb8f39b753/11", "c7eefc472b7c5a0d54dc35e5c3090f39167621678000400ac97b1d250f788ad0"⟩, "/us/pl/110/246/s4/a", d193⟩
def a498 : Amendment := ⟨⟨"US:168/note/id8877c3af-cef7-11f1-93b7-ecdb8f39b753/0", "3a3f97dd77fe46968632ee89c4a0098b40fe2841a061e2daa2e5b6011c979188"⟩, "/us/pl/109/432/dA/tI/s112/b", d41⟩
def a499 : Amendment := ⟨⟨"US:168/note/id8877c3af-cef7-11f1-93b7-ecdb8f39b753/1", "3a3f97dd77fe46968632ee89c4a0098b40fe2841a061e2daa2e5b6011c979188"⟩, "/us/pl/109/432/dA/tI/s113/b", d41⟩
def a500 : Amendment := ⟨⟨"US:168/note/id8877c3b1-cef7-11f1-93b7-ecdb8f39b753/0", "89f18c6479c573a22e86bd82da57fcedd6a8237b11ed9f54c686af45a7bce830"⟩, "/us/pl/108/357/tII/s211/f", d181⟩
def d195 : Checked :=
  ⟨⟨.service,.after,⟨2004,12,31⟩⟩,"property placed in service","after",20041231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a501 : Amendment := ⟨⟨"US:168/note/id8877c3b1-cef7-11f1-93b7-ecdb8f39b753/4", "89f18c6479c573a22e86bd82da57fcedd6a8237b11ed9f54c686af45a7bce830"⟩, "/us/pl/108/357/tVII/s706/d", d195⟩
def a502 : Amendment := ⟨⟨"US:168/note/id8877c3b1-cef7-11f1-93b7-ecdb8f39b753/5", "89f18c6479c573a22e86bd82da57fcedd6a8237b11ed9f54c686af45a7bce830"⟩, "/us/pl/108/357/tVIII/s901/d", d181⟩
def d196 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2003,5,5⟩⟩,"taxable years ending","after",20030505,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a503 : Amendment := ⟨⟨"US:168/note/id8877c3b2-cef7-11f1-93b7-ecdb8f39b753/0", "544f5640d1bfa1d4a4b150d0ee824e6deacca3f143b16fa248b756de8277f94c"⟩, "/us/pl/108/27/tII/s201/d", d196⟩
def d197 : Checked :=
  ⟨⟨.service,.after,⟨1993,12,31⟩⟩,"property placed in service","after",19931231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a504 : Amendment := ⟨⟨"US:168/note/id8877c3b8-cef7-11f1-93b7-ecdb8f39b753/1", "48f8126fe61b752051be78828e60e92c2802f9ba0ca0b6d8c6832682e3355177"⟩, "/us/pl/103/66/tXIII/s13321/b", d197⟩
def d198 : Checked :=
  ⟨⟨.service,.after,⟨1988,12,31⟩⟩,"property placed in service","after",19881231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a505 : Amendment := ⟨⟨"US:168/note/id8877c3bb-cef7-11f1-93b7-ecdb8f39b753/3", "5406030bd7dd85f3a0e32282b2b01577ebedc79b5c11f1c058484a33ae3c7ab3"⟩, "/us/pl/100/647/tVI/s6029/d", d198⟩
def a506 : Amendment := ⟨⟨"US:170/note/id888ad5c0-cef7-11f1-93b7-ecdb8f39b753/0", "684af32c7dd3b94ae40f441ed185c7e7f46802617fdec268b692755e61354d6d"⟩, "/us/pl/119/21/tVII/s70424/b", d0⟩
def a507 : Amendment := ⟨⟨"US:170/note/id888ad5c0-cef7-11f1-93b7-ecdb8f39b753/1", "684af32c7dd3b94ae40f441ed185c7e7f46802617fdec268b692755e61354d6d"⟩, "/us/pl/119/21/tVII/s70425/c", d0⟩
def a508 : Amendment := ⟨⟨"US:170/note/id888ad5c0-cef7-11f1-93b7-ecdb8f39b753/2", "684af32c7dd3b94ae40f441ed185c7e7f46802617fdec268b692755e61354d6d"⟩, "/us/pl/119/21/tVII/s70426/d", d0⟩
def a509 : Amendment := ⟨⟨"US:170/note/id888ad5c0-cef7-11f1-93b7-ecdb8f39b753/3", "684af32c7dd3b94ae40f441ed185c7e7f46802617fdec268b692755e61354d6d"⟩, "/us/pl/119/21/tVII/s70429/b", d0⟩
def d199 : Checked :=
  ⟨⟨.yearStart,.after,⟨2024,12,12⟩⟩,"taxable years beginning","after",20241212,
   some false, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a510 : Amendment := ⟨⟨"US:170/note/id888ad5c1-cef7-11f1-93b7-ecdb8f39b753/0", "24fc16ed0741fa079c9f3b54e33c3ccbb97f69af5ef3be15e841ae3238e68d4a"⟩, "/us/pl/118/146/s2/c", d199⟩
def d200 : Checked :=
  ⟨⟨.contribution,.after,⟨2013,12,31⟩⟩,"contributions made","after",20131231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a511 : Amendment := ⟨⟨"US:170/note/id888ad5c7-cef7-11f1-93b7-ecdb8f39b753/1", "d021c2ca7a09de95670c17c81ad3641115399cf7e60cd894af0fe7d1082a3033"⟩, "/us/pl/113/295/dA/tI/s126/b", d200⟩
def d201 : Checked :=
  ⟨⟨.contribution,.after,⟨2011,12,31⟩⟩,"contributions made","after",20111231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a512 : Amendment := ⟨⟨"US:170/note/id888ad5c8-cef7-11f1-93b7-ecdb8f39b753/1", "2478321301757798f9dc6c2c4ac9bf61edf1811494f5a64575448f2708ce571a"⟩, "/us/pl/112/240/tIII/s314/b", d201⟩
def d202 : Checked :=
  ⟨⟨.contribution,.after,⟨2009,12,31⟩⟩,"contributions made","after",20091231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a513 : Amendment := ⟨⟨"US:170/note/id888ad5c9-cef7-11f1-93b7-ecdb8f39b753/1", "231356576e930fb2e12257cc997b941e5fd9dd06e91dff5b83835d6261801cad"⟩, "/us/pl/111/312/tVII/s740/b", d202⟩
def a514 : Amendment := ⟨⟨"US:170/note/id888ad5c9-cef7-11f1-93b7-ecdb8f39b753/2", "231356576e930fb2e12257cc997b941e5fd9dd06e91dff5b83835d6261801cad"⟩, "/us/pl/111/312/tVII/s741/b", d202⟩
def d203 : Checked :=
  ⟨⟨.contribution,.after,⟨2007,12,31⟩⟩,"contributions made","after",20071231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a515 : Amendment := ⟨⟨"US:170/note/id888ad5ca-cef7-11f1-93b7-ecdb8f39b753/1", "ea6f9f65b1620297b82277764e13ff8875111f87887abd62344688e6e405ec37"⟩, "/us/pl/110/343/dC/tIII/s323/a/2", d203⟩
def d204 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2008,10,3⟩⟩,"taxable years ending","after",20081003,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a516 : Amendment := ⟨⟨"US:170/note/id888ad5ca-cef7-11f1-93b7-ecdb8f39b753/2", "ea6f9f65b1620297b82277764e13ff8875111f87887abd62344688e6e405ec37"⟩, "/us/pl/110/343/dC/tIII/s323/b/2", d204⟩
def a517 : Amendment := ⟨⟨"US:170/note/id888ad5ca-cef7-11f1-93b7-ecdb8f39b753/3", "ea6f9f65b1620297b82277764e13ff8875111f87887abd62344688e6e405ec37"⟩, "/us/pl/110/343/dC/tIII/s324/c", d203⟩
def a518 : Amendment := ⟨⟨"US:170/note/id888ad5cc-cef7-11f1-93b7-ecdb8f39b753/1", "42844888a9a8a56f0b5fb7bf4ac5472d6670199523aafd02b1ebc156efb0f564"⟩, "/us/pl/109/432/dA/tI/s116/b/3", d4⟩
def d205 : Checked :=
  ⟨⟨.contribution,.after,⟨2005,12,31⟩⟩,"contributions made","after",20051231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a519 : Amendment := ⟨⟨"US:170/note/id888ad5cc-cef7-11f1-93b7-ecdb8f39b753/2", "42844888a9a8a56f0b5fb7bf4ac5472d6670199523aafd02b1ebc156efb0f564"⟩, "/us/pl/109/280/tXII/s1202/b", d205⟩
def a520 : Amendment := ⟨⟨"US:170/note/id888ad5cc-cef7-11f1-93b7-ecdb8f39b753/3", "42844888a9a8a56f0b5fb7bf4ac5472d6670199523aafd02b1ebc156efb0f564"⟩, "/us/pl/109/280/tXII/s1204/b", d205⟩
def d206 : Checked :=
  ⟨⟨.contribution,.after,⟨2006,7,25⟩⟩,"contributions made","after",20060725,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a521 : Amendment := ⟨⟨"US:170/note/id888ad5cc-cef7-11f1-93b7-ecdb8f39b753/6", "42844888a9a8a56f0b5fb7bf4ac5472d6670199523aafd02b1ebc156efb0f564"⟩, "/us/pl/109/280/tXII/s1214/c", d206⟩
def d207 : Checked :=
  ⟨⟨.contribution,.after,⟨2006,8,17⟩⟩,"contributions made","after",20060817,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a522 : Amendment := ⟨⟨"US:170/note/id888ad5cc-cef7-11f1-93b7-ecdb8f39b753/8", "42844888a9a8a56f0b5fb7bf4ac5472d6670199523aafd02b1ebc156efb0f564"⟩, "/us/pl/109/280/tXII/s1216/b", d207⟩
def d208 : Checked :=
  ⟨⟨.contribution,.after,⟨2004,12,31⟩⟩,"contributions made","after",20041231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a523 : Amendment := ⟨⟨"US:170/note/id888ad5ce-cef7-11f1-93b7-ecdb8f39b753/0", "3952a37fbd5b7be60cf8c7441842d9cc765fa06e53798940cef3ac71b349dbc2"⟩, "/us/pl/108/357/tIII/s335/b", d208⟩
def d209 : Checked :=
  ⟨⟨.contribution,.after,⟨2004,6,3⟩⟩,"contributions made","after",20040603,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a524 : Amendment := ⟨⟨"US:170/note/id888ad5ce-cef7-11f1-93b7-ecdb8f39b753/1", "3952a37fbd5b7be60cf8c7441842d9cc765fa06e53798940cef3ac71b349dbc2"⟩, "/us/pl/108/357/tVIII/s882/f", d209⟩
def a525 : Amendment := ⟨⟨"US:170/note/id888ad5ce-cef7-11f1-93b7-ecdb8f39b753/2", "3952a37fbd5b7be60cf8c7441842d9cc765fa06e53798940cef3ac71b349dbc2"⟩, "/us/pl/108/357/tVIII/s883/b", d209⟩
def a526 : Amendment := ⟨⟨"US:170/note/id888ad5ce-cef7-11f1-93b7-ecdb8f39b753/3", "3952a37fbd5b7be60cf8c7441842d9cc765fa06e53798940cef3ac71b349dbc2"⟩, "/us/pl/108/357/tVIII/s884/c", d208⟩
def d210 : Checked :=
  ⟨⟨.contribution,.after,⟨2000,12,31⟩⟩,"contributions made","after",20001231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a527 : Amendment := ⟨⟨"US:170/note/id888ad5d0-cef7-11f1-93b7-ecdb8f39b753/0", "ca72dc9e37ab60bd5563f29afd60cb79d3a71a3ac8140e066cfec6924245c7d1"⟩, "/us/pl/106/554/s1/a/7/tI/s165/f", d210⟩
def d211 : Checked :=
  ⟨⟨.contribution,.after,⟨1998,6,30⟩⟩,"contributions made","after",19980630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a528 : Amendment := ⟨⟨"US:170/note/id888ad5d2-cef7-11f1-93b7-ecdb8f39b753/0", "ce4ac5452dce9328bac9630192207a2c94161847ba9bbcd636e2e767f0ea8c29"⟩, "/us/pl/105/277/dJ/tI/s1004/a/2", d211⟩
def a529 : Amendment := ⟨⟨"US:170/note/id888ad5d3-cef7-11f1-93b7-ecdb8f39b753/0", "13a12668c13d5ea1e64b9b32200a63d777dadb567751cbd38a07d0279cf89c08"⟩, "/us/pl/105/34/tII/s224/b", d31⟩
def d212 : Checked :=
  ⟨⟨.contribution,.after,⟨1997,5,31⟩⟩,"contributions made","after",19970531,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a530 : Amendment := ⟨⟨"US:170/note/id888ad5d3-cef7-11f1-93b7-ecdb8f39b753/2", "13a12668c13d5ea1e64b9b32200a63d777dadb567751cbd38a07d0279cf89c08"⟩, "/us/pl/105/34/tVI/s602/b", d212⟩
def a531 : Amendment := ⟨⟨"US:170/note/id888ad5d3-cef7-11f1-93b7-ecdb8f39b753/3", "13a12668c13d5ea1e64b9b32200a63d777dadb567751cbd38a07d0279cf89c08"⟩, "/us/pl/105/34/tIX/s973/b", d31⟩
def d213 : Checked :=
  ⟨⟨.contribution,.after,⟨1996,6,30⟩⟩,"contributions made","after",19960630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a532 : Amendment := ⟨⟨"US:170/note/id888ad5d4-cef7-11f1-93b7-ecdb8f39b753/0", "e9bdbac111fd638c04b4367d198354b76b675736a500706cf3bdb63a43226fea"⟩, "/us/pl/104/188/tI/s1206/b", d213⟩
def a533 : Amendment := ⟨⟨"US:170/note/id888ad5d4-cef7-11f1-93b7-ecdb8f39b753/1", "e9bdbac111fd638c04b4367d198354b76b675736a500706cf3bdb63a43226fea"⟩, "/us/pl/104/188/tI/s1316/f", d31⟩
def a534 : Amendment := ⟨⟨"US:170/note/id888ad5da-cef7-11f1-93b7-ecdb8f39b753/1", "4f4023fc55bb695ed022327d764c604800cb6a198b8cedaaeafb13d9551a08ea"⟩, "/us/pl/98/369/dA/tIV/s492/d", d127⟩
def a535 : Amendment := ⟨⟨"US:170/note/id888ad5da-cef7-11f1-93b7-ecdb8f39b753/2", "4f4023fc55bb695ed022327d764c604800cb6a198b8cedaaeafb13d9551a08ea"⟩, "/us/pl/98/369/dA/tX/s1031/b", d12⟩
def d214 : Checked :=
  ⟨⟨.contribution,.after,⟨1984,7,18⟩⟩,"contributions made","after",19840718,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a536 : Amendment := ⟨⟨"US:170/note/id888ad5da-cef7-11f1-93b7-ecdb8f39b753/4", "4f4023fc55bb695ed022327d764c604800cb6a198b8cedaaeafb13d9551a08ea"⟩, "/us/pl/98/369/dA/tX/s1035/b", d214⟩
def a537 : Amendment := ⟨⟨"US:170/note/id888ad5dd-cef7-11f1-93b7-ecdb8f39b753/2", "45ab666a4b1b716660ee5c481b69cb3059e5cd58ac21d20085d237d3f1b00100"⟩, "/us/pl/97/34/tII/s263/b", d17⟩
def d215 : Checked :=
  ⟨⟨.contribution,.after,⟨1978,10,31⟩⟩,"contributions made","after",19781031,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a538 : Amendment := ⟨⟨"US:170/note/id888d46df-cef7-11f1-93b7-ecdb8f39b753/0", "07c4b7613cccf527fb4a3c564013b26fdc35e8b47c3c837c9f947915cfa88bf1"⟩, "/us/pl/95/600/tIV/s402/c/2", d215⟩
def d216 : Checked :=
  ⟨⟨.yearStart,.after,⟨1968,12,31⟩⟩,"taxable years beginning","after",19681231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a539 : Amendment := ⟨⟨"US:170/note/id888d46e2-cef7-11f1-93b7-ecdb8f39b753/1", "396076986530acfda0756d03622259b0eda8194bc3434a96958c662a0ab3388f"⟩, "/us/pl/91/172/tII/s201/h/2", d216⟩
def a540 : Amendment := ⟨⟨"US:172/note/id88920262-cef7-11f1-93b7-ecdb8f39b753/0", "4cb2ffb3ae0447526a3267addf483e1ddc2dbf73517de47be74a30aa250e292e"⟩, "/us/pl/119/21/tVII/s70323/c", d0⟩
def a541 : Amendment := ⟨⟨"US:172/note/id88920265-cef7-11f1-93b7-ecdb8f39b753/1", "cd46425b59485c4b1ab2138bdfe81b4b383da915f4b5da06581124cfd8578727"⟩, "/us/pl/115/97/tI/s14202/c", d1⟩
def a542 : Amendment := ⟨⟨"US:179/note/id8896bd3a-cef7-11f1-93b7-ecdb8f39b753/0", "5a0812fb1a401e40354132ae06230f113b02d653eb0157fa5f72b66c899be07d"⟩, "/us/pl/113/295/dA/tI/s127/e", d57⟩
def a543 : Amendment := ⟨⟨"US:179/note/id8896bd3b-cef7-11f1-93b7-ecdb8f39b753/0", "1647de0439cfac78f3dbcf91ab22c8a561a4eec65325eadbfa59e1581c85fe1e"⟩, "/us/pl/112/240/tIII/s315/e", d21⟩
def a544 : Amendment := ⟨⟨"US:179/note/id8896bd3c-cef7-11f1-93b7-ecdb8f39b753/0", "0a909a195726f71dbc4486054f9bb8a15d2ccfa6102d08409f3f3d252adc4a2c"⟩, "/us/pl/111/312/tIV/s402/f", d21⟩
def a545 : Amendment := ⟨⟨"US:179/note/id8896bd3c-cef7-11f1-93b7-ecdb8f39b753/2", "0a909a195726f71dbc4486054f9bb8a15d2ccfa6102d08409f3f3d252adc4a2c"⟩, "/us/pl/111/147/tII/s201/b", d42⟩
def a546 : Amendment := ⟨⟨"US:179/note/id8896bd3d-cef7-11f1-93b7-ecdb8f39b753/0", "8d2ad9364f9c6a57276ace30395bfe67cae30e2e920c212da5f7241dcf85f38c"⟩, "/us/pl/111/5/dB/tI/s1202/b", d27⟩
def a547 : Amendment := ⟨⟨"US:179/note/id8896bd3e-cef7-11f1-93b7-ecdb8f39b753/1", "18c252676177446a8313f69a66a05d8969b06ea813fb95b4936ef9fda5e447bc"⟩, "/us/pl/110/185/tI/s102/b", d28⟩
def a548 : Amendment := ⟨⟨"US:179/note/id8896bd3f-cef7-11f1-93b7-ecdb8f39b753/0", "1a4faa3931284da94847d94042e9f3e8e490879d96db94e4e247b3a45d6dd0ff"⟩, "/us/pl/110/28/tVIII/s8212/d", d43⟩
def a549 : Amendment := ⟨⟨"US:179/note/id8896bd40-cef7-11f1-93b7-ecdb8f39b753/0", "e2fbc51c0abcd6da7a7e46186a9c0753605c9b69bb1ae8960afcaebc76cc966c"⟩, "/us/pl/108/357/tVIII/s910/b", d181⟩
def a550 : Amendment := ⟨⟨"US:179/note/id8896bd41-cef7-11f1-93b7-ecdb8f39b753/0", "368c7de2708ed61997d6f1e054435a8128982c6e9fb3eb6176c6d40bd5a8ecf3"⟩, "/us/pl/108/27/tII/s202/f", d6⟩
def a551 : Amendment := ⟨⟨"US:179/note/id8896bd42-cef7-11f1-93b7-ecdb8f39b753/0", "b9872a29f0921e7c924e42b044f854d1d3feb575400b5ff98d1aa2df344fd3b5"⟩, "/us/pl/104/188/tI/s1111/b", d22⟩
def a552 : Amendment := ⟨⟨"US:179/note/id8896bd43-cef7-11f1-93b7-ecdb8f39b753/0", "3cbc3a722e0f08f94040869ea32cf2f12029638e84161114e8334cc02808d3c7"⟩, "/us/pl/103/66/tXIII/s13116/b", d8⟩
def a553 : Amendment := ⟨⟨"US:179C/note/id88992d92-cef7-11f1-93b7-ecdb8f39b753/0", "80d5bb1c7b988effc08a4c9fc6940778b9f7567f58b67345dcf34c4ec4aec496"⟩, "/us/pl/110/343/dB/tII/s209/c", d190⟩
def a554 : Amendment := ⟨⟨"US:179D/note/id88992df6-cef7-11f1-93b7-ecdb8f39b753/0", "0f611cad1ced038bb8259d311e96eacdbb6080c9ba370bbc7f3a7e2ec0fba0d4"⟩, "/us/pl/116/260/dEE/tI/s102/d", d35⟩
def a555 : Amendment := ⟨⟨"US:179D/note/id88992df7-cef7-11f1-93b7-ecdb8f39b753/0", "8e0556b9a802c2fe127d93e9e1008c74fe7cc221054c8c13b8136a49db2f495a"⟩, "/us/pl/116/94/dQ/tI/s131/b", d36⟩
def a556 : Amendment := ⟨⟨"US:179D/note/id88992df8-cef7-11f1-93b7-ecdb8f39b753/0", "c4d3247576d7e8f04f535552ba5f99c9a76e2023601317d9e358cd22daed3acd"⟩, "/us/pl/115/123/dD/tI/s40413/b", d37⟩
def a557 : Amendment := ⟨⟨"US:179D/note/id88992df9-cef7-11f1-93b7-ecdb8f39b753/0", "fc22a3c9a9d103041090f42564cbb9bfd7c39397fe48b6ea562ec3eac58132ae"⟩, "/us/pl/114/113/dQ/tI/s190/b", d45⟩
def d217 : Checked :=
  ⟨⟨.service,.after,⟨2015,12,31⟩⟩,"property placed in service","after",20151231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a558 : Amendment := ⟨⟨"US:179D/note/id88992df9-cef7-11f1-93b7-ecdb8f39b753/1", "fc22a3c9a9d103041090f42564cbb9bfd7c39397fe48b6ea562ec3eac58132ae"⟩, "/us/pl/114/113/dQ/tIII/s341/c", d217⟩
def a559 : Amendment := ⟨⟨"US:179D/note/id88992dfa-cef7-11f1-93b7-ecdb8f39b753/0", "daf0731273c0d65b20aa478de365e965773cee3b95ce2c7000b8e4c967661f9f"⟩, "/us/pl/113/295/dA/tI/s158/b", d38⟩
def a560 : Amendment := ⟨⟨"US:179D/note/id88992dfb-cef7-11f1-93b7-ecdb8f39b753/0", "879f17d0acb50df42d2fd04a6bca416b44c36d69716e05830924105efec30b46"⟩, "/us/pl/109/58/tXIII/s1331/d", d41⟩
def a561 : Amendment := ⟨⟨"US:179E/note/id88992e13-cef7-11f1-93b7-ecdb8f39b753/0", "bc6b571a98c5a80597ac9ee893505386f084a6dbbdde3ac90583fbc8e599e106"⟩, "/us/pl/115/123/dD/tI/s40307/b", d37⟩
def a562 : Amendment := ⟨⟨"US:179E/note/id88992e14-cef7-11f1-93b7-ecdb8f39b753/0", "5de3339e8697b6cb746adcfe6f45a7c63ee2248ad4b0a421e90149ffe43a18a3"⟩, "/us/pl/114/113/dQ/tI/s168/b", d45⟩
def a563 : Amendment := ⟨⟨"US:179E/note/id88992e15-cef7-11f1-93b7-ecdb8f39b753/0", "5dfae86d27381dc4541a4a28a4359d97e2d3f2815f8eb4190ba5db7cf3824c02"⟩, "/us/pl/113/295/dA/tI/s128/b", d38⟩
def a564 : Amendment := ⟨⟨"US:179E/note/id88992e16-cef7-11f1-93b7-ecdb8f39b753/0", "195e215a18f15e5110a72f7d3fb93f5f4aed03b4417c95c8456c0dd888591783"⟩, "/us/pl/112/240/tIII/s316/b", d39⟩
def a565 : Amendment := ⟨⟨"US:179E/note/id88992e17-cef7-11f1-93b7-ecdb8f39b753/0", "d35f17ebc8c32f4d3d9e113154f8e4743a995dfb6861e0689649ff8311278469"⟩, "/us/pl/111/312/tVII/s743/b", d189⟩
def d218 : Checked :=
  ⟨⟨.yearStart,.after,⟨1969,12,31⟩⟩,"taxable years beginning","after",19691231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a566 : Amendment := ⟨⟨"US:183/note/id889b9f7a-cef7-11f1-93b7-ecdb8f39b753/0", "91f72a1cf1fd95092d7e2242ea8f6c2cb3f32da622927f68f0ed3609ea41b201"⟩, "/us/pl/92/178/tIII/s311/b", d218⟩
def a567 : Amendment := ⟨⟨"US:183/note/id889b9f7b-cef7-11f1-93b7-ecdb8f39b753/0", "d68b291d2a8d52197e9308cf5daa3fb23ccd04a004eceb75390caf4606a10e68"⟩, "/us/pl/91/172/tII/s213/d", d218⟩
def a568 : Amendment := ⟨⟨"US:186/note/id889b9fa4-cef7-11f1-93b7-ecdb8f39b753/0", "c25a192136bc54c9cf466ba92a9331babb2c5e44913aa337c2c56ce7a09c8c58"⟩, "/us/pl/91/172/tIX/s904/c", d216⟩
def a569 : Amendment := ⟨⟨"US:190/note/id889b9fc3-cef7-11f1-93b7-ecdb8f39b753/0", "43c94887011284b479ef45d2152365f206955d7d9c7a24a8c37ce8c6b8a5804c"⟩, "/us/pl/98/369/dA/tX/s1062/c", d127⟩
def a570 : Amendment := ⟨⟨"US:190/note/id889b9fc4-cef7-11f1-93b7-ecdb8f39b753/0", "c4c43e9a9bff47d7eefffe86b546dc1d825922c7bb4c0282c39ddb4e966b1260"⟩, "/us/pl/98/369/dA/tX/s1062/a/2", d119⟩
def a571 : Amendment := ⟨⟨"US:192/note/id889b9fe5-cef7-11f1-93b7-ecdb8f39b753/0", "4d216bea1740ee82e14ecb33a4959c6be6daab088dab73ca5fd68bee49593fc8"⟩, "/us/pl/102/486/tXIX/s1940/d", d138⟩
def a572 : Amendment := ⟨⟨"US:193/note/id889b9ffc-cef7-11f1-93b7-ecdb8f39b753/0", "663707bc514efee0886a99966671847a761707953545675929dc62c909b19ed8"⟩, "/us/pl/96/223/tII/s251/b", d102⟩
def d219 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2004,10,22⟩⟩,"amounts paid or incurred","after",20041022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a573 : Amendment := ⟨⟨"US:195/note/id889de93f-cef7-11f1-93b7-ecdb8f39b753/0", "09a9e71a6c36adbfb7768f36c78356c39af4c1decbf75faa8a840796c61bc039"⟩, "/us/pl/108/357/tVIII/s902/d", d219⟩
def d220 : Checked :=
  ⟨⟨.yearStart,.after,⟨1984,6,30⟩⟩,"taxable years beginning","after",19840630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a574 : Amendment := ⟨⟨"US:195/note/id889de940-cef7-11f1-93b7-ecdb8f39b753/0", "2c3eb805dcef5f6d8efdfc0b7af301ce2f5cdfb1eea0e0b1abcb51a34a5a71ef"⟩, "/us/pl/98/369/dA/tI/s94/c", d220⟩
def a575 : Amendment := ⟨⟨"US:199A/note/id88a2cac1-cef7-11f1-93b7-ecdb8f39b753/0", "50aec9b1d2f445be9de5cc0983fbe8aa2a1af4f89fa0f634e9c4257d481bd93d"⟩, "/us/pl/119/21/tVII/s70105/c", d0⟩
def a576 : Amendment := ⟨⟨"US:213/note/id88a2cb08-cef7-11f1-93b7-ecdb8f39b753/0", "e97e0583465d6875fb9a9a734d7981dcb864303da5bde895ba62adde73e8f17d"⟩, "/us/pl/116/260/dEE/tI/s101/b", d18⟩
def a577 : Amendment := ⟨⟨"US:213/note/id88a2cb0f-cef7-11f1-93b7-ecdb8f39b753/0", "df1dea194f19ad0f0254584bec785292ec5f4030b3c5c4d6aa689f31edbab5c0"⟩, "/us/pl/101/508/tXI/s11342/b", d9⟩
def a578 : Amendment := ⟨⟨"US:213/note/id88a2cb11-cef7-11f1-93b7-ecdb8f39b753/0", "94e9d57ba3748f949c53474d2ad0045435cbb49059cd283ac7787a74145ed9cc"⟩, "/us/pl/98/369/dA/tIV/s482/c", d127⟩
def d221 : Checked :=
  ⟨⟨.yearStart,.after,⟨1966,12,31⟩⟩,"taxable years beginning","after",19661231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a579 : Amendment := ⟨⟨"US:213/note/id88a2cb14-cef7-11f1-93b7-ecdb8f39b753/0", "265af99c32d48b2c29bfd36e0e15d3b13b9c2670498679726bd6b2cc49aa380c"⟩, "/us/pl/89/97/tI/s106/e", d221⟩
def a580 : Amendment := ⟨⟨"US:213/note/id88a2cb15-cef7-11f1-93b7-ecdb8f39b753/0", "2fb2758fe227552ba5a40f79547931a3bab1ec9d0e9d7686b7b9585a0b4c009a"⟩, "/us/pl/88/272/tII/s211/b", d19⟩
def d222 : Checked :=
  ⟨⟨.yearStart,.after,⟨1959,12,31⟩⟩,"taxable years beginning","after",19591231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a581 : Amendment := ⟨⟨"US:213/note/id88a2cb17-cef7-11f1-93b7-ecdb8f39b753/0", "13cd85cf3d5b0d8b48561152e76c25ef66d027b4c6cb7a200cf2d652ec3ad9cd"⟩, "/us/pl/86/470/s3/b", d222⟩
def d223 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2007,12,20⟩⟩,"taxable years ending","after",20071220,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a582 : Amendment := ⟨⟨"US:216/note/id88a5153c-cef7-11f1-93b7-ecdb8f39b753/0", "16c4e28c91c57ab8d8e238fa0308278df2d056787e89b1dacd322af33bd82987"⟩, "/us/pl/110/142/s4/b", d223⟩
def a583 : Amendment := ⟨⟨"US:216/note/id88a51544-cef7-11f1-93b7-ecdb8f39b753/0", "6f863a00f593d499ebff50d4fa9c0af27257d8678e52ec77ee97a0f576e99bf5"⟩, "/us/pl/91/172/tIX/s913/b", d218⟩
def a584 : Amendment := ⟨⟨"US:217/note/id88a51582-cef7-11f1-93b7-ecdb8f39b753/0", "18f7fcdb5d5f544243eb7c6ec7ccbe8ae718e27625aacc36deef2d450fd07606"⟩, "/us/pl/115/97/tI/s11049/b", d1⟩
def d224 : Checked :=
  ⟨⟨.yearStart,.after,⟨2023,12,31⟩⟩,"taxable years beginning","after",20231231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a585 : Amendment := ⟨⟨"US:219/note/id88a785fb-cef7-11f1-93b7-ecdb8f39b753/0", "a48c362b606e71920fbefb059cbca86b8256decbc67aa8514d9ff89142806c41"⟩, "/us/pl/117/328/dT/tI/s108/b", d224⟩
def a586 : Amendment := ⟨⟨"US:219/note/id88a785fe-cef7-11f1-93b7-ecdb8f39b753/0", "1c5957fa4daf272b8fcfc1870c33aa804285b439b564d6a23c4cc32b90f44a1c"⟩, "/us/pl/116/94/dO/tI/s106/b", d55⟩
def a587 : Amendment := ⟨⟨"US:219/note/id88a78602-cef7-11f1-93b7-ecdb8f39b753/0", "fc0aa6b6543ef4a600b4e08e655e7ce3ce3c233f45f0cdd10875fc0f291cf70b"⟩, "/us/pl/109/280/tVIII/s831/b", d43⟩
def a588 : Amendment := ⟨⟨"US:219/note/id88a78602-cef7-11f1-93b7-ecdb8f39b753/1", "fc0aa6b6543ef4a600b4e08e655e7ce3ce3c233f45f0cdd10875fc0f291cf70b"⟩, "/us/pl/109/227/s2/b", d5⟩
def a589 : Amendment := ⟨⟨"US:219/note/id88a78604-cef7-11f1-93b7-ecdb8f39b753/0", "af1a62750a486d557d84168cc040634611582c2f6ede8ffc80f284828f45cfd6"⟩, "/us/pl/107/16/tVI/s601/c", d29⟩
def a590 : Amendment := ⟨⟨"US:219/note/id88a78607-cef7-11f1-93b7-ecdb8f39b753/0", "ff3155f38536eac7426bb8b698093c01091710650100fc4ef495e09c93061033"⟩, "/us/pl/105/34/tIII/s301/c", d31⟩
def a591 : Amendment := ⟨⟨"US:219/note/id88a78607-cef7-11f1-93b7-ecdb8f39b753/1", "ff3155f38536eac7426bb8b698093c01091710650100fc4ef495e09c93061033"⟩, "/us/pl/105/34/tIII/s302/f", d31⟩
def a592 : Amendment := ⟨⟨"US:219/note/id88a78608-cef7-11f1-93b7-ecdb8f39b753/0", "76f10728d60b751e1ed7efb523c9919ae406dbe5ec4ac599ec92934d66684741"⟩, "/us/pl/104/188/tI/s1427/c", d22⟩
def a593 : Amendment := ⟨⟨"US:219/note/id88a7860d-cef7-11f1-93b7-ecdb8f39b753/3", "7e739cc72451f45595d6b098b5b72d7491972fc3c62af14cb89172fae0b36780"⟩, "/us/pl/99/514/tXI/s1109/c", d11⟩
def a594 : Amendment := ⟨⟨"US:219/note/id88a7860e-cef7-11f1-93b7-ecdb8f39b753/2", "6be1be2d22b60f4d3ff487431aaededc505fa604b0d4bfbf92b2a5ac693c02a9"⟩, "/us/pl/98/369/dA/tV/s529/c", d12⟩
def a595 : Amendment := ⟨⟨"US:219/note/id88a78613-cef7-11f1-93b7-ecdb8f39b753/0", "e186d9be1aa7f8877d0ad04cb9bfa43cc987e4730d97bddf62699538cdab7d6d"⟩, "/us/pl/95/600/tI/s157/a/3", d51⟩
def a596 : Amendment := ⟨⟨"US:219/note/id88a78613-cef7-11f1-93b7-ecdb8f39b753/2", "e186d9be1aa7f8877d0ad04cb9bfa43cc987e4730d97bddf62699538cdab7d6d"⟩, "/us/pl/95/600/tVII/s703/c/5", d119⟩
def a597 : Amendment := ⟨⟨"US:219/note/id88a78614-cef7-11f1-93b7-ecdb8f39b753/0", "796412b491edb0fd8fbc612f7f38385e6f70b4c62c68430c6ebc2c4a03f24f56"⟩, "/us/pl/94/455/tXV/s1503/b", d99⟩
def d225 : Checked :=
  ⟨⟨.distribution,.after,⟨2010,12,31⟩⟩,"distributions made","after",20101231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a598 : Amendment := ⟨⟨"US:220/note/id88a9d0c4-cef7-11f1-93b7-ecdb8f39b753/1", "00483e3f4f35f63ba785b85331086b488e6572a52eb8377ccf29a85544ec7617"⟩, "/us/pl/111/148/tIX/s9004/c", d225⟩
def d226 : Checked :=
  ⟨⟨.distribution,.after,⟨2018,12,31⟩⟩,"distributions made","after",20181231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a599 : Amendment := ⟨⟨"US:221/note/id88ac40fa-cef7-11f1-93b7-ecdb8f39b753/0", "7824d53d43e56a899ed02db6b61863a9125492387c90193c5044ccee002c764b"⟩, "/us/pl/116/94/dO/tIII/s302/c", d226⟩
def a600 : Amendment := ⟨⟨"US:221/note/id88ac40fe-cef7-11f1-93b7-ecdb8f39b753/1", "921183ed9afa860a08cec520f1ab53202e00166d3b0c9a4d46680994603b46d3"⟩, "/us/pl/107/16/tIV/s412/b/3", d62⟩
def d227 : Checked :=
  ⟨⟨.plan,.after,⟨2024,12,31⟩⟩,"plan years beginning","after",20241231,
   some false, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a601 : Amendment := ⟨⟨"US:223/note/id88aeb1ad-cef7-11f1-93b7-ecdb8f39b753/0", "d6953538494ae8080f84d23a27ab8f479b14d0ad89726ff0037c77ba778b753f"⟩, "/us/pl/119/21/tVII/s71306/c", d227⟩
def d228 : Checked :=
  ⟨⟨.plan,.after,⟨2022,12,31⟩⟩,"plan years beginning","after",20221231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a602 : Amendment := ⟨⟨"US:223/note/id88aeb1ae-cef7-11f1-93b7-ecdb8f39b753/0", "52ccb39aadbfec78d74ba891cedb6a94973049ee616fd313ff4e517b599701f7"⟩, "/us/pl/117/328/dFF/tIV/s4151/c", d228⟩
def a603 : Amendment := ⟨⟨"US:223/note/id88aeb1ae-cef7-11f1-93b7-ecdb8f39b753/1", "52ccb39aadbfec78d74ba891cedb6a94973049ee616fd313ff4e517b599701f7"⟩, "/us/pl/117/169/tI/s11408/b", d228⟩
def a604 : Amendment := ⟨⟨"US:223/note/id88aeb1b3-cef7-11f1-93b7-ecdb8f39b753/1", "3a0b66b2504641cebc3e2907a46b1ae6b7cdedafbcd15ad6c3eb7a09fd251131"⟩, "/us/pl/109/432/dA/tIII/s303/c", d43⟩
def a605 : Amendment := ⟨⟨"US:223/note/id88aeb1b3-cef7-11f1-93b7-ecdb8f39b753/2", "3a0b66b2504641cebc3e2907a46b1ae6b7cdedafbcd15ad6c3eb7a09fd251131"⟩, "/us/pl/109/432/dA/tIII/s305/b", d43⟩
def a606 : Amendment := ⟨⟨"US:223/note/id88aeb1b3-cef7-11f1-93b7-ecdb8f39b753/3", "3a0b66b2504641cebc3e2907a46b1ae6b7cdedafbcd15ad6c3eb7a09fd251131"⟩, "/us/pl/109/432/dA/tIII/s307/c", d43⟩
def a607 : Amendment := ⟨⟨"US:243/note/id88b0fc14-cef7-11f1-93b7-ecdb8f39b753/0", "ee34c9203d48f9515a2cbd5ea173cf5decde4ee8fe1ab0de5e199cff110e068f"⟩, "/us/pl/115/97/tI/s13002/f", d1⟩
def d229 : Checked :=
  ⟨⟨.yearStart,.after,⟨1969,7,11⟩⟩,"taxable years beginning","after",19690711,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a608 : Amendment := ⟨⟨"US:246/note/id88f6422e-cef7-11f1-93b7-ecdb8f39b753/0", "2bd66660b451ebcc898a87372ff519829f053cb6380febf29bbf6f8e1869edb0"⟩, "/us/pl/91/172/tIV/s434/c", d229⟩
def a609 : Amendment := ⟨⟨"US:250/note/id88f88bd6-cef7-11f1-93b7-ecdb8f39b753/0", "dae7871e2f5282360c06cc9f7643735239f8bc91c87b4f9a74ecb4ecbe1a234a"⟩, "/us/pl/119/21/tVII/s70321/b", d0⟩
def a610 : Amendment := ⟨⟨"US:250/note/id88f88bd6-cef7-11f1-93b7-ecdb8f39b753/2", "dae7871e2f5282360c06cc9f7643735239f8bc91c87b4f9a74ecb4ecbe1a234a"⟩, "/us/pl/119/21/tVII/s70322/b/2", d0⟩
def a611 : Amendment := ⟨⟨"US:262/note/id88f88be7-cef7-11f1-93b7-ecdb8f39b753/0", "4e9c3b0eae8043d3aa40e293d4dbaa1e5623f337425eeb3cbcd1356fa2deb824"⟩, "/us/pl/100/647/tV/s5073/b", d10⟩
def d230 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1964,9,2⟩⟩,"taxable years ending","after",19640902,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a612 : Amendment := ⟨⟨"US:263/note/id88fafd35-cef7-11f1-93b7-ecdb8f39b753/0", "710339bfaf3a2f2184b5cd57f8e6edfb5a166a27f03714206801d7d1246b9462"⟩, "/us/pl/89/243/s4/p/3", d230⟩
def a613 : Amendment := ⟨⟨"US:267/note/id88ffb7da-cef7-11f1-93b7-ecdb8f39b753/0", "8633eeaacc1525fad6b3e0a37cac86d845d3d2f4ebc898865aeb29f938008e5c"⟩, "/us/pl/105/34/tXIII/s1308/c", d118⟩
def a614 : Amendment := ⟨⟨"US:267A/note/id88ffb7fc-cef7-11f1-93b7-ecdb8f39b753/0", "e4ded324fba818586af7be35b9638a5043c5fd62d9a5cbed0dcd61e5ed9d0e8e"⟩, "/us/pl/115/97/tI/s14222/c", d1⟩
def a615 : Amendment := ⟨⟨"US:269A/note/id88ffb824-cef7-11f1-93b7-ecdb8f39b753/0", "3ac92b6a3ba43a0bae24f318757b9c31261b8ba11e6ade25ea6be253f1e292df"⟩, "/us/pl/97/248/tII/s250/c", d13⟩
def a616 : Amendment := ⟨⟨"US:271/note/id89022954-cef7-11f1-93b7-ecdb8f39b753/0", "622b9e25148313ce4241e02f56d8d6b699ad71c147a579246fc23547feb956cb"⟩, "/us/pl/94/455/tXXI/s2104/b", d99⟩
def a617 : Amendment := ⟨⟨"US:274/note/id890472f6-cef7-11f1-93b7-ecdb8f39b753/0", "2667891f2586b933f6b949ce61a058d1e419883c10ff1c6e09139093707da8a0"⟩, "/us/pl/119/21/tVII/s70305/c", d90⟩
def d231 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2020,12,31⟩⟩,"amounts paid or incurred","after",20201231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a618 : Amendment := ⟨⟨"US:274/note/id890472f7-cef7-11f1-93b7-ecdb8f39b753/0", "48b58bd20b5595ed2a3bfec90cedd99718ec50aec66a7e8c96ac1a2182e24541"⟩, "/us/pl/116/260/dEE/tII/s210/b", d231⟩
def d232 : Checked :=
  ⟨⟨.paidIncurred,.after,⟨2017,12,31⟩⟩,"amounts paid or incurred","after",20171231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a619 : Amendment := ⟨⟨"US:274/note/id890472f8-cef7-11f1-93b7-ecdb8f39b753/1", "a34e27e2a7b054e25b3fbba687bad89ab6d692d2b1d33cbaf6ac50622069630c"⟩, "/us/pl/115/97/tI/s13310/b", d232⟩
def a620 : Amendment := ⟨⟨"US:274/note/id890472fc-cef7-11f1-93b7-ecdb8f39b753/0", "d9a6c764002579196007b714eadea49e0494e067f450e9c9d1fdd6b735a265af"⟩, "/us/pl/105/34/tIX/s969/b", d31⟩
def a621 : Amendment := ⟨⟨"US:274/note/id890472fd-cef7-11f1-93b7-ecdb8f39b753/0", "084e23f7df7d770b8bee004cb63cf364e47178f40da5d27d9721bb253a0fa112"⟩, "/us/pl/103/66/tXIII/s13209/c", d50⟩
def a622 : Amendment := ⟨⟨"US:274/note/id890472fd-cef7-11f1-93b7-ecdb8f39b753/1", "084e23f7df7d770b8bee004cb63cf364e47178f40da5d27d9721bb253a0fa112"⟩, "/us/pl/103/66/tXIII/s13210/c", d170⟩
def a623 : Amendment := ⟨⟨"US:274/note/id890472fd-cef7-11f1-93b7-ecdb8f39b753/2", "084e23f7df7d770b8bee004cb63cf364e47178f40da5d27d9721bb253a0fa112"⟩, "/us/pl/103/66/tXIII/s13272/b", d170⟩
def a624 : Amendment := ⟨⟨"US:274/note/id89047303-cef7-11f1-93b7-ecdb8f39b753/1", "67a243262ae1d435b3bebc04dd5e899f2ad9aacf462fe71e34bcd8c9ccba8aee"⟩, "/us/pl/97/424/tV/s543/b", d13⟩
def d233 : Checked :=
  ⟨⟨.yearEnd,.from,⟨1981,8,13⟩⟩,"taxable years ending","on or after",19810813,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a625 : Amendment := ⟨⟨"US:274/note/id89047304-cef7-11f1-93b7-ecdb8f39b753/0", "1f224ddf9ac59753bab8d00315c3376dabfede44834c912c6256dcec8843524b"⟩, "/us/pl/97/34/tII/s265/c", d233⟩
def d234 : Checked :=
  ⟨⟨.yearStart,.after,⟨1986,10,22⟩⟩,"taxable years beginning","after",19861022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a626 : Amendment := ⟨⟨"US:277/note/id8906e355-cef7-11f1-93b7-ecdb8f39b753/0", "28c98d949cbc2314e05602893085c273cac64a50782300bf758a6db368c19ebb"⟩, "/us/pl/99/514/tXVI/s1604/b", d234⟩
def a627 : Amendment := ⟨⟨"US:280A/note/id8906e3df-cef7-11f1-93b7-ecdb8f39b753/0", "93ec0f311308d3ef8e7009c6d86692fd4cca094d2741c0ba86d1c32743862ce8"⟩, "/us/pl/105/34/tIX/s932/b", d30⟩
def a628 : Amendment := ⟨⟨"US:280A/note/id8906e3e0-cef7-11f1-93b7-ecdb8f39b753/0", "b0d3ae625bc36f84f11e9fb629e558acd530564dcab54ddf32f8ff45593afce5"⟩, "/us/pl/104/188/tI/s1113/b", d7⟩
def a629 : Amendment := ⟨⟨"US:280A/note/id8906e3e6-cef7-11f1-93b7-ecdb8f39b753/0", "ed2f3242acd8390a8f008780452c3f0c0dffbe5ee457b71cee6dd30784d3a8e6"⟩, "/us/pl/95/30/tIII/s306/c", d99⟩
def a630 : Amendment := ⟨⟨"US:280A/note/id8906e3e7-cef7-11f1-93b7-ecdb8f39b753/0", "5f69f51b5e70b2e6c76b9886e30d1c40025c8b762304cc5d4cc0435cee217cc8"⟩, "/us/pl/94/455/tVI/s601/c", d99⟩
def a631 : Amendment := ⟨⟨"US:280F/note/id89095596-cef7-11f1-93b7-ecdb8f39b753/0", "6ca003549993a087a1ea638561d80bbd932c0b5e876a45c409eb498349c79686"⟩, "/us/pl/111/240/tII/s2043/b", d42⟩
def d235 : Checked :=
  ⟨⟨.service,.after,⟨2001,12,31⟩⟩,"property placed in service","after",20011231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a632 : Amendment := ⟨⟨"US:280F/note/id89095597-cef7-11f1-93b7-ecdb8f39b753/0", "7f971b9bd2265afff96afecf80de45ad8c967ac7f6bef77a54c8800dfdee30bb"⟩, "/us/pl/107/147/tVI/s602/c", d235⟩
def a633 : Amendment := ⟨⟨"US:280F/note/id89095599-cef7-11f1-93b7-ecdb8f39b753/0", "17f23898543d043ca9c0afe29e3ab6614a08c202cdd43d045220330be98403b2"⟩, "/us/pl/107/147/tVI/s602/b/2", d182⟩
def a634 : Amendment := ⟨⟨"US:291/note/id890e0f62-cef7-11f1-93b7-ecdb8f39b753/0", "da9117e0a0fb6184068e0c389821d99c20191ce9ffc8eb2c18908bbcf2229b0d"⟩, "/us/pl/99/514/tIV/s412/b/2", d11⟩
def a635 : Amendment := ⟨⟨"US:301/note/id890e0f96-cef7-11f1-93b7-ecdb8f39b753/0", "675261523fcd0b87b24fba4eff64a9139b6f3204d5596b97a85cf063c95a20d9"⟩, "/us/pl/99/514/tVI/s612/c", d11⟩
def d236 : Checked :=
  ⟨⟨.distribution,.after,⟨1978,11,10⟩⟩,"distributions made","after",19781110,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a636 : Amendment := ⟨⟨"US:301/note/id890e0f98-cef7-11f1-93b7-ecdb8f39b753/0", "2b2f2da792cf79214c6bae9a0dc97bed98111283aaac3190fb3160adfde0939b"⟩, "/us/pl/95/628/s3/d", d236⟩
def a637 : Amendment := ⟨⟨"US:301/note/id890e0f9b-cef7-11f1-93b7-ecdb8f39b753/0", "aefa8b3d6d4c70660cee62f5646535b88f76bcae66eed8e7e2172d33515ee26a"⟩, "/us/pl/91/172/tII/s211/c", d218⟩
def d237 : Checked :=
  ⟨⟨.distribution,.after,⟨1962,12,31⟩⟩,"distributions made","after",19621231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a638 : Amendment := ⟨⟨"US:301/note/id890e0f9e-cef7-11f1-93b7-ecdb8f39b753/0", "2178fe98f16db3e04218db972c1c72b6f32ad41c4f166339c39eed2fc4fa864d"⟩, "/us/pl/87/834/s5/d", d237⟩
def d238 : Checked :=
  ⟨⟨.transaction,.after,⟨2003,5,14⟩⟩,"transactions","after",20030514,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a639 : Amendment := ⟨⟨"US:351/note/id891c67ea-cef7-11f1-93b7-ecdb8f39b753/0", "0f36dde17e9090a727f1562a1b36e1cf16da43ca81ec31f2839c458a8109299d"⟩, "/us/pl/108/357/tVIII/s899/b", d238⟩
def d239 : Checked :=
  ⟨⟨.transaction,.after,⟨2004,10,22⟩⟩,"transactions","after",20041022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a640 : Amendment := ⟨⟨"US:362/note/id89212393-cef7-11f1-93b7-ecdb8f39b753/0", "6f0e018618b25625dd6aeb4034208990f862cc1078b9328c44204c19709dcaf2"⟩, "/us/pl/108/357/tVIII/s836/c/1", d239⟩
def a641 : Amendment := ⟨⟨"US:381/note/id8925dd7e-cef7-11f1-93b7-ecdb8f39b753/0", "bb38c0ec2231dda494b905a840e1e2ed1ca0899a96b0a4cf16928a6547143de1"⟩, "/us/pl/92/178/tVI/s601/f", d177⟩
def d240 : Checked :=
  ⟨⟨.transaction,.from,⟨1989,5,10⟩⟩,"transactions","on or after",19890510,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a642 : Amendment := ⟨⟨"US:382/note/id89284f66-cef7-11f1-93b7-ecdb8f39b753/1", "861880677a7e87cf56450c15f5dec9867cdb8297cbc879a4242d47c4bdf1328b"⟩, "/us/pl/101/73/tXIV/s1401/c/2", d240⟩
def a643 : Amendment := ⟨⟨"US:401/note/id8938eff2-cef7-11f1-93b7-ecdb8f39b753/3", "be47954eb6492471255cca65d323fc5395ac69eaa90c3a6f176300e7db599fc4"⟩, "/us/pl/117/328/dT/tI/s116/c", d224⟩
def a644 : Amendment := ⟨⟨"US:401/note/id8938eff2-cef7-11f1-93b7-ecdb8f39b753/4", "be47954eb6492471255cca65d323fc5395ac69eaa90c3a6f176300e7db599fc4"⟩, "/us/pl/117/328/dT/tI/s117/h", d224⟩
def a645 : Amendment := ⟨⟨"US:401/note/id8938eff2-cef7-11f1-93b7-ecdb8f39b753/5", "be47954eb6492471255cca65d323fc5395ac69eaa90c3a6f176300e7db599fc4"⟩, "/us/pl/117/328/dT/tI/s121/d", d121⟩
def d241 : Checked :=
  ⟨⟨.plan,.after,⟨2027,12,31⟩⟩,"plan years beginning","after",20271231,
   some false, some false, some false, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a646 : Amendment := ⟨⟨"US:401/note/id8938eff2-cef7-11f1-93b7-ecdb8f39b753/6", "be47954eb6492471255cca65d323fc5395ac69eaa90c3a6f176300e7db599fc4"⟩, "/us/pl/117/328/dT/tI/s123/b", d241⟩
def a647 : Amendment := ⟨⟨"US:401/note/id8938eff2-cef7-11f1-93b7-ecdb8f39b753/9", "be47954eb6492471255cca65d323fc5395ac69eaa90c3a6f176300e7db599fc4"⟩, "/us/pl/117/328/dT/tIII/s304/b", d120⟩
def d242 : Checked :=
  ⟨⟨.plan,.after,⟨2022,12,29⟩⟩,"plan years beginning","after",20221229,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a648 : Amendment := ⟨⟨"US:401/note/id8938eff2-cef7-11f1-93b7-ecdb8f39b753/10", "be47954eb6492471255cca65d323fc5395ac69eaa90c3a6f176300e7db599fc4"⟩, "/us/pl/117/328/dT/tIII/s312/d", d242⟩
def a649 : Amendment := ⟨⟨"US:401/note/id8938eff2-cef7-11f1-93b7-ecdb8f39b753/11", "be47954eb6492471255cca65d323fc5395ac69eaa90c3a6f176300e7db599fc4"⟩, "/us/pl/117/328/dT/tIII/s316/b", d121⟩
def a650 : Amendment := ⟨⟨"US:401/note/id8938eff2-cef7-11f1-93b7-ecdb8f39b753/12", "be47954eb6492471255cca65d323fc5395ac69eaa90c3a6f176300e7db599fc4"⟩, "/us/pl/117/328/dT/tIII/s317/b", d242⟩
def d243 : Checked :=
  ⟨⟨.plan,.after,⟨2019,12,31⟩⟩,"plan years beginning","after",20191231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a651 : Amendment := ⟨⟨"US:401/note/id8938eff4-cef7-11f1-93b7-ecdb8f39b753/0", "02a1928cff0e894da577900ecc1dde7bbcccbbf391227dcf8e513ff8a0b3fbb5"⟩, "/us/pl/116/94/dM/s104/c", d243⟩
def a652 : Amendment := ⟨⟨"US:401/note/id8938eff4-cef7-11f1-93b7-ecdb8f39b753/1", "02a1928cff0e894da577900ecc1dde7bbcccbbf391227dcf8e513ff8a0b3fbb5"⟩, "/us/pl/116/94/dO/tI/s102/b", d243⟩
def a653 : Amendment := ⟨⟨"US:401/note/id8938eff4-cef7-11f1-93b7-ecdb8f39b753/2", "02a1928cff0e894da577900ecc1dde7bbcccbbf391227dcf8e513ff8a0b3fbb5"⟩, "/us/pl/116/94/dO/tI/s103/d", d243⟩
def a654 : Amendment := ⟨⟨"US:401/note/id8938eff4-cef7-11f1-93b7-ecdb8f39b753/3", "02a1928cff0e894da577900ecc1dde7bbcccbbf391227dcf8e513ff8a0b3fbb5"⟩, "/us/pl/116/94/dO/tI/s109/e", d243⟩
def d244 : Checked :=
  ⟨⟨.plan,.after,⟨2018,12,31⟩⟩,"plan years beginning","after",20181231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a655 : Amendment := ⟨⟨"US:401/note/id8938eff5-cef7-11f1-93b7-ecdb8f39b753/0", "15a58a78b6f01b861b305b0f5c9a704918d2fd9718a4ee7aed7d53be8ad02cd3"⟩, "/us/pl/115/123/dD/tII/s41114/c", d244⟩
def d245 : Checked :=
  ⟨⟨.distribution,.after,⟨2001,12,31⟩⟩,"distributions made","after",20011231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a656 : Amendment := ⟨⟨"US:401/note/id8938effc-cef7-11f1-93b7-ecdb8f39b753/0", "cb8db1fa18c1291462d0d28b0d6a2f955553f5196d19fa93ebcf81711b718684"⟩, "/us/pl/107/16/tVI/s643/d", d245⟩
def d246 : Checked :=
  ⟨⟨.plan,.after,⟨1996,12,31⟩⟩,"plan years beginning","after",19961231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a657 : Amendment := ⟨⟨"US:401/note/id8938efff-cef7-11f1-93b7-ecdb8f39b753/1", "36004ceb559fa6b6b72ccad47ccf83f57b1913924e2d310087e3cab7bd0c664d"⟩, "/us/pl/104/188/tI/s1422/c", d246⟩
def d247 : Checked :=
  ⟨⟨.plan,.after,⟨1998,12,31⟩⟩,"plan years beginning","after",19981231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a658 : Amendment := ⟨⟨"US:401/note/id8938efff-cef7-11f1-93b7-ecdb8f39b753/8", "36004ceb559fa6b6b72ccad47ccf83f57b1913924e2d310087e3cab7bd0c664d"⟩, "/us/pl/104/188/tI/s1459/c", d247⟩
def d248 : Checked :=
  ⟨⟨.yearStart,.after,⟨1988,11,10⟩⟩,"taxable years beginning","after",19881110,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a659 : Amendment := ⟨⟨"US:401/note/id8938f005-cef7-11f1-93b7-ecdb8f39b753/5", "3fe32025de253e2ec967c2fc6694fce93c2d18dafac2670bad54a0bbed1e8e59"⟩, "/us/pl/100/647/tVI/s6071/d", d248⟩
def d249 : Checked :=
  ⟨⟨.plan,.after,⟨1985,12,31⟩⟩,"plan years beginning","after",19851231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a660 : Amendment := ⟨⟨"US:401/note/id8938f007-cef7-11f1-93b7-ecdb8f39b753/4", "dbe341a9bab5cb414c5d0da314779ffdb340009774972fece26270123d606aee"⟩, "/us/pl/99/514/tXI/s1119/b", d249⟩
def a661 : Amendment := ⟨⟨"US:401/note/id8938f007-cef7-11f1-93b7-ecdb8f39b753/7", "dbe341a9bab5cb414c5d0da314779ffdb340009774972fece26270123d606aee"⟩, "/us/pl/99/514/tXI/s1143/b", d11⟩
def d250 : Checked :=
  ⟨⟨.plan,.after,⟨1984,12,31⟩⟩,"plan years beginning","after",19841231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a662 : Amendment := ⟨⟨"US:401/note/id8938f007-cef7-11f1-93b7-ecdb8f39b753/12", "dbe341a9bab5cb414c5d0da314779ffdb340009774972fece26270123d606aee"⟩, "/us/pl/99/514/tXVIII/s1879/g/3", d250⟩
def d251 : Checked :=
  ⟨⟨.plan,.after,⟨1983,12,31⟩⟩,"plan years beginning","after",19831231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a663 : Amendment := ⟨⟨"US:401/note/id893b6108-cef7-11f1-93b7-ecdb8f39b753/2", "1b863f87c8d69d299dbf3322412191b9bec08b4bf80fb1b0ecb420864160488e"⟩, "/us/pl/98/369/dA/tV/s524/d/2", d251⟩
def a664 : Amendment := ⟨⟨"US:401/note/id893b610a-cef7-11f1-93b7-ecdb8f39b753/0", "a8f91be45e88551945104d264e083119400bd9f6e27274b52afd65307ac73c2e"⟩, "/us/pl/97/248/tII/s249/b", d251⟩
def d252 : Checked :=
  ⟨⟨.plan,.after,⟨1979,12,31⟩⟩,"plan years beginning","after",19791231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a665 : Amendment := ⟨⟨"US:401/note/id893b610d-cef7-11f1-93b7-ecdb8f39b753/0", "336400557819128051869a10bb1af0d08583ff3c246e5ee665aded298188c6c5"⟩, "/us/pl/95/600/tI/s135/c/1", d252⟩
def d253 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1966,11,13⟩⟩,"taxable years ending","after",19661113,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a666 : Amendment := ⟨⟨"US:401/note/id893b6111-cef7-11f1-93b7-ecdb8f39b753/1", "e0465f19e6cfcb375c8669a01c9261d214c47ade95cf7cefabbf5e815c3a89a5"⟩, "/us/pl/89/809/tII/s205/b", d253⟩
def a667 : Amendment := ⟨⟨"US:402/note/id89428ce7-cef7-11f1-93b7-ecdb8f39b753/1", "7bee90effb096756fb2347e83e59e04d2406a6d12d1abded7ae48af08118fb85"⟩, "/us/pl/117/328/dT/tIII/s328/b", d122⟩
def a668 : Amendment := ⟨⟨"US:402/note/id89428ce7-cef7-11f1-93b7-ecdb8f39b753/2", "7bee90effb096756fb2347e83e59e04d2406a6d12d1abded7ae48af08118fb85"⟩, "/us/pl/117/328/dT/tVI/s601/e", d15⟩
def a669 : Amendment := ⟨⟨"US:402/note/id89428ce7-cef7-11f1-93b7-ecdb8f39b753/3", "7bee90effb096756fb2347e83e59e04d2406a6d12d1abded7ae48af08118fb85"⟩, "/us/pl/117/328/dT/tVI/s603/c", d224⟩
def a670 : Amendment := ⟨⟨"US:402/note/id89428cee-cef7-11f1-93b7-ecdb8f39b753/0", "6e5509f06ec786265bbc0f48fb71bb2b546f46fe159eeab10d3611537852a7aa"⟩, "/us/pl/109/280/tVIII/s822/b", d43⟩
def a671 : Amendment := ⟨⟨"US:402/note/id89428cf1-cef7-11f1-93b7-ecdb8f39b753/0", "dc8cb5bbf32a85011b9b8c8944381b0d479126d12fdd3a7c1cfb5147617c0ee8"⟩, "/us/pl/107/16/tVI/s617/f", d4⟩
def a672 : Amendment := ⟨⟨"US:402/note/id89428cf1-cef7-11f1-93b7-ecdb8f39b753/1", "dc8cb5bbf32a85011b9b8c8944381b0d479126d12fdd3a7c1cfb5147617c0ee8"⟩, "/us/pl/107/16/tVI/s636/b/2", d245⟩
def d254 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1984,12,31⟩⟩,"taxable years ending","after",19841231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a673 : Amendment := ⟨⟨"US:402/note/id89428cf8-cef7-11f1-93b7-ecdb8f39b753/0", "e99fd7103489da138ec1740a06a4ed48ab82cd835bac041c92d7a54be5478e80"⟩, "/us/pl/100/647/tVI/s6068/b", d254⟩
def a674 : Amendment := ⟨⟨"US:402/note/id8944d6ed-cef7-11f1-93b7-ecdb8f39b753/0", "b7052ecb16e25aacc462d9834b6f4f7f293b902b944a4107ec46e9fb6867ebc3"⟩, "/us/pl/97/34/tIII/s314/c/2", d17⟩
def d255 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1969,12,31⟩⟩,"taxable years ending","after",19691231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a675 : Amendment := ⟨⟨"US:402/note/id8944d6f4-cef7-11f1-93b7-ecdb8f39b753/0", "4a40fa5886f3ddf2102015e7b638d535e5d943958f7cfc5c106331a04e346ad5"⟩, "/us/pl/91/172/tV/s515/d", d255⟩
def d256 : Checked :=
  ⟨⟨.contribution,.after,⟨2022,12,29⟩⟩,"contributions made","after",20221229,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a676 : Amendment := ⟨⟨"US:402A/note/id89474891-cef7-11f1-93b7-ecdb8f39b753/1", "4b5a6fc238233ef38a7e5e8071e326346ad430ab6bd4eee0ae6d589a5b6f0551"⟩, "/us/pl/117/328/dT/tVI/s604/e", d256⟩
def a677 : Amendment := ⟨⟨"US:402A/note/id89474893-cef7-11f1-93b7-ecdb8f39b753/0", "5bb76ee607cf2a88c62bdad02a5213bcf0d187d91b33ea19d5293bcde1df5183"⟩, "/us/pl/111/240/tII/s2111/c", d26⟩
def a678 : Amendment := ⟨⟨"US:403/note/id8949b912-cef7-11f1-93b7-ecdb8f39b753/0", "34ff1f759568eb269e59841ea9190e0bb007a03ff76d458f294f253270ee316e"⟩, "/us/pl/117/328/dT/tI/s106/h/1", d228⟩
def a679 : Amendment := ⟨⟨"US:403/note/id8949b912-cef7-11f1-93b7-ecdb8f39b753/2", "34ff1f759568eb269e59841ea9190e0bb007a03ff76d458f294f253270ee316e"⟩, "/us/pl/117/328/dT/tVI/s602/c", d121⟩
def a680 : Amendment := ⟨⟨"US:403/note/id8949b926-cef7-11f1-93b7-ecdb8f39b753/0", "11738a27501b3f0092660cc496220086bc455126c4e8ed22b4038fd6425ccad3"⟩, "/us/pl/95/600/tI/s154/b", d14⟩
def a681 : Amendment := ⟨⟨"US:403/note/id8949b927-cef7-11f1-93b7-ecdb8f39b753/0", "68eedeca0e4507a4cec597dbdae1de01cfed10c177d7f7a98b1c36e60b2f476c"⟩, "/us/pl/94/455/tXIV/s1504/b", d99⟩
def d257 : Checked :=
  ⟨⟨.plan,.after,⟨2001,12,31⟩⟩,"plan years beginning","after",20011231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a682 : Amendment := ⟨⟨"US:404/note/id894e73dc-cef7-11f1-93b7-ecdb8f39b753/2", "466cd316da0486422a977253011c8f7c120df8cfde2780b01fe8c60690864715"⟩, "/us/pl/107/16/tVI/s652/c", d257⟩
def a683 : Amendment := ⟨⟨"US:404/note/id894e73dc-cef7-11f1-93b7-ecdb8f39b753/3", "466cd316da0486422a977253011c8f7c120df8cfde2780b01fe8c60690864715"⟩, "/us/pl/107/16/tVI/s662/c", d29⟩
def a684 : Amendment := ⟨⟨"US:404/note/id894e73e5-cef7-11f1-93b7-ecdb8f39b753/1", "b9169ee3d5c7ba4a45e7442cc505c70d98abf2e6dd6de4f2dcfc86f3a2e86a90"⟩, "/us/pl/100/203/tX/s10201/c/1", d16⟩
def d258 : Checked :=
  ⟨⟨.yearStart,.after,⟨1984,7,18⟩⟩,"taxable years beginning","after",19840718,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a685 : Amendment := ⟨⟨"US:404/note/id894e73e7-cef7-11f1-93b7-ecdb8f39b753/1", "c2dc77d3286c7562f33de65e1a665306b6e7b8ea93561584c4ae855ca592f0bf"⟩, "/us/pl/98/369/dA/tV/s542/d", d258⟩
def a686 : Amendment := ⟨⟨"US:404/note/id894e73e8-cef7-11f1-93b7-ecdb8f39b753/0", "a1d6d4b3969b3e8a1cb701b74396cf88d8ee171820661043764020b7102d55a8"⟩, "/us/pl/97/248/tII/s253/c", d17⟩
def d259 : Checked :=
  ⟨⟨.yearEnd,.from,⟨1972,6,30⟩⟩,"taxable years ending","on or after",19720630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a687 : Amendment := ⟨⟨"US:404/note/id894e73ed-cef7-11f1-93b7-ecdb8f39b753/1", "578d1d44942073d6328655129cbfef133c660ce816cc64fc40315d0bc292441b"⟩, "/us/pl/93/406/tII/s2008/c", d259⟩
def d260 : Checked :=
  ⟨⟨.contribution,.after,⟨2015,12,18⟩⟩,"contributions made","after",20151218,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a688 : Amendment := ⟨⟨"US:408/note/id8957e9f8-cef7-11f1-93b7-ecdb8f39b753/1", "5c20f8b6c8f0537290c71bebec76f54536ea6b477ed51bb89bd46e8075d6198d"⟩, "/us/pl/114/113/dQ/tIII/s306/b", d260⟩
def d261 : Checked :=
  ⟨⟨.plan,.after,⟨2002,12,31⟩⟩,"plan years beginning","after",20021231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a689 : Amendment := ⟨⟨"US:408/note/id8957ea01-cef7-11f1-93b7-ecdb8f39b753/0", "647bca8225d30b45f2ec95c2ec80e283ac5e630fac0de7a9419d113f11ccdece"⟩, "/us/pl/107/16/tVI/s602/c", d261⟩
def a690 : Amendment := ⟨⟨"US:408/note/id8957ea03-cef7-11f1-93b7-ecdb8f39b753/0", "c88da29f4b49a24a146bf51b5a74258470cd323bcc653d61081a6443d9784eec"⟩, "/us/pl/105/34/tIII/s304/b", d31⟩
def a691 : Amendment := ⟨⟨"US:408/note/id8957ea10-cef7-11f1-93b7-ecdb8f39b753/0", "29ad236142d590ce5b9f893af6e41ddc64e0cfb48187e7b0710b32f2e87d9e3f"⟩, "/us/pl/95/600/tI/s152/h", d14⟩
def a692 : Amendment := ⟨⟨"US:408/note/id8957ea10-cef7-11f1-93b7-ecdb8f39b753/3", "29ad236142d590ce5b9f893af6e41ddc64e0cfb48187e7b0710b32f2e87d9e3f"⟩, "/us/pl/95/600/tI/s157/e/2", d119⟩
def a693 : Amendment := ⟨⟨"US:408A/note/id895a5b82-cef7-11f1-93b7-ecdb8f39b753/0", "56619754127f79a72754c1507799ea528ad265a4f737f37d4e17f7db22738e81"⟩, "/us/pl/115/97/tI/s13611/b", d1⟩
def a694 : Amendment := ⟨⟨"US:408A/note/id895a5b84-cef7-11f1-93b7-ecdb8f39b753/1", "89aa36c9b44bdd59bb2f74e963e2896e4c68e164840f15eb566e157d8381b94c"⟩, "/us/pl/109/222/tV/s512/c", d42⟩
def a695 : Amendment := ⟨⟨"US:408A/note/id895a5b86-cef7-11f1-93b7-ecdb8f39b753/0", "ee28cabf65f358a116e5fa1b30567b8bd9d502bd1c515e6c10831a0b302efea0"⟩, "/us/pl/105/206/tVII/s7004/b", d61⟩
def a696 : Amendment := ⟨⟨"US:409/note/id895f161b-cef7-11f1-93b7-ecdb8f39b753/0", "0cea264e8d88ff0a43ab9bef09c0ffa0608697921c9570d5c0d7a642992c4850"⟩, "/us/pl/105/34/tI/s1506/c", d31⟩
def d262 : Checked :=
  ⟨⟨.plan,.after,⟨1997,8,5⟩⟩,"plan years beginning","after",19970805,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a697 : Amendment := ⟨⟨"US:411/note/id89664206-cef7-11f1-93b7-ecdb8f39b753/0", "69bcfe60a357813939540ae38dae8b938baefe6f238cc4542a527a88b9e65509"⟩, "/us/pl/105/34/tX/s1071/c", d262⟩
def d263 : Checked :=
  ⟨⟨.plan,.after,⟨2007,12,31⟩⟩,"plan years beginning","after",20071231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a698 : Amendment := ⟨⟨"US:412/note/id8968b37b-cef7-11f1-93b7-ecdb8f39b753/0", "a89b7c07fc3c7023c1e1ace8015c3c1dbbddb5b12855ef64db4b1e19f9f3b777"⟩, "/us/pl/109/280/tI/s111/b", d263⟩
def d264 : Checked :=
  ⟨⟨.plan,.after,⟨2014,12,31⟩⟩,"plan years beginning","after",20141231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a699 : Amendment := ⟨⟨"US:412/note/id8968b37b-cef7-11f1-93b7-ecdb8f39b753/2", "a89b7c07fc3c7023c1e1ace8015c3c1dbbddb5b12855ef64db4b1e19f9f3b777"⟩, "/us/pl/113/295/dA/tI/s172/c", d264⟩
def a700 : Amendment := ⟨⟨"US:412/note/id8968b37e-cef7-11f1-93b7-ecdb8f39b753/0", "56e78cf3f5a285ecd261199bdf7c5e64970dbf2df731814c3e4f910dd3ccf5b1"⟩, "/us/pl/107/16/tVI/s651/c", d257⟩
def a701 : Amendment := ⟨⟨"US:412/note/id8968b37e-cef7-11f1-93b7-ecdb8f39b753/1", "56e78cf3f5a285ecd261199bdf7c5e64970dbf2df731814c3e4f910dd3ccf5b1"⟩, "/us/pl/107/16/tVI/s661/c", d257⟩
def a702 : Amendment := ⟨⟨"US:412/note/id8968b37f-cef7-11f1-93b7-ecdb8f39b753/0", "40716ce9fd6c565cd0a58c73a34d4af6b038b132a06bd1f26ab6efe5ab756ae4"⟩, "/us/pl/105/34/tXV/s1521/d/1", d247⟩
def d265 : Checked :=
  ⟨⟨.plan,.after,⟨1994,12,8⟩⟩,"plan years beginning","after",19941208,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a703 : Amendment := ⟨⟨"US:412/note/id8968b380-cef7-11f1-93b7-ecdb8f39b753/2", "21ec78b91169aaf8a2e31a6eb84287f823e9152364e519e5a52081f8ff97fc3c"⟩, "/us/pl/103/465/tVII/s754/b", d265⟩
def d266 : Checked :=
  ⟨⟨.plan,.after,⟨1987,12,31⟩⟩,"plan years beginning","after",19871231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a704 : Amendment := ⟨⟨"US:412/note/id8968b383-cef7-11f1-93b7-ecdb8f39b753/2", "6cfbe91a2420c873d2540c89678905434f41082ba990ef914298f1ce71f17b24"⟩, "/us/pl/100/203/tIX/s9304/a/3", d266⟩
def a705 : Amendment := ⟨⟨"US:412/note/id8968b383-cef7-11f1-93b7-ecdb8f39b753/4", "6cfbe91a2420c873d2540c89678905434f41082ba990ef914298f1ce71f17b24"⟩, "/us/pl/100/203/tIX/s9304/e/3", d266⟩
def a706 : Amendment := ⟨⟨"US:414/note/id897228e4-cef7-11f1-93b7-ecdb8f39b753/0", "8e9342dc846dcbfc5c10d2f8188bd69dced4d4f4afe2d0eba68266f77ebd61a5"⟩, "/us/pl/117/328/dT/tI/s109/d", d20⟩
def a707 : Amendment := ⟨⟨"US:414/note/id897228e4-cef7-11f1-93b7-ecdb8f39b753/1", "8e9342dc846dcbfc5c10d2f8188bd69dced4d4f4afe2d0eba68266f77ebd61a5"⟩, "/us/pl/117/328/dT/tIII/s315/b", d121⟩
def a708 : Amendment := ⟨⟨"US:414/note/id897228e4-cef7-11f1-93b7-ecdb8f39b753/2", "8e9342dc846dcbfc5c10d2f8188bd69dced4d4f4afe2d0eba68266f77ebd61a5"⟩, "/us/pl/117/328/dT/tIII/s320/c", d228⟩
def a709 : Amendment := ⟨⟨"US:414/note/id897228e5-cef7-11f1-93b7-ecdb8f39b753/0", "9b0bc67fdc8a7008f0d3e00144208f8180aa1e17181b5b3375fd70fdfa9a7e9b"⟩, "/us/pl/116/136/dA/tIII/s3609/c", d244⟩
def d267 : Checked :=
  ⟨⟨.plan,.after,⟨2009,12,31⟩⟩,"plan years beginning","after",20091231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a710 : Amendment := ⟨⟨"US:414/note/id897228ea-cef7-11f1-93b7-ecdb8f39b753/0", "5b24ff163060e4b9761ea20964d259a55ce7eee4f5288188063e9fc4602435eb"⟩, "/us/pl/109/280/tIX/s903/c", d267⟩
def a711 : Amendment := ⟨⟨"US:414/note/id897499f7-cef7-11f1-93b7-ecdb8f39b753/0", "96df5765d0cd1b076937b214d8e201cfdd63f1f2917ba36dfce2d5ef46193a74"⟩, "/us/pl/98/369/dA/tV/s526/a/2", d12⟩
def a712 : Amendment := ⟨⟨"US:414/note/id897499f7-cef7-11f1-93b7-ecdb8f39b753/1", "96df5765d0cd1b076937b214d8e201cfdd63f1f2917ba36dfce2d5ef46193a74"⟩, "/us/pl/98/369/dA/tV/s526/b/2", d127⟩
def a713 : Amendment := ⟨⟨"US:414/note/id897499f8-cef7-11f1-93b7-ecdb8f39b753/0", "46c149c4751cede21e673a6c857420aadb6857f263584af1579c9ed7afaac3ad"⟩, "/us/pl/97/248/tII/s246/b", d127⟩
def a714 : Amendment := ⟨⟨"US:414/note/id897499f8-cef7-11f1-93b7-ecdb8f39b753/1", "46c149c4751cede21e673a6c857420aadb6857f263584af1579c9ed7afaac3ad"⟩, "/us/pl/97/248/tII/s248/b", d127⟩
def a715 : Amendment := ⟨⟨"US:414A/note/id89749a2b-cef7-11f1-93b7-ecdb8f39b753/0", "fb3ae5fde48777e6e8af341af5c75fcf1e96bc8374448726c85407d71f554cee"⟩, "/us/pl/117/328/dT/tI/s101/c", d227⟩
def d268 : Checked :=
  ⟨⟨.plan,.after,⟨2015,12,31⟩⟩,"plan years beginning","after",20151231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a716 : Amendment := ⟨⟨"US:415/note/id897954f7-cef7-11f1-93b7-ecdb8f39b753/0", "394f154ca13a2ecd36bf4bfc0b993f9f3f524d07c08b04a3acf5768995f591f2"⟩, "/us/pl/116/94/dO/tI/s116/b/2", d268⟩
def a717 : Amendment := ⟨⟨"US:416/note/id897bc583-cef7-11f1-93b7-ecdb8f39b753/0", "6d3a8508812679844ea34fa28daa4070044e50e7c216d1a3128be15be2a40676"⟩, "/us/pl/117/328/dT/tIII/s310/b", d121⟩
def d269 : Checked :=
  ⟨⟨.plan,.after,⟨1986,12,31⟩⟩,"plan years beginning","after",19861231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a718 : Amendment := ⟨⟨"US:416/note/id897bc589-cef7-11f1-93b7-ecdb8f39b753/0", "f28ab7e772f8ce71ee043acdaf9f9657325d4dc8c51325e18ee95f7fe24d7a9c"⟩, "/us/pl/99/514/tXI/s1118/b", d269⟩
def a719 : Amendment := ⟨⟨"US:416/note/id897bc58a-cef7-11f1-93b7-ecdb8f39b753/0", "9f68f6b58f70fed38d1b93dd9e24c5c875bbd64ed91ad9f26af748f15cc8c4e6"⟩, "/us/pl/98/369/dA/tV/s524/a/2", d251⟩
def a720 : Amendment := ⟨⟨"US:416/note/id897bc58a-cef7-11f1-93b7-ecdb8f39b753/1", "9f68f6b58f70fed38d1b93dd9e24c5c875bbd64ed91ad9f26af748f15cc8c4e6"⟩, "/us/pl/98/369/dA/tV/s524/b/2", d250⟩
def a721 : Amendment := ⟨⟨"US:416/note/id897bc58a-cef7-11f1-93b7-ecdb8f39b753/2", "9f68f6b58f70fed38d1b93dd9e24c5c875bbd64ed91ad9f26af748f15cc8c4e6"⟩, "/us/pl/98/369/dA/tV/s524/c/2", d250⟩
def a722 : Amendment := ⟨⟨"US:417/note/id897e0fe5-cef7-11f1-93b7-ecdb8f39b753/0", "5a7eb40b21be982101c512ef159a78dd86e5adb9db3e78e80b0032755fb5659b"⟩, "/us/pl/104/188/tI/s1451/c", d246⟩
def d270 : Checked :=
  ⟨⟨.plan,.after,⟨1986,10,22⟩⟩,"plan years beginning","after",19861022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a723 : Amendment := ⟨⟨"US:417/note/id897e0fe9-cef7-11f1-93b7-ecdb8f39b753/1", "85ef2074de37038a77987746942cf2a8a1032286066b17f11fb136e569fc0a24"⟩, "/us/pl/99/514/tXVIII/s1898/b/6/C", d270⟩
def a724 : Amendment := ⟨⟨"US:419A/note/id898080cf-cef7-11f1-93b7-ecdb8f39b753/0", "5cc525513a497648b56047e88319c9953dc7d217791351a1e5936f92f47b7d36"⟩, "/us/pl/109/280/tVIII/s843/b", d43⟩
def d271 : Checked :=
  ⟨⟨.transfer,.after,⟨2022,12,29⟩⟩,"transfers made","after",20221229,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a725 : Amendment := ⟨⟨"US:420/note/id8982f16e-cef7-11f1-93b7-ecdb8f39b753/0", "c9673b32e91ccdfce252eaf441e803e06b257e8c857510ff202574cf2bf7959a"⟩, "/us/pl/117/328/dT/tVI/s606/c", d271⟩
def a726 : Amendment := ⟨⟨"US:420/note/id8982f16f-cef7-11f1-93b7-ecdb8f39b753/0", "f531f16f66c196d8f495eba7f53035063e87f9e1c75c52c54fbb9201ed708280"⟩, "/us/pl/116/260/dN/tII/s285/b", d55⟩
def a727 : Amendment := ⟨⟨"US:420/note/id8982f175-cef7-11f1-93b7-ecdb8f39b753/0", "be3a2b5fbce1123ad47b959b634de3440ad4c34609754faf1aa0200a799e1976"⟩, "/us/pl/108/357/tVII/s709/b/3", d67⟩
def d272 : Checked :=
  ⟨⟨.sale,.after,⟨2004,10,22⟩⟩,"sales","after",20041022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a728 : Amendment := ⟨⟨"US:421/note/id8982f195-cef7-11f1-93b7-ecdb8f39b753/1", "cbfdb1ff7bb5bb44fbe1af0e263f0641f68017af68e1d4853e1b90fd684382e7"⟩, "/us/pl/108/357/tVIII/s905/b", d272⟩
def a729 : Amendment := ⟨⟨"US:430/note/id8989f696-cef7-11f1-93b7-ecdb8f39b753/1", "70a3d4492899308f44d0710412b97561f428612ad215971a8da4141012869608"⟩, "/us/pl/117/2/tIX/s9705/c", d244⟩
def a730 : Amendment := ⟨⟨"US:430/note/id8989f69c-cef7-11f1-93b7-ecdb8f39b753/0", "7735c34a8af122f9147ec97b6be832936eca500c00b7fae4a55cb4daf452e2b1"⟩, "/us/pl/111/192/tII/s201/c", d263⟩
def a731 : Amendment := ⟨⟨"US:446/note/id89984e89-cef7-11f1-93b7-ecdb8f39b753/0", "59a0a03b68d894f281bbdd9b73ac4832f5ff99de65222d6c70ffee8ef92f5d96"⟩, "/us/pl/98/369/dA/tI/s161/b", d258⟩
def d273 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1997,6,8⟩⟩,"taxable years ending","after",19970608,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a732 : Amendment := ⟨⟨"US:447/note/id89984ead-cef7-11f1-93b7-ecdb8f39b753/0", "49e63096f4b5af15c279a8787ee0accf30d53a636c675dcda38a041fd19922ae"⟩, "/us/pl/105/34/tX/s1081/b", d273⟩
def a733 : Amendment := ⟨⟨"US:447/note/id89984eb0-cef7-11f1-93b7-ecdb8f39b753/0", "c480cbf7205e42ea7d2e8302086fab0c27603836a4402f537fbda6c7c9d25a13"⟩, "/us/pl/100/203/tX/s10205/d", d16⟩
def a734 : Amendment := ⟨⟨"US:447/note/id89984eb2-cef7-11f1-93b7-ecdb8f39b753/0", "ec7c9ba2d872fa09ef8b3cce50eabee619792225230e7ddc2cec3ca08f62d206"⟩, "/us/pl/97/248/tII/s230/b", d17⟩
def a735 : Amendment := ⟨⟨"US:447/note/id89984eb3-cef7-11f1-93b7-ecdb8f39b753/0", "73e358536bffd223c3109167c585808f17eaa60f3d49a256cff4a56278a4f3d6"⟩, "/us/pl/95/600/tIII/s351/b", d51⟩
def a736 : Amendment := ⟨⟨"US:447/note/id89984eb3-cef7-11f1-93b7-ecdb8f39b753/1", "73e358536bffd223c3109167c585808f17eaa60f3d49a256cff4a56278a4f3d6"⟩, "/us/pl/95/600/tIII/s353/b", d119⟩
def a737 : Amendment := ⟨⟨"US:448/note/id89984eed-cef7-11f1-93b7-ecdb8f39b753/0", "119dc89682edf32fdbab32f92e33a74f7a19fe566c96ca9b83079eb91e414b4c"⟩, "/us/pl/100/647/tVI/s6032/b", d11⟩
def d274 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1969,12,30⟩⟩,"taxable years ending","after",19691230,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a738 : Amendment := ⟨⟨"US:451/note/id899abf85-cef7-11f1-93b7-ecdb8f39b753/0", "0cc780af5b32474ad814280ee468c3549c36ea0557c7953cbb50e516a6dc1095"⟩, "/us/pl/91/172/tII/s215/b", d274⟩
def a739 : Amendment := ⟨⟨"US:453B/note/id899f7a61-cef7-11f1-93b7-ecdb8f39b753/0", "c51925983f0c19f09644b453bea1bcb87de3ef0006704bd776b0802eed8cae36"⟩, "/us/pl/115/97/tI/s13512/c", d1⟩
def a740 : Amendment := ⟨⟨"US:453B/note/id899f7a64-cef7-11f1-93b7-ecdb8f39b753/0", "fbdd5752665522eb01037ffced039801479dc9a3bcbd92eba39cff4bb6333cc9"⟩, "/us/pl/99/514/tX/s1011/c/1", d11⟩
def a741 : Amendment := ⟨⟨"US:457/note/id89a1ec44-cef7-11f1-93b7-ecdb8f39b753/0", "95f66cc5b3c637131e811df9a350c304f9c50e86ef8311d5810229207dea8ec2"⟩, "/us/pl/117/328/dT/tIII/s306/b", d58⟩
def a742 : Amendment := ⟨⟨"US:457/note/id89a1ec46-cef7-11f1-93b7-ecdb8f39b753/0", "a79171e6d350556d16bfd59848be9072f39923e43542df5d5884a1a2634dfccf"⟩, "/us/pl/115/97/tI/s13612/d", d1⟩
def a743 : Amendment := ⟨⟨"US:457/note/id89a1ec4e-cef7-11f1-93b7-ecdb8f39b753/0", "84ee908f843a6c0f9b8221d6c706aef0d9c31ad85566ade85466b4aa5ece78c5"⟩, "/us/pl/104/188/tI/s1447/c", d22⟩
def a744 : Amendment := ⟨⟨"US:457/note/id89a1ec55-cef7-11f1-93b7-ecdb8f39b753/0", "d0f90204f5c20acef2287e28f34871438ee96e49c62fb243227a7821ea26597c"⟩, "/us/pl/95/600/tI/s131/c/1", d14⟩
def d275 : Checked :=
  ⟨⟨.yearStart,.after,⟨1979,9,30⟩⟩,"taxable years beginning","after",19790930,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a745 : Amendment := ⟨⟨"US:458/note/id89a435a5-cef7-11f1-93b7-ecdb8f39b753/0", "b9ef34558710091a329df0d78b6bdb0450df679f0529726a676b1bb3ce7f2af4"⟩, "/us/pl/95/600/tIII/s372/c", d275⟩
def a746 : Amendment := ⟨⟨"US:460/note/id89a6a622-cef7-11f1-93b7-ecdb8f39b753/0", "ef55424f6a648aff96a6970ad37571e59e0d65ecd5cb818785b78c4986622dfd"⟩, "/us/pl/111/240/tII/s2023/b", d189⟩
def a747 : Amendment := ⟨⟨"US:461/note/id89a916c3-cef7-11f1-93b7-ecdb8f39b753/0", "f4b0e65f53d0da52b262a2dfb7324d304ba66dacb4f987598bb835892d836c3c"⟩, "/us/pl/117/169/tI/s13903/b/2", d33⟩
def a748 : Amendment := ⟨⟨"US:461/note/id89a916c4-cef7-11f1-93b7-ecdb8f39b753/0", "fae74bea31ef14f15501a719799379d753cd6e9f49b404347152974941b2dee6"⟩, "/us/pl/117/2/tIX/s9041/b", d0⟩
def a749 : Amendment := ⟨⟨"US:461/note/id89a916c6-cef7-11f1-93b7-ecdb8f39b753/0", "b06e09aaaced333113e0d891104fa26b2297ff1c90ce361d4a4d2570be2466b6"⟩, "/us/pl/115/97/tI/s11012/b", d1⟩
def a750 : Amendment := ⟨⟨"US:461/note/id89a916c8-cef7-11f1-93b7-ecdb8f39b753/0", "76a12850aa8dd108da2802b06d8ac9845c87546e28fa3d3bcb8215ee794e0f77"⟩, "/us/pl/110/246/s4/a", d42⟩
def d276 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1960,12,31⟩⟩,"taxable years ending","after",19601231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a751 : Amendment := ⟨⟨"US:461/note/id89a916d1-cef7-11f1-93b7-ecdb8f39b753/0", "bead9bb15ca5d3191a18c4528d581a100a66680c94d08eb923c05dce060304c6"⟩, "/us/pl/86/781/s6/b", d276⟩
def a752 : Amendment := ⟨⟨"US:468A/note/id89add254-cef7-11f1-93b7-ecdb8f39b753/0", "9d5c345d83f2ca6ba9b449bac198137c60be7cd661b3c23d94750aa83e2061c9"⟩, "/us/pl/109/58/tXIII/s1310/f", d4⟩
def a753 : Amendment := ⟨⟨"US:469/note/id89b04338-cef7-11f1-93b7-ecdb8f39b753/0", "3f2d51fdaa6ee613af4fef48e0e9203cb508f411259dd3e4dcc68a46bbcaf426"⟩, "/us/pl/108/357/tIII/s331/h", d113⟩
def a754 : Amendment := ⟨⟨"US:469/note/id89b0433c-cef7-11f1-93b7-ecdb8f39b753/0", "5a83c4444e4ad0c0084cc9f73e154fbb8c19a355bf01b1399a6b767dfd0c5b6d"⟩, "/us/pl/104/188/tXVII/s1704/d/2", d11⟩
def a755 : Amendment := ⟨⟨"US:469/note/id89b0433c-cef7-11f1-93b7-ecdb8f39b753/1", "5a83c4444e4ad0c0084cc9f73e154fbb8c19a355bf01b1399a6b767dfd0c5b6d"⟩, "/us/pl/104/188/tXVII/s1704/e/2", d11⟩
def a756 : Amendment := ⟨⟨"US:469/note/id89b0433d-cef7-11f1-93b7-ecdb8f39b753/0", "2754f9a8495c7a396d77aaad8175ca51213b4276d073f55210596c7122c7f8bf"⟩, "/us/pl/103/66/tXIII/s13143/c", d50⟩
def d277 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1997,8,5⟩⟩,"taxable years ending","after",19970805,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a757 : Amendment := ⟨⟨"US:471/note/id89b043ae-cef7-11f1-93b7-ecdb8f39b753/0", "6ce3ac7babd9dc1d51de1c25671617c6089747d74e6535b815571af35b0ee07e"⟩, "/us/pl/105/34/tIX/s961/b/1", d277⟩
def a758 : Amendment := ⟨⟨"US:472/note/id89b28cba-cef7-11f1-93b7-ecdb8f39b753/0", "d7e86474db79881f3f884548523f8ed0c3e573d5289faceab01bb8fd8ea67b2d"⟩, "/us/pl/98/369/dA/tI/s95/b", d258⟩
def a759 : Amendment := ⟨⟨"US:472/note/id89b28cbb-cef7-11f1-93b7-ecdb8f39b753/0", "3f3e62b39714b0e978bf9ae7ec68e83b235cac34c9555c7d840ad24c48772a29"⟩, "/us/pl/97/34/tII/s236/b", d17⟩
def a760 : Amendment := ⟨⟨"US:474/note/id89b28d11-cef7-11f1-93b7-ecdb8f39b753/0", "cc0d9e49b6d964df4c8f7306894b3d3c44cd38d4bf13c3c912ebea74657ce8a3"⟩, "/us/pl/97/34/tII/s237/c", d17⟩
def a761 : Amendment := ⟨⟨"US:501/note/id89b9b96a-cef7-11f1-93b7-ecdb8f39b753/0", "80bf3ca0a117aaf981dac5f12dc16b4a717b1c5b66e359be4233f8ee4604acc4"⟩, "/us/pl/116/94/dQ/tIII/s301/b", d1⟩
def d278 : Checked :=
  ⟨⟨.yearStart,.after,⟨2010,3,23⟩⟩,"taxable years beginning","after",20100323,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a762 : Amendment := ⟨⟨"US:501/note/id89b9b96e-cef7-11f1-93b7-ecdb8f39b753/1", "65ed1ebd460a159acdf454d441a92caee5f431ff0977cac3d4ba2e2a21a1542c"⟩, "/us/pl/111/148/tX/s10903/b", d278⟩
def a763 : Amendment := ⟨⟨"US:501/note/id89b9b96f-cef7-11f1-93b7-ecdb8f39b753/0", "28d87cab66784a5f7d5ae46794fdf10f8b7f7d5e2caf1b254590d78eddb2cd35"⟩, "/us/pl/109/280/tVIII/s862/b", d43⟩
def a764 : Amendment := ⟨⟨"US:501/note/id89b9b971-cef7-11f1-93b7-ecdb8f39b753/0", "4906fb9870c757c0cd07f1a6310cbe8a9a6c5d754807ebb126308243e4dc0ca6"⟩, "/us/pl/108/357/tIII/s319/e", d113⟩
def d279 : Checked :=
  ⟨⟨.yearStart,.after,⟨2003,11,11⟩⟩,"taxable years beginning","after",20031111,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a765 : Amendment := ⟨⟨"US:501/note/id89b9b972-cef7-11f1-93b7-ecdb8f39b753/0", "d302740efae2ba13dddb19f53f87e7a70c03eacdfde0067eb8d764035301aa1b"⟩, "/us/pl/108/121/tI/s105/b", d279⟩
def a766 : Amendment := ⟨⟨"US:501/note/id89b9b974-cef7-11f1-93b7-ecdb8f39b753/0", "2ef21ec8daa91e1452fd20f93e69dd34a8523c3affc22e8ea7394df15f8bf7d0"⟩, "/us/pl/105/34/tIX/s963/c", d31⟩
def a767 : Amendment := ⟨⟨"US:501/note/id89b9b974-cef7-11f1-93b7-ecdb8f39b753/1", "2ef21ec8daa91e1452fd20f93e69dd34a8523c3affc22e8ea7394df15f8bf7d0"⟩, "/us/pl/105/34/tIX/s974/b", d22⟩
def a768 : Amendment := ⟨⟨"US:501/note/id89b9b975-cef7-11f1-93b7-ecdb8f39b753/0", "8174bf14ffef6df090b4217cc0935b021d442dc091e28ac8551aad30bb431dc3"⟩, "/us/pl/104/191/tIII/s341/b", d22⟩
def d280 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1996,8,21⟩⟩,"taxable years ending","after",19960821,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a769 : Amendment := ⟨⟨"US:501/note/id89b9b975-cef7-11f1-93b7-ecdb8f39b753/1", "8174bf14ffef6df090b4217cc0935b021d442dc091e28ac8551aad30bb431dc3"⟩, "/us/pl/104/191/tIII/s342/b", d280⟩
def d281 : Checked :=
  ⟨⟨.yearStart,.after,⟨1996,8,20⟩⟩,"taxable years beginning","after",19960820,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a770 : Amendment := ⟨⟨"US:501/note/id89b9b975-cef7-11f1-93b7-ecdb8f39b753/2", "8174bf14ffef6df090b4217cc0935b021d442dc091e28ac8551aad30bb431dc3"⟩, "/us/pl/104/188/tI/s1114/b", d281⟩
def d282 : Checked :=
  ⟨⟨.yearStart,.from,⟨1994,1,1⟩⟩,"taxable years beginning","on or after",19940101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a771 : Amendment := ⟨⟨"US:501/note/id89b9b976-cef7-11f1-93b7-ecdb8f39b753/0", "3acf0d455439fcca757fee39dd3d874971dc6f4951c92c689ee42739eb58d710"⟩, "/us/pl/103/66/tXIII/s13146/c", d282⟩
def a772 : Amendment := ⟨⟨"US:501/note/id89b9b97b-cef7-11f1-93b7-ecdb8f39b753/0", "15b8caf59c735e0d104b5b522a28c0490236f1c2cfc3d430256c2460e4fdc12c"⟩, "/us/pl/99/514/tXVI/s1603/c", d11⟩
def d283 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1981,8,13⟩⟩,"taxable years ending","after",19810813,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a773 : Amendment := ⟨⟨"US:501/note/id89b9b97b-cef7-11f1-93b7-ecdb8f39b753/1", "15b8caf59c735e0d104b5b522a28c0490236f1c2cfc3d430256c2460e4fdc12c"⟩, "/us/pl/99/514/tXVIII/s1879/k/2", d283⟩
def d284 : Checked :=
  ⟨⟨.yearStart,.after,⟨1976,10,20⟩⟩,"taxable years beginning","after",19761020,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a774 : Amendment := ⟨⟨"US:501/note/id89b9b980-cef7-11f1-93b7-ecdb8f39b753/1", "bfd671abe1d249867a2d95e0fd1d387fa0040fdaffae3d5aefef8c31491dfaa5"⟩, "/us/pl/96/601/s3/b", d284⟩
def d285 : Checked :=
  ⟨⟨.yearStart,.after,⟨1974,12,31⟩⟩,"taxable years beginning","after",19741231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a775 : Amendment := ⟨⟨"US:501/note/id89b9b981-cef7-11f1-93b7-ecdb8f39b753/1", "676932721ccfacfdc63032773f3d15d2524017b29d4aec3926617c1878585150"⟩, "/us/pl/95/345/s1/b", d285⟩
def a776 : Amendment := ⟨⟨"US:501/note/id89b9b982-cef7-11f1-93b7-ecdb8f39b753/0", "43987fc9968215687ab6b9259238dd9db42fefca3170b19e30cae6c840859ead"⟩, "/us/pl/94/568/s1/d", d284⟩
def a777 : Amendment := ⟨⟨"US:501/note/id89b9b982-cef7-11f1-93b7-ecdb8f39b753/1", "43987fc9968215687ab6b9259238dd9db42fefca3170b19e30cae6c840859ead"⟩, "/us/pl/94/568/s2/b", d284⟩
def d286 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1976,12,31⟩⟩,"taxable years ending","after",19761231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a778 : Amendment := ⟨⟨"US:501/note/id89b9b982-cef7-11f1-93b7-ecdb8f39b753/3", "43987fc9968215687ab6b9259238dd9db42fefca3170b19e30cae6c840859ead"⟩, "/us/pl/94/455/tXIII/s1312/b", d286⟩
def d287 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1973,12,31⟩⟩,"taxable years ending","after",19731231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a779 : Amendment := ⟨⟨"US:501/note/id89bc2a84-cef7-11f1-93b7-ecdb8f39b753/0", "fb293e36d86343827b567ec7c211259a1c024e0aa6395bd23ac80e14bb403428"⟩, "/us/pl/93/310/s3/b", d287⟩
def a780 : Amendment := ⟨⟨"US:501/note/id89bc2a85-cef7-11f1-93b7-ecdb8f39b753/0", "e27dcc666511b78b60661fdeea793d72a6f385f8cfb2fd2d754caf06890741c6"⟩, "/us/pl/92/418/s1/c", d218⟩
def d288 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1968,6,28⟩⟩,"taxable years ending","after",19680628,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a781 : Amendment := ⟨⟨"US:501/note/id89bc2a88-cef7-11f1-93b7-ecdb8f39b753/0", "4b1a5d58af7610ccefc436e78d27dbbbc1c7e1eff711b415ffa4687631a5e478"⟩, "/us/pl/90/364/tI/s109/b", d288⟩
def d289 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1966,11,8⟩⟩,"taxable years ending","after",19661108,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a782 : Amendment := ⟨⟨"US:501/note/id89bc2a89-cef7-11f1-93b7-ecdb8f39b753/0", "b2b3b269a0ff45a40ee178b5c067f6763c69bfec40df85009f773498710ea432"⟩, "/us/pl/89/800/s6/c", d289⟩
def a783 : Amendment := ⟨⟨"US:507/note/id89be7437-cef7-11f1-93b7-ecdb8f39b753/0", "f336579f1cfb327c47e17e34de04ae6134154647b06620355a9e121b9542d84c"⟩, "/us/pl/98/369/dA/tIII/s313/b", d12⟩
def d290 : Checked :=
  ⟨⟨.yearStart,.after,⟨2006,8,17⟩⟩,"taxable years beginning","after",20060817,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a784 : Amendment := ⟨⟨"US:509/note/id89be7494-cef7-11f1-93b7-ecdb8f39b753/0", "4b2eca5269350f1f758c01b2e3fc6c85c4adc7c37a1b70b49e2984bd2b9ce111"⟩, "/us/pl/109/280/tXII/s1221/c", d290⟩
def a785 : Amendment := ⟨⟨"US:512/note/id89c3567f-cef7-11f1-93b7-ecdb8f39b753/1", "bf61b26c7180234833ae76989206d3294b3932471e034223bb62322038e970b4"⟩, "/us/pl/115/97/tI/s13703/b", d232⟩
def a786 : Amendment := ⟨⟨"US:512/note/id89c35688-cef7-11f1-93b7-ecdb8f39b753/1", "74c42cbc10ddcc171afca1c96fde820341b909d3c63ecb2289869a1f7d114de4"⟩, "/us/pl/105/34/tXV/s1523/b", d31⟩
def d291 : Checked :=
  ⟨⟨.acquisition,.from,⟨1994,1,1⟩⟩,"property acquired","on or after",19940101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a787 : Amendment := ⟨⟨"US:512/note/id89c3568a-cef7-11f1-93b7-ecdb8f39b753/1", "feb34a3abe4b5fcc48c20a8583a499e9b27fac1178ab4a8aa6a267e5e2a6491f"⟩, "/us/pl/103/66/tXIII/s13147/b", d291⟩
def a788 : Amendment := ⟨⟨"US:513/note/id89c59fd7-cef7-11f1-93b7-ecdb8f39b753/0", "b756d78789e4af9ee20708e4e14f113600de885aef8bd2cd9d1e2e9d56232021"⟩, "/us/pl/96/605/tI/s106/c/2", d218⟩
def a789 : Amendment := ⟨⟨"US:513/note/id89c59fd8-cef7-11f1-93b7-ecdb8f39b753/0", "849938cb12a9cc053356a417d8edd84e2b32b56b2450b047327b0c93f94971c0"⟩, "/us/pl/95/502/tIII/s301/b", d218⟩
def d292 : Checked :=
  ⟨⟨.yearStart,.from,⟨2006,8,17⟩⟩,"taxable years beginning","on or after",20060817,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a790 : Amendment := ⟨⟨"US:514/note/id89c5a056-cef7-11f1-93b7-ecdb8f39b753/0", "0494d90186bfcd40f9344d7062deaccf6b87b28ff6841f9312bbbc7061900d01"⟩, "/us/pl/109/280/tVIII/s866/b", d292⟩
def a791 : Amendment := ⟨⟨"US:514/note/id89c5a05e-cef7-11f1-93b7-ecdb8f39b753/0", "4ce0ec9598d1916bd6d062b8ca2ef0cd30f5547944b5e8f55626a8163fdd7696"⟩, "/us/pl/96/605/tI/s110/c", d101⟩
def a792 : Amendment := ⟨⟨"US:514/note/id89c5a061-cef7-11f1-93b7-ecdb8f39b753/0", "78634805e91aba4acaa36411714bef207d6be5d0bec0be91d514f09acf54cabd"⟩, "/us/pl/94/455/tXIII/s1308/b", d255⟩
def a793 : Amendment := ⟨⟨"US:521/note/id89c8117d-cef7-11f1-93b7-ecdb8f39b753/0", "a8089b6d4968dd14bbb3b57da7b0f3ff87acb8a6317895aac81217ca89932343"⟩, "/us/pl/108/357/tIII/s316/c", d113⟩
def a794 : Amendment := ⟨⟨"US:527/note/id89c8121f-cef7-11f1-93b7-ecdb8f39b753/0", "e7725f39750e98d544f1941a7b571c66da2a78d21a9f8c268ad4e2cc61e885fa"⟩, "/us/pl/97/34/tI/s128/b", d17⟩
def a795 : Amendment := ⟨⟨"US:528/note/id89ca5b40-cef7-11f1-93b7-ecdb8f39b753/0", "faf7097fa522c42785f6f05a0910bbad28f290c33f24a2554690c3dec01eb624"⟩, "/us/pl/105/34/tIX/s966/e", d22⟩
def a796 : Amendment := ⟨⟨"US:528/note/id89ca5b41-cef7-11f1-93b7-ecdb8f39b753/0", "b45929ef3ea311472a8551c9a574cfbbf4d1d411dab07094da2f50a7b6854fdc"⟩, "/us/pl/96/605/tI/s105/b", d101⟩
def d293 : Checked :=
  ⟨⟨.yearStart,.after,⟨1973,12,31⟩⟩,"taxable years beginning","after",19731231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a797 : Amendment := ⟨⟨"US:528/note/id89ca5b42-cef7-11f1-93b7-ecdb8f39b753/1", "d5537a67e327c0108193d5a401a2dc8e7887f67a04b474c52ed320fe2ee256be"⟩, "/us/pl/95/600/tVII/s701/n/2", d293⟩
def a798 : Amendment := ⟨⟨"US:529/note/id89ca5bcf-cef7-11f1-93b7-ecdb8f39b753/0", "33441351761ecce069f1d6765a9b2856bd47ab8636523805c3957935f559d664"⟩, "/us/pl/119/21/tVII/s70117/b", d0⟩
def d294 : Checked :=
  ⟨⟨.distribution,.after,⟨2025,7,4⟩⟩,"distributions made","after",20250704,
   some false, none, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a799 : Amendment := ⟨⟨"US:529/note/id89ca5bcf-cef7-11f1-93b7-ecdb8f39b753/1", "33441351761ecce069f1d6765a9b2856bd47ab8636523805c3957935f559d664"⟩, "/us/pl/119/21/tVII/s70413/a/2", d294⟩
def a800 : Amendment := ⟨⟨"US:529/note/id89ca5bcf-cef7-11f1-93b7-ecdb8f39b753/2", "33441351761ecce069f1d6765a9b2856bd47ab8636523805c3957935f559d664"⟩, "/us/pl/119/21/tVII/s70413/b/2", d0⟩
def a801 : Amendment := ⟨⟨"US:529/note/id89ca5bcf-cef7-11f1-93b7-ecdb8f39b753/3", "33441351761ecce069f1d6765a9b2856bd47ab8636523805c3957935f559d664"⟩, "/us/pl/119/21/tVII/s70414/c", d294⟩
def d295 : Checked :=
  ⟨⟨.distribution,.after,⟨2017,12,31⟩⟩,"distributions made","after",20171231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a802 : Amendment := ⟨⟨"US:529/note/id89ca5bd3-cef7-11f1-93b7-ecdb8f39b753/1", "b00095497d0420e34e4e50448837210eb997a1f99ed88032a4a892aef1e557c6"⟩, "/us/pl/115/97/tI/s11032/b", d295⟩
def a803 : Amendment := ⟨⟨"US:529/note/id89ca5bd4-cef7-11f1-93b7-ecdb8f39b753/0", "8786219edff3d2920d733b91a5e75e5a7a988aaac8b4e3a56e8ae76767cca7b4"⟩, "/us/pl/114/113/dQ/tIII/s302/a/2", d25⟩
def a804 : Amendment := ⟨⟨"US:529/note/id89cccbd5-cef7-11f1-93b7-ecdb8f39b753/0", "8802171dc108d3ff395c04a1f194b8b7282542801c8f0faf9789784a75335c71"⟩, "/us/pl/113/295/dB/tI/s105/b", d25⟩
def a805 : Amendment := ⟨⟨"US:529A/note/id89cccc31-cef7-11f1-93b7-ecdb8f39b753/0", "77920542f1014a2929814ff4df63fe22eae2e5c1974482c5ac34d1b61be6dd7e"⟩, "/us/pl/117/328/dT/tI/s124/b", d0⟩
def a806 : Amendment := ⟨⟨"US:529A/note/id89cccc34-cef7-11f1-93b7-ecdb8f39b753/0", "0897c6e07216bd57e72649041018eade34be367302358eda212311fae625d38b"⟩, "/us/pl/114/113/dQ/tIII/s303/d", d25⟩
def a807 : Amendment := ⟨⟨"US:530/note/id89cf3c89-cef7-11f1-93b7-ecdb8f39b753/0", "72f45878c42f9edc10e59ea55e206ac972c419d9ca26cf5f243f17b1fcfabbbe"⟩, "/us/pl/108/121/tI/s107/b", d6⟩
def a808 : Amendment := ⟨⟨"US:532/note/id89cf3d29-cef7-11f1-93b7-ecdb8f39b753/0", "01ad80ea668ee1a4ed8a03ab9623ac82bb2640045f01c49e4b42a8fcc186fb36"⟩, "/us/pl/98/369/dA/tI/s58/c", d258⟩
def a809 : Amendment := ⟨⟨"US:535/note/id89d18663-cef7-11f1-93b7-ecdb8f39b753/0", "d381e2a8e892e19ff7010d98fa66ca17023a241fd62a5fca069dd829d1a17623"⟩, "/us/pl/97/34/tII/s232/c", d17⟩
def a810 : Amendment := ⟨⟨"US:542/note/id89d186d2-cef7-11f1-93b7-ecdb8f39b753/0", "b5d5d025649f5c4270f9737b463e8e06c239074541726ad4c49f4baa306b3f90"⟩, "/us/pl/93/480/s3/b", d293⟩
def a811 : Amendment := ⟨⟨"US:542/note/id89d186d7-cef7-11f1-93b7-ecdb8f39b753/0", "47531bee558ce0a38683dd6674d2459363d54e9d569a4568c45b03ae9924d94c"⟩, "/us/pl/86/376/s3/b", d166⟩
def d296 : Checked :=
  ⟨⟨.yearEnd,.from,⟨1975,12,31⟩⟩,"taxable years ending","on or after",19751231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a812 : Amendment := ⟨⟨"US:543/note/id89d3f854-cef7-11f1-93b7-ecdb8f39b753/0", "c753de06406e762f140b7250b332caf6af628774be5d4d7179b652ba9d1b7a83"⟩, "/us/pl/94/455/tII/s211/b", d296⟩
def a813 : Amendment := ⟨⟨"US:543/note/id89d3f854-cef7-11f1-93b7-ecdb8f39b753/1", "c753de06406e762f140b7250b332caf6af628774be5d4d7179b652ba9d1b7a83"⟩, "/us/pl/94/455/tXXI/s2106/b", d119⟩
def a814 : Amendment := ⟨⟨"US:543/note/id89d3f856-cef7-11f1-93b7-ecdb8f39b753/0", "2baaea204b04c0a94fbd6fe9f33a8986e77e6347ff0e6eec2573134399ebbd8c"⟩, "/us/pl/88/484/s3/b", d19⟩
def a815 : Amendment := ⟨⟨"US:562/note/id89d668e4-cef7-11f1-93b7-ecdb8f39b753/2", "5b09f1c11c2542c515b29934b3eb5ccdb328b24e7ff3cb92eddb1a27ff66f0c5"⟩, "/us/pl/114/113/dQ/tIII/s320/c", d24⟩
def a816 : Amendment := ⟨⟨"US:563/note/id89d668fa-cef7-11f1-93b7-ecdb8f39b753/0", "62c554ace720b7d190d13895051e19259cdc8fcbc967b5e56f7f9bae76364768"⟩, "/us/pl/91/172/tIX/s914/b", d218⟩
def a817 : Amendment := ⟨⟨"US:585/note/id89d8b2aa-cef7-11f1-93b7-ecdb8f39b753/0", "9c3f1f370a2bf31984f937304eb447ced79bae3c3c74b39659a29908f684a5f8"⟩, "/us/pl/100/203/tX/s10301/c", d16⟩
def a818 : Amendment := ⟨⟨"US:613/note/id89dd6da3-cef7-11f1-93b7-ecdb8f39b753/0", "f1d0fc42f335a68de4a13f19b71de9b1ee323d519e70b150d818dfe3f159b3a9"⟩, "/us/pl/101/508/tXI/s11522/c", d9⟩
def d297 : Checked :=
  ⟨⟨.yearStart,.after,⟨1970,12,31⟩⟩,"taxable years beginning","after",19701231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a819 : Amendment := ⟨⟨"US:613/note/id89dd6da8-cef7-11f1-93b7-ecdb8f39b753/0", "7143d2aaf8f5bd5eff970e9f833a87ebb33c0d3f48bbb6a0eb7872caa33d4acb"⟩, "/us/pl/93/499/s2/b", d297⟩
def d298 : Checked :=
  ⟨⟨.yearStart,.after,⟨1969,10,9⟩⟩,"taxable years beginning","after",19691009,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a820 : Amendment := ⟨⟨"US:613/note/id89dd6da9-cef7-11f1-93b7-ecdb8f39b753/0", "3772bdf077cad4e30d86d12d492d7dc341a06107727bd4649b46ffbbb8b21504"⟩, "/us/pl/91/172/tV/s501/b", d298⟩
def d299 : Checked :=
  ⟨⟨.yearStart,.after,⟨1969,12,30⟩⟩,"taxable years beginning","after",19691230,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a821 : Amendment := ⟨⟨"US:613/note/id89dd6da9-cef7-11f1-93b7-ecdb8f39b753/1", "3772bdf077cad4e30d86d12d492d7dc341a06107727bd4649b46ffbbb8b21504"⟩, "/us/pl/91/172/tV/s502/b", d299⟩
def d300 : Checked :=
  ⟨⟨.yearStart,.after,⟨1966,11,13⟩⟩,"taxable years beginning","after",19661113,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a822 : Amendment := ⟨⟨"US:613/note/id89dd6daa-cef7-11f1-93b7-ecdb8f39b753/0", "c8943ba642545516f29c48947ad334125979dd3390b280aaee7a6881637426d1"⟩, "/us/pl/89/809/tII/s207/b", d300⟩
def a823 : Amendment := ⟨⟨"US:613/note/id89dd6daa-cef7-11f1-93b7-ecdb8f39b753/1", "c8943ba642545516f29c48947ad334125979dd3390b280aaee7a6881637426d1"⟩, "/us/pl/89/809/tII/s208/b", d300⟩
def a824 : Amendment := ⟨⟨"US:613/note/id89dd6dab-cef7-11f1-93b7-ecdb8f39b753/0", "ceeea49536edfb2195aff23a50d295b071d83b471a4f6a44b7d4db3e2c1c5fcd"⟩, "/us/pl/88/571/s6/b", d19⟩
def a825 : Amendment := ⟨⟨"US:613A/note/id89dfdf11-cef7-11f1-93b7-ecdb8f39b753/0", "8b9faaf502933a10246cbda05f0b44b1946596d8caeb5822b727d56826c388f6"⟩, "/us/pl/111/312/tVII/s706/b", d42⟩
def a826 : Amendment := ⟨⟨"US:613A/note/id89dfdf12-cef7-11f1-93b7-ecdb8f39b753/0", "c611852f9f76a63d824eb6310d9594da78e070f5dce1f8bbf702e76d2198d5cb"⟩, "/us/pl/109/432/dA/tI/s118/b", d4⟩
def a827 : Amendment := ⟨⟨"US:613A/note/id89dfdf13-cef7-11f1-93b7-ecdb8f39b753/0", "552720b6928c4c7a5823aa58f8db848d711e04ed7c633e047493483b81fdf080"⟩, "/us/pl/109/58/tXIII/s1328/b", d66⟩
def a828 : Amendment := ⟨⟨"US:613A/note/id89dfdf14-cef7-11f1-93b7-ecdb8f39b753/0", "57c9c82ec88f83baea5299ed623b29e2897e2dae03532bb5409197db4702dd90"⟩, "/us/pl/108/311/tIII/s314/b", d5⟩
def a829 : Amendment := ⟨⟨"US:613A/note/id89dfdf15-cef7-11f1-93b7-ecdb8f39b753/0", "9f2f758212fba6b780c21b8740e6792d55a2aeacf693ec6eb93f9f8582741d68"⟩, "/us/pl/107/147/tVI/s607/b", d29⟩
def a830 : Amendment := ⟨⟨"US:613A/note/id89dfdf16-cef7-11f1-93b7-ecdb8f39b753/0", "25b44b04e8989ba31b511be6317960ec61d072a12932a393e7ca0d77396d60d2"⟩, "/us/pl/106/170/tV/s504/b", d48⟩
def a831 : Amendment := ⟨⟨"US:613A/note/id89dfdf17-cef7-11f1-93b7-ecdb8f39b753/0", "8cf53aacda5f98079b77b4271f41909df68647b5e4a957ba03bbbaa88caa0685"⟩, "/us/pl/105/34/tIX/s972/b", d31⟩
def a832 : Amendment := ⟨⟨"US:613A/note/id89dfdf19-cef7-11f1-93b7-ecdb8f39b753/1", "a0b16d9978676e9a2c84cbdebbbc4d82f5868cdb29d5ac3ad273978d7eb3b85f"⟩, "/us/pl/101/508/tXI/s11523/c", d9⟩
def d301 : Checked :=
  ⟨⟨.sale,.after,⟨2004,12,31⟩⟩,"sales","after",20041231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a833 : Amendment := ⟨⟨"US:631/note/id89e24fb7-cef7-11f1-93b7-ecdb8f39b753/0", "67d3931d19342aa27f4ac8e35b76c7393bfcb6db837e93ab5b2e9ff90171552e"⟩, "/us/pl/108/357/tIII/s315/c", d301⟩
def a834 : Amendment := ⟨⟨"US:641/note/id89e25006-cef7-11f1-93b7-ecdb8f39b753/0", "a0515c300669a0155add7cedd7ff2032d98501792fa1fe957921a3386fcce32b"⟩, "/us/pl/115/97/tI/s13542/b", d1⟩
def a835 : Amendment := ⟨⟨"US:641/note/id89e25007-cef7-11f1-93b7-ecdb8f39b753/0", "e9b8dc9b39d5e24b746ae0a32f0b7c4383bb502996b169db88ae1ab7c9976dc8"⟩, "/us/pl/110/28/tVIII/s8236/b", d43⟩
def a836 : Amendment := ⟨⟨"US:642/note/id89e49937-cef7-11f1-93b7-ecdb8f39b753/0", "f4d8c6bbcffe8e216802a6b7cc97e61168da800a1b0555b0b84c4033a55f933d"⟩, "/us/pl/107/134/tI/s116/b", d129⟩
def d302 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1976,10,4⟩⟩,"taxable years ending","after",19761004,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a837 : Amendment := ⟨⟨"US:642/note/id89e49940-cef7-11f1-93b7-ecdb8f39b753/0", "f77a45b63fe80c43b574dc1312e3d230ada963b02111cdbf4907f6626ccbf0a8"⟩, "/us/pl/94/455/tXX/s2009/e/4", d302⟩
def d303 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1971,12,31⟩⟩,"taxable years ending","after",19711231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a838 : Amendment := ⟨⟨"US:642/note/id89e49941-cef7-11f1-93b7-ecdb8f39b753/0", "3f2d7b769bb2a93dd973e073d7e40f6187219ef38c483484e6b07cd6eaaa4aa7"⟩, "/us/pl/92/178/tIII/s303/d", d303⟩
def a839 : Amendment := ⟨⟨"US:643/note/id89e4998d-cef7-11f1-93b7-ecdb8f39b753/0", "361efc0799d8f79a884fc4ac23d5f17cd89de91897aa9e5743a93113eed03f53"⟩, "/us/pl/99/514/tXIV/s1404/d", d11⟩
def a840 : Amendment := ⟨⟨"US:643/note/id89e49992-cef7-11f1-93b7-ecdb8f39b753/0", "0b5cd9905e020a78a0dc2ffa1776dc171827ae30ce6293a9273937907bd74ddb"⟩, "/us/pl/94/455/tX/s1013/f/2", d99⟩
def a841 : Amendment := ⟨⟨"US:663/note/id89e70b1a-cef7-11f1-93b7-ecdb8f39b753/0", "725bcb5082f727466f9e0e2617cce916ba842258a28e281efb3a86ce46ed3613"⟩, "/us/pl/105/34/tXIII/s1306/c", d118⟩
def d304 : Checked :=
  ⟨⟨.death,.after,⟨1997,8,5⟩⟩,"estates of decedents dying","after",19970805,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a842 : Amendment := ⟨⟨"US:663/note/id89e70b1a-cef7-11f1-93b7-ecdb8f39b753/1", "725bcb5082f727466f9e0e2617cce916ba842258a28e281efb3a86ce46ed3613"⟩, "/us/pl/105/34/tXIII/s1307/c", d304⟩
def a843 : Amendment := ⟨⟨"US:664/note/id89e70b69-cef7-11f1-93b7-ecdb8f39b753/0", "44623a4675ad58f970bb9921e3d754409c9809cc55b741d7da9aec4075508f95"⟩, "/us/pl/109/432/dA/tIV/s424/b", d43⟩
def a844 : Amendment := ⟨⟨"US:668/note/id89e97beb-cef7-11f1-93b7-ecdb8f39b753/0", "fcfc67d36ecd60c737ea20a22f85fc42fbc3a247a6e3a87a476b62b5e88bcbee"⟩, "/us/pl/94/455/tX/s1014/d", d119⟩
def d305 : Checked :=
  ⟨⟨.yearStart,.after,⟨2008,8,29⟩⟩,"taxable years beginning","after",20080829,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a845 : Amendment := ⟨⟨"US:685/note/id89ee36e2-cef7-11f1-93b7-ecdb8f39b753/0", "360c96db0bb88392ec6027a1903c9ae59065da08eb83de0fbd54102b46e20e42"⟩, "/us/pl/110/317/s9/c", d305⟩
def a846 : Amendment := ⟨⟨"US:685/note/id89ee36e4-cef7-11f1-93b7-ecdb8f39b753/0", "ba93e51a9fb855d1ce8f4fb2cafb8956c35d84c5cf8d61aadf660366b61b646c"⟩, "/us/pl/105/34/tXIII/s1309/c", d277⟩
def d306 : Checked :=
  ⟨⟨.yearEnd,.from,⟨1961,2,28⟩⟩,"taxable years ending","on or after",19610228,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a847 : Amendment := ⟨⟨"US:692/note/id89ee3754-cef7-11f1-93b7-ecdb8f39b753/0", "ee85d8dfeb059c3d550ad5ae3837d1bb3726adc3a0c0dfea2c9d693b48580565"⟩, "/us/pl/93/597/s4/b", d306⟩
def d307 : Checked :=
  ⟨⟨.contribution,.after,⟨2004,10,22⟩⟩,"contributions made","after",20041022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a848 : Amendment := ⟨⟨"US:704/note/id89f080b1-cef7-11f1-93b7-ecdb8f39b753/0", "5031082eb1eb1aa06d95e889bd9059c1989fa4a1d15c2441cfbc1a1ec3c311e7"⟩, "/us/pl/108/357/tVIII/s833/d/1", d307⟩
def a849 : Amendment := ⟨⟨"US:761/note/id89f7acdf-cef7-11f1-93b7-ecdb8f39b753/0", "a79b7cc6e4df6bcfafc082f0ce9f51e992c71e9b40146a9cbeb6a6a6676ded78"⟩, "/us/pl/110/28/tVIII/s8215/c", d43⟩
def a850 : Amendment := ⟨⟨"US:801/note/id89f7ad09-cef7-11f1-93b7-ecdb8f39b753/0", "d5dbc867051b6f8c2c858ae23cab134d2718d40808ec638f41c8f8051ec786e6"⟩, "/us/pl/115/97/tI/s13514/c", d1⟩
def a851 : Amendment := ⟨⟨"US:807/note/id89fc8ee6-cef7-11f1-93b7-ecdb8f39b753/0", "96893a1956b45a5f664dcdd6ca198f02f00ff8aadc38190680790659d834e860"⟩, "/us/pl/115/97/tI/s13513/b", d1⟩
def a852 : Amendment := ⟨⟨"US:807/note/id89fc8ee8-cef7-11f1-93b7-ecdb8f39b753/0", "a5613e2815d83ef082622782a528f5e3105215f1ec123ef7f399daf8444066a3"⟩, "/us/pl/108/218/tII/s205/c", d61⟩
def d308 : Checked :=
  ⟨⟨.yearStart,.from,⟨1990,9,30⟩⟩,"taxable years beginning","on or after",19900930,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a853 : Amendment := ⟨⟨"US:807/note/id89fc8eeb-cef7-11f1-93b7-ecdb8f39b753/0", "3fb8fcb65990c78b02228ed845286c74fe298ef909e9203a8363969e3bf626a8"⟩, "/us/pl/101/508/tXI/s11302/b", d308⟩
def a854 : Amendment := ⟨⟨"US:812/note/id89fed847-cef7-11f1-93b7-ecdb8f39b753/0", "21915274d41c6387a310449934014dc2eead714f8b4493ab7bd772b1e5f7677c"⟩, "/us/pl/115/97/tI/s13518/c", d1⟩
def a855 : Amendment := ⟨⟨"US:816/note/id89fed8a3-cef7-11f1-93b7-ecdb8f39b753/0", "7d0f4efa47f4857d1878ebe11b4952732c3e42c9873cbc21b7a12049fcc3156c"⟩, "/us/pl/100/203/tX/s10242/d", d16⟩
def a856 : Amendment := ⟨⟨"US:817/note/id89fed8d7-cef7-11f1-93b7-ecdb8f39b753/0", "28669cea6120a031e20ff36e6c4798d05e73f6b5a473b49790fa19958b26d343"⟩, "/us/pl/105/34/tXII/s1271/c", d118⟩
def a857 : Amendment := ⟨⟨"US:817/note/id89fed8d8-cef7-11f1-93b7-ecdb8f39b753/0", "64226916f1d4f230fddd074c8a6a2824a0e44694b655797b594875b4d5ea86d4"⟩, "/us/pl/104/188/tI/s1611/b", d7⟩
def a858 : Amendment := ⟨⟨"US:817/note/id89fed8d9-cef7-11f1-93b7-ecdb8f39b753/0", "5b932bfe2af5d8075d72488a3da73d8ff22b9e1cbbef0785c673766d95e0c145"⟩, "/us/pl/100/647/tVI/s6080/b", d16⟩
def a859 : Amendment := ⟨⟨"US:831/note/id8a014a6c-cef7-11f1-93b7-ecdb8f39b753/0", "bb72c2f8283dc9c777138061e654acfcb601ea6f4e8fd91e2ab3c1d6a8f87c2d"⟩, "/us/pl/114/113/dQ/tIII/s333/c", d86⟩
def a860 : Amendment := ⟨⟨"US:832/note/id8a0393d9-cef7-11f1-93b7-ecdb8f39b753/0", "2ffc40248aeaa504aa86006db5c7719c1bd3ff70b58386dd9e8ce49f44390898"⟩, "/us/pl/115/97/tI/s13515/b", d1⟩
def a861 : Amendment := ⟨⟨"US:832/note/id8a0393df-cef7-11f1-93b7-ecdb8f39b753/1", "246b39466d2e203a5ffcc09546d606c2e18ee7bc0567602af0853c602583910a"⟩, "/us/pl/99/514/tX/s1022/b", d11⟩
def a862 : Amendment := ⟨⟨"US:833/note/id8a060427-cef7-11f1-93b7-ecdb8f39b753/0", "59b1f175ec4eafd805f5da78fbd1cbbc5639d37bbaf2b15ea27d1b6e7e337506"⟩, "/us/pl/113/235/dN/s102/b", d42⟩
def a863 : Amendment := ⟨⟨"US:833/note/id8a060428-cef7-11f1-93b7-ecdb8f39b753/0", "7c9db381892f75eb8478cc4ad69ddef2f070739ca1d822bc25923835c341e408"⟩, "/us/pl/111/148/tIX/s9016/b", d42⟩
def d309 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1996,12,31⟩⟩,"taxable years ending","after",19961231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a864 : Amendment := ⟨⟨"US:833/note/id8a06042a-cef7-11f1-93b7-ecdb8f39b753/0", "1df60e6dbf5dcf17826bc44f79969b75a320901523f85abd25f00c63d01a1627"⟩, "/us/pl/104/191/tIII/s351/b", d309⟩
def a865 : Amendment := ⟨⟨"US:846/note/id8a087607-cef7-11f1-93b7-ecdb8f39b753/0", "2e72f319ea56e341036455507cba4e1f1c34a23d5a40d17db21bbb0485e77cfd"⟩, "/us/pl/115/97/tI/s13523/d", d1⟩
def a866 : Amendment := ⟨⟨"US:847/note/id8a087610-cef7-11f1-93b7-ecdb8f39b753/0", "a0c55bd2ad669e5e81c594ec4d70917d492e5fbb8679b1c5bade7efe42737bb1"⟩, "/us/pl/115/97/tI/s13516/b", d1⟩
def a867 : Amendment := ⟨⟨"US:851/note/id8a0abfa6-cef7-11f1-93b7-ecdb8f39b753/0", "b0453d2a612702f5f3b38c0b35008b22e451f50b82b671738716a6aa78a60805"⟩, "/us/pl/99/514/tVI/s652/c", d11⟩
def a868 : Amendment := ⟨⟨"US:851/note/id8a0abfa6-cef7-11f1-93b7-ecdb8f39b753/1", "b0453d2a612702f5f3b38c0b35008b22e451f50b82b671738716a6aa78a60805"⟩, "/us/pl/99/514/tVI/s653/d", d234⟩
def a869 : Amendment := ⟨⟨"US:851/note/id8a0abfa8-cef7-11f1-93b7-ecdb8f39b753/0", "2da7179248688c8eb5e3fdac9c6ced3cd6ac006ff41a2f8a80661d7623f1306c"⟩, "/us/pl/95/600/tVII/s701/s/3", d99⟩
def d310 : Checked :=
  ⟨⟨.yearStart,.after,⟨2010,12,22⟩⟩,"taxable years beginning","after",20101222,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a870 : Amendment := ⟨⟨"US:852/note/id8a0d3054-cef7-11f1-93b7-ecdb8f39b753/0", "e21b8e84a3ef8c523778d6f400fbfcc59d380f498c9349dfed2d4b5ff75531bd"⟩, "/us/pl/111/325/tIII/s301/h", d310⟩
def a871 : Amendment := ⟨⟨"US:852/note/id8a0d3054-cef7-11f1-93b7-ecdb8f39b753/1", "e21b8e84a3ef8c523778d6f400fbfcc59d380f498c9349dfed2d4b5ff75531bd"⟩, "/us/pl/111/325/tIII/s302/c", d310⟩
def a872 : Amendment := ⟨⟨"US:852/note/id8a0d3054-cef7-11f1-93b7-ecdb8f39b753/2", "e21b8e84a3ef8c523778d6f400fbfcc59d380f498c9349dfed2d4b5ff75531bd"⟩, "/us/pl/111/325/tIII/s303/b", d310⟩
def a873 : Amendment := ⟨⟨"US:852/note/id8a0d3054-cef7-11f1-93b7-ecdb8f39b753/3", "e21b8e84a3ef8c523778d6f400fbfcc59d380f498c9349dfed2d4b5ff75531bd"⟩, "/us/pl/111/325/tIII/s308/c", d310⟩
def a874 : Amendment := ⟨⟨"US:852/note/id8a0d305c-cef7-11f1-93b7-ecdb8f39b753/0", "e33cfb3dcabdde2cf927c2e6d346c72b5c24b46e3a4bbe9365a972437205318e"⟩, "/us/pl/99/514/tVI/s655/b", d234⟩
def a875 : Amendment := ⟨⟨"US:852/note/id8a0d305d-cef7-11f1-93b7-ecdb8f39b753/2", "657c98fab85d6a9cc8805ac786c0e55aecb13b6a4c76ac2817505746cc34b7ac"⟩, "/us/pl/98/369/dA/tX/s1071/b/2", d14⟩
def a876 : Amendment := ⟨⟨"US:852/note/id8a0d3060-cef7-11f1-93b7-ecdb8f39b753/1", "f3af051df5acd11596d2ed551bdd614017356a7d16128ee2d16aa3a0162c611c"⟩, "/us/pl/94/455/tXXI/s2137/e", d99⟩
def a877 : Amendment := ⟨⟨"US:852/note/id8a0d3061-cef7-11f1-93b7-ecdb8f39b753/0", "7a759f9f79c645f843bdfd008676c48c908810272e01792ac1f31bfb8deb0bf5"⟩, "/us/pl/91/172/tV/s511/d", d218⟩
def a878 : Amendment := ⟨⟨"US:853A/note/id8a0fa1a7-cef7-11f1-93b7-ecdb8f39b753/0", "fa22961352f90dfc9c2da9a63dc8f4c63d0b58804ab1704382a45bf0c56a93d1"⟩, "/us/pl/111/5/dB/tI/s1541/c", d53⟩
def a879 : Amendment := ⟨⟨"US:856/note/id8a145c46-cef7-11f1-93b7-ecdb8f39b753/0", "56ee45d43f5dcd758d2b9f1daace866f4c885f171d34d16c0d10418a02fe39cf"⟩, "/us/pl/119/21/tVII/s70439/b", d0⟩
def a880 : Amendment := ⟨⟨"US:856/note/id8a145c48-cef7-11f1-93b7-ecdb8f39b753/0", "fe3fd9365d3ca298d8b7eaf43ce86d3bef234b4c52f194d5603b6661a73d426a"⟩, "/us/pl/114/113/dQ/tIII/s312/b", d1⟩
def a881 : Amendment := ⟨⟨"US:856/note/id8a145c48-cef7-11f1-93b7-ecdb8f39b753/1", "fe3fd9365d3ca298d8b7eaf43ce86d3bef234b4c52f194d5603b6661a73d426a"⟩, "/us/pl/114/113/dQ/tIII/s317/c", d24⟩
def a882 : Amendment := ⟨⟨"US:856/note/id8a145c48-cef7-11f1-93b7-ecdb8f39b753/2", "fe3fd9365d3ca298d8b7eaf43ce86d3bef234b4c52f194d5603b6661a73d426a"⟩, "/us/pl/114/113/dQ/tIII/s318/b", d24⟩
def a883 : Amendment := ⟨⟨"US:856/note/id8a145c48-cef7-11f1-93b7-ecdb8f39b753/3", "fe3fd9365d3ca298d8b7eaf43ce86d3bef234b4c52f194d5603b6661a73d426a"⟩, "/us/pl/114/113/dQ/tIII/s319/c", d24⟩
def a884 : Amendment := ⟨⟨"US:856/note/id8a145c48-cef7-11f1-93b7-ecdb8f39b753/4", "fe3fd9365d3ca298d8b7eaf43ce86d3bef234b4c52f194d5603b6661a73d426a"⟩, "/us/pl/114/113/dQ/tIII/s321/c", d24⟩
def a885 : Amendment := ⟨⟨"US:856/note/id8a16a63d-cef7-11f1-93b7-ecdb8f39b753/0", "94445c508aad4082fda86f4bd53ffc4bcdee3a01a2529b91d863cb559d823904"⟩, "/us/pl/106/170/tV/s542/b/3/A/ii", d109⟩
def a886 : Amendment := ⟨⟨"US:856/note/id8a16a63d-cef7-11f1-93b7-ecdb8f39b753/3", "94445c508aad4082fda86f4bd53ffc4bcdee3a01a2529b91d863cb559d823904"⟩, "/us/pl/106/170/tV/s551/b", d109⟩
def a887 : Amendment := ⟨⟨"US:856/note/id8a16a63d-cef7-11f1-93b7-ecdb8f39b753/4", "94445c508aad4082fda86f4bd53ffc4bcdee3a01a2529b91d863cb559d823904"⟩, "/us/pl/106/170/tV/s561/b", d109⟩
def a888 : Amendment := ⟨⟨"US:856/note/id8a16a640-cef7-11f1-93b7-ecdb8f39b753/0", "315cd8c85e6f9febbd8f9329d86a8bf707f8bba617ba1a76fc76025cd28c45dd"⟩, "/us/pl/103/66/tXIII/s13149/b", d50⟩
def d311 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1988,11,10⟩⟩,"taxable years ending","after",19881110,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a889 : Amendment := ⟨⟨"US:856/note/id8a16a641-cef7-11f1-93b7-ecdb8f39b753/1", "d6e0ef7e1b8386cb1988736585ffa5cff10ce81b4bed5078f12e99deb84b9311"⟩, "/us/pl/100/647/tI/s1006/p/4/B", d311⟩
def a890 : Amendment := ⟨⟨"US:857/note/id8a191706-cef7-11f1-93b7-ecdb8f39b753/0", "35403271258db7e215ac05a632a6d2952a0649d903c5825fa37c6bbbd4d8e374"⟩, "/us/pl/108/357/tIII/s321/b", d113⟩
def a891 : Amendment := ⟨⟨"US:857/note/id8a19170a-cef7-11f1-93b7-ecdb8f39b753/0", "6ef633515f49b2b8148701adf25f76b51d7af944499aaa1f713d5023d0722756"⟩, "/us/pl/106/170/tV/s556/c", d109⟩
def a892 : Amendment := ⟨⟨"US:860/note/id8a1b8869-cef7-11f1-93b7-ecdb8f39b753/0", "e0a8f7ca180cb47f838b7324406e4cf862fcba77798c1f8b20ac335553f6f0f7"⟩, "/us/pl/111/325/tV/s501/c", d310⟩
def a893 : Amendment := ⟨⟨"US:861/note/id8a2042ab-cef7-11f1-93b7-ecdb8f39b753/0", "d989329c3586c446ee9c5ede75cdeb0c59c4761e01dc0ea482b69b61eeca06c8"⟩, "/us/pl/108/357/tIV/s410/b", d5⟩
def d312 : Checked :=
  ⟨⟨.yearStart,.after,⟨1978,11,6⟩⟩,"taxable years beginning","after",19781106,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a894 : Amendment := ⟨⟨"US:861/note/id8a2042b6-cef7-11f1-93b7-ecdb8f39b753/1", "c0759b5617518ac70434908599be0a7e83501cbec650945ecd6b781f2e0a9a67"⟩, "/us/pl/95/600/tV/s540/b", d312⟩
def a895 : Amendment := ⟨⟨"US:861/note/id8a2042b8-cef7-11f1-93b7-ecdb8f39b753/0", "140760136b81e7266db8790cbda8e0967f806fe1f4e2b35b3779047e51ea623e"⟩, "/us/pl/94/455/tI/s1036/c", d119⟩
def a896 : Amendment := ⟨⟨"US:863/note/id8a22b40f-cef7-11f1-93b7-ecdb8f39b753/0", "29da3c44ef14fd5e6b1fc0f5a71165c40ae151178ed81d51d1e1cf23394f9af8"⟩, "/us/pl/115/97/tI/s14303/b", d1⟩
def a897 : Amendment := ⟨⟨"US:863/note/id8a22b413-cef7-11f1-93b7-ecdb8f39b753/1", "2af87534ea645228572acb910001869b901910ef1ba32b5c0fd04edef4d2bf2c"⟩, "/us/pl/99/514/tXII/s1213/b", d11⟩
def a898 : Amendment := ⟨⟨"US:864/note/id8a276ea0-cef7-11f1-93b7-ecdb8f39b753/0", "436ae3ad2865bb29e00e4fcaea0360ccce2a433df0b51a8d2f28899ed5236e05"⟩, "/us/pl/117/2/tIX/s9671/b", d18⟩
def a899 : Amendment := ⟨⟨"US:864/note/id8a276ea1-cef7-11f1-93b7-ecdb8f39b753/1", "abfd9b383f771fe9ea685c8b7de544f414a6b2bb007e7763d9ef348f58b6f8b8"⟩, "/us/pl/115/97/tI/s14502/b", d1⟩
def d313 : Checked :=
  ⟨⟨.yearStart,.after,⟨2010,8,10⟩⟩,"taxable years beginning","after",20100810,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a900 : Amendment := ⟨⟨"US:864/note/id8a276ea2-cef7-11f1-93b7-ecdb8f39b753/0", "f9cbc57a86fa6a8186eb8e4047290cf6d802359a2ddf63d254ea4b7b04b3cefd"⟩, "/us/pl/111/226/tII/s216/b", d313⟩
def a901 : Amendment := ⟨⟨"US:864/note/id8a276ea3-cef7-11f1-93b7-ecdb8f39b753/0", "890c8b4b5a0fe63a4402065dbad88f28c31c05c2e98a8994ef929793585a181b"⟩, "/us/pl/111/92/s15/c", d26⟩
def a902 : Amendment := ⟨⟨"US:864/note/id8a276ea4-cef7-11f1-93b7-ecdb8f39b753/0", "29209e880c1c5a05c03dd168395a4646f1ea54a2098757c064e3239d2ad290f7"⟩, "/us/pl/110/289/dC/tIII/s3093/c", d27⟩
def a903 : Amendment := ⟨⟨"US:864/note/id8a276ea5-cef7-11f1-93b7-ecdb8f39b753/0", "205ec59829e92a0d2e6d1c635ac8c3c693c7240f905953aa01500a7298305f22"⟩, "/us/pl/108/357/tIV/s401/c", d27⟩
def a904 : Amendment := ⟨⟨"US:864/note/id8a276ea5-cef7-11f1-93b7-ecdb8f39b753/1", "205ec59829e92a0d2e6d1c635ac8c3c693c7240f905953aa01500a7298305f22"⟩, "/us/pl/108/357/tIV/s403/c", d6⟩
def a905 : Amendment := ⟨⟨"US:864/note/id8a276ea5-cef7-11f1-93b7-ecdb8f39b753/3", "205ec59829e92a0d2e6d1c635ac8c3c693c7240f905953aa01500a7298305f22"⟩, "/us/pl/108/357/tVIII/s894/b", d113⟩
def a906 : Amendment := ⟨⟨"US:864/note/id8a276ea8-cef7-11f1-93b7-ecdb8f39b753/0", "a4d06b81c2bbb64af833b3dd8777c7df55d968e4defad2978234d9ffae20d3ef"⟩, "/us/pl/105/34/tXI/s1162/b", d31⟩
def d314 : Checked :=
  ⟨⟨.yearStart,.after,⟨1989,8,1⟩⟩,"taxable years beginning","after",19890801,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a907 : Amendment := ⟨⟨"US:864/note/id8a276ea9-cef7-11f1-93b7-ecdb8f39b753/0", "757b25bc6aff608bedfa055c50c3a599c5540c6efd6442eca37a51741756747d"⟩, "/us/pl/102/227/tI/s101/b", d314⟩
def a908 : Amendment := ⟨⟨"US:864/note/id8a276eaa-cef7-11f1-93b7-ecdb8f39b753/0", "2091eae1d8eca0bb51f3c42c5e03cac0d469eb22f93983ebe3ba66aa66fb9648"⟩, "/us/pl/101/508/tXI/s11401/b", d314⟩
def a909 : Amendment := ⟨⟨"US:864/note/id8a276ead-cef7-11f1-93b7-ecdb8f39b753/1", "a742658a98ddd034ac7daf18fdf320f78618840e8994e1dbbfa7530795c2884c"⟩, "/us/pl/99/514/tXII/s1223/c", d11⟩
def a910 : Amendment := ⟨⟨"US:864/note/id8a276ead-cef7-11f1-93b7-ecdb8f39b753/2", "a742658a98ddd034ac7daf18fdf320f78618840e8994e1dbbfa7530795c2884c"⟩, "/us/pl/99/514/tXII/s1242/c", d11⟩
def a911 : Amendment := ⟨⟨"US:871/note/id8a2c29e7-cef7-11f1-93b7-ecdb8f39b753/0", "7362f39947640830bbc5f9cda7ffbd487d15e624fda4069736693d0c440bd8ee"⟩, "/us/pl/114/113/dQ/tI/s125/b", d25⟩
def a912 : Amendment := ⟨⟨"US:871/note/id8a2c29e8-cef7-11f1-93b7-ecdb8f39b753/0", "3f16fc7ddb2c6d144c38e158821cf5a9dd460323f9b41af005b72cf270283cdd"⟩, "/us/pl/113/295/dA/tI/s132/b", d57⟩
def a913 : Amendment := ⟨⟨"US:871/note/id8a2c29e9-cef7-11f1-93b7-ecdb8f39b753/0", "e9fc37b037f9298e3e3bbe3184e27cb558ffcf42e4855c98334b8ae7d8afe322"⟩, "/us/pl/112/240/tIII/s320/b", d21⟩
def a914 : Amendment := ⟨⟨"US:871/note/id8a2c29ea-cef7-11f1-93b7-ecdb8f39b753/0", "ae9ad7c84734fdb1fd6db2d9528087ba4be1dc65ce1246e9f3779e2c2a802800"⟩, "/us/pl/111/312/tVII/s748/b", d42⟩
def d315 : Checked :=
  ⟨⟨.payment,.after,⟨2004,12,31⟩⟩,"payments made","after",20041231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a915 : Amendment := ⟨⟨"US:871/note/id8a2c29ed-cef7-11f1-93b7-ecdb8f39b753/0", "d93f1ecdfb6854f53ec22b30bc14c13ecef41939c1bcb3493965306c50651a8c"⟩, "/us/pl/108/357/tIV/s409/b", d315⟩
def a916 : Amendment := ⟨⟨"US:871/note/id8a2c29f5-cef7-11f1-93b7-ecdb8f39b753/1", "978ce7b70de8501249da8f3b3816e247c462f386417ab21d659bf434577838ae"⟩, "/us/pl/100/647/tVI/s6128/b", d311⟩
def a917 : Amendment := ⟨⟨"US:879/note/id8a2e9b4b-cef7-11f1-93b7-ecdb8f39b753/0", "f85d06a23e7c09a4473e0b12f4592fcfa442af269fd2594d3a98477a193010a0"⟩, "/us/pl/98/369/dA/tI/s139/c", d12⟩
def a918 : Amendment := ⟨⟨"US:882/note/id8a30e5ac-cef7-11f1-93b7-ecdb8f39b753/0", "1fa72e943a0fd51e3c3c169e429f4570ef504186ddf99eb4783232d3812b8dfe"⟩, "/us/pl/100/647/tVI/s6133/c", d10⟩
def d316 : Checked :=
  ⟨⟨.yearStart,.after,⟨1985,11,16⟩⟩,"taxable years beginning","after",19851116,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a919 : Amendment := ⟨⟨"US:882/note/id8a30e5ad-cef7-11f1-93b7-ecdb8f39b753/0", "8cc9fb9f7f04beb086ba83c37d0fbd6862b6fbae644f91aea3567eb9c09fef5a"⟩, "/us/pl/99/514/tXII/s1236/b", d316⟩
def d317 : Checked :=
  ⟨⟨.payment,.after,⟨1974,11,18⟩⟩,"payments made","after",19741118,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a920 : Amendment := ⟨⟨"US:883/note/id8a30e5cd-cef7-11f1-93b7-ecdb8f39b753/0", "d0738db3616110d6c0478ecf778e28242aa78c1d194b085820ce7ab871b366bd"⟩, "/us/pl/94/164/s6/b", d317⟩
def a921 : Amendment := ⟨⟨"US:884/note/id8a33561f-cef7-11f1-93b7-ecdb8f39b753/0", "82d7797ecef020908b15b4e45d61c38629314a0fa0c48b1d94d8ef1d29ab0a06"⟩, "/us/pl/99/514/s1241/e", d11⟩
def a922 : Amendment := ⟨⟨"US:901/note/id8a3a821e-cef7-11f1-93b7-ecdb8f39b753/0", "fc3c0080d47bf911c70ed407688e6875e6c9cc65182cf76cc73ef71ef616d258"⟩, "/us/pl/100/203/tX/s10231/c", d16⟩
def a923 : Amendment := ⟨⟨"US:904/note/id8a3f3d37-cef7-11f1-93b7-ecdb8f39b753/0", "a6c7848873286d7c0e0d7ca30310a36816e1a3a4b3213b99fe2263abc3917e79"⟩, "/us/pl/119/21/tVII/s70311/c", d0⟩
def a924 : Amendment := ⟨⟨"US:904/note/id8a3f3d37-cef7-11f1-93b7-ecdb8f39b753/1", "a6c7848873286d7c0e0d7ca30310a36816e1a3a4b3213b99fe2263abc3917e79"⟩, "/us/pl/119/21/tVII/s70313/b", d0⟩
def a925 : Amendment := ⟨⟨"US:904/note/id8a3f3d38-cef7-11f1-93b7-ecdb8f39b753/1", "25bf0073db850c83fcc2135a88b39b95801ac1a8c68a73dfe05918750bea35e0"⟩, "/us/pl/115/97/tI/s14302/c", d1⟩
def a926 : Amendment := ⟨⟨"US:904/note/id8a3f3d38-cef7-11f1-93b7-ecdb8f39b753/2", "25bf0073db850c83fcc2135a88b39b95801ac1a8c68a73dfe05918750bea35e0"⟩, "/us/pl/115/97/tI/s14304/b", d1⟩
def a927 : Amendment := ⟨⟨"US:904/note/id8a3f3d3b-cef7-11f1-93b7-ecdb8f39b753/0", "5d7b8cffe4e1d1ad88e4d09d7ca6a3df779d8a219ed55f48418a21a1932ddb54"⟩, "/us/pl/111/226/tII/s213/b", d313⟩
def a928 : Amendment := ⟨⟨"US:904/note/id8a3f3d43-cef7-11f1-93b7-ecdb8f39b753/0", "f2901277840d420cd81057ac05138d53e6475a3f63db932cbcf459b9286415dd"⟩, "/us/pl/105/34/tXI/s1101/b", d31⟩
def a929 : Amendment := ⟨⟨"US:904/note/id8a3f3d43-cef7-11f1-93b7-ecdb8f39b753/1", "f2901277840d420cd81057ac05138d53e6475a3f63db932cbcf459b9286415dd"⟩, "/us/pl/105/34/tXI/s1105/c", d6⟩
def a930 : Amendment := ⟨⟨"US:904/note/id8a3f3d45-cef7-11f1-93b7-ecdb8f39b753/0", "f3282b170b0e450cd07071ee1a3756b6816786546e1f94719cd306ccbe918434"⟩, "/us/pl/103/66/tXIII/s13235/c", d8⟩
def d318 : Checked :=
  ⟨⟨.yearStart,.after,⟨1989,7,10⟩⟩,"taxable years beginning","after",19890710,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a931 : Amendment := ⟨⟨"US:904/note/id8a3f3d47-cef7-11f1-93b7-ecdb8f39b753/0", "d669fe1d288de9730da84afeee4b89005ce1ae249b2e4469b85c7789b0bebf3f"⟩, "/us/pl/101/239/tVII/s7402/b", d318⟩
def a932 : Amendment := ⟨⟨"US:904/note/id8a41ad4e-cef7-11f1-93b7-ecdb8f39b753/1", "951669d1ac360fc72ca1a0e8dc298a828d92d6bb8ab1106836cdbced0a5eb82a"⟩, "/us/pl/95/600/tVII/s701/u/2/D", d99⟩
def a933 : Amendment := ⟨⟨"US:904/note/id8a41ad4e-cef7-11f1-93b7-ecdb8f39b753/2", "951669d1ac360fc72ca1a0e8dc298a828d92d6bb8ab1106836cdbced0a5eb82a"⟩, "/us/pl/95/600/tVII/s701/u/3/B", d99⟩
def a934 : Amendment := ⟨⟨"US:907/note/id8a43f7ce-cef7-11f1-93b7-ecdb8f39b753/0", "1fcfb2c3ee60769bbc9d1635c008c2fb582a9584c375f9280a24f31689658c8e"⟩, "/us/pl/110/343/dB/tIV/s402/e", d27⟩
def a935 : Amendment := ⟨⟨"US:911/note/id8a466875-cef7-11f1-93b7-ecdb8f39b753/0", "5ff67710088e7cd0b0a4f132391b0fea3c092e9198c6348244d080a5794bdcd9"⟩, "/us/pl/115/123/dD/tII/s41116/b", d1⟩
def a936 : Amendment := ⟨⟨"US:911/note/id8a466879-cef7-11f1-93b7-ecdb8f39b753/0", "1d7aa7565e1624cdd20875d89b33c4453e1ee4e025a8bccdc0bf518381fbb079"⟩, "/us/pl/109/222/tV/s515/d", d4⟩
def a937 : Amendment := ⟨⟨"US:911/note/id8a46687a-cef7-11f1-93b7-ecdb8f39b753/0", "a2a85caea9fb8dfcb0a64d6b5599d4a0a382da679df1791cc3bcf645f62cd4e1"⟩, "/us/pl/105/34/tXI/s1172/b", d31⟩
def a938 : Amendment := ⟨⟨"US:911/note/id8a46687b-cef7-11f1-93b7-ecdb8f39b753/0", "1fe970567008005f93f03f2a7e55169d41c3cddf0142e42d1d2cc341a81d62fc"⟩, "/us/pl/99/514/tXII/s1233/c", d11⟩
def a939 : Amendment := ⟨⟨"US:911/note/id8a46687f-cef7-11f1-93b7-ecdb8f39b753/0", "52b0995cd79dc51aef9242c4999959fc8f3d578c49b2237a535ca6c470b70fa8"⟩, "/us/pl/96/595/s4/d", d14⟩
def a940 : Amendment := ⟨⟨"US:911/note/id8a466883-cef7-11f1-93b7-ecdb8f39b753/0", "bb8b03e000256196d093e6835ff4441bc15cf0d1e6c554d1a80b5cfa61bdb375"⟩, "/us/pl/95/615/s4/a", d51⟩
def d319 : Checked :=
  ⟨⟨.yearStart,.after,⟨1964,12,31⟩⟩,"taxable years beginning","after",19641231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a941 : Amendment := ⟨⟨"US:911/note/id8a466884-cef7-11f1-93b7-ecdb8f39b753/0", "7cd92174a35a1af693e637e5b1bc47e358a3f33d49dcd69e405f917d58f0e5e9"⟩, "/us/pl/88/272/tII/s237/b", d319⟩
def a942 : Amendment := ⟨⟨"US:952/note/id8a4b23cb-cef7-11f1-93b7-ecdb8f39b753/0", "2d1905600d29043cc497451457438cad48ce603f0de26c45847ce5569db8ee11"⟩, "/us/pl/105/34/tXI/s1112/c/2", d11⟩
def a943 : Amendment := ⟨⟨"US:953/note/id8a4d9563-cef7-11f1-93b7-ecdb8f39b753/0", "8e4da395360e4811416e3bc724cf265af73d6843e57c13df3f7c3749136ee963"⟩, "/us/pl/107/147/tVI/s614/c", d29⟩
def a944 : Amendment := ⟨⟨"US:953/note/id8a4d9564-cef7-11f1-93b7-ecdb8f39b753/0", "b154609fd64959eac1cd4d3c987a71cd5c3b35d2278a915096ad304f26cb3a74"⟩, "/us/pl/106/170/tV/s503/c", d48⟩
def a945 : Amendment := ⟨⟨"US:953/note/id8a4d9566-cef7-11f1-93b7-ecdb8f39b753/1", "eafa68c725fbc359c0628be67542efc93a3379a2fa63f1835a7b07f5685fca5b"⟩, "/us/pl/100/647/tVI/s6135/b", d16⟩
def a946 : Amendment := ⟨⟨"US:954/note/id8a525015-cef7-11f1-93b7-ecdb8f39b753/0", "02162fc3df6ed6f29bf8b2be8fcb7f19681f4f29e700d1ffa7d4566ec29a161e"⟩, "/us/pl/105/34/tX/s1051/c", d118⟩
def d320 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1969,10,9⟩⟩,"taxable years ending","after",19691009,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a947 : Amendment := ⟨⟨"US:954/note/id8a52501f-cef7-11f1-93b7-ecdb8f39b753/0", "4c160503f8be9f2691bc8c4770467a6dec033d960ca94002fc1944e6edbc769f"⟩, "/us/pl/91/172/tIX/s909/b", d320⟩
def d321 : Checked :=
  ⟨⟨.yearStart,.after,⟨1993,9,30⟩⟩,"taxable years beginning","after",19930930,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a948 : Amendment := ⟨⟨"US:960/note/id8a54c0e5-cef7-11f1-93b7-ecdb8f39b753/0", "958a5afd4696873d61ac40f7321970e0418e54fdda4f20785d4413271efd35e1"⟩, "/us/pl/103/66/tXIII/s13233/b/2", d321⟩
def a949 : Amendment := ⟨⟨"US:961/note/id8a54c0f7-cef7-11f1-93b7-ecdb8f39b753/0", "3e02dbd4e412fcf911b41d07e1100faf399598d8cb456215863388d397b6997b"⟩, "/us/pl/115/97/tI/s14102/b/2", d295⟩
def a950 : Amendment := ⟨⟨"US:986/note/id8a597c7c-cef7-11f1-93b7-ecdb8f39b753/0", "f2f1b7860bf377158a735eb461bfa2db48374cc41957dcb7e182c4b99ee5c4e5"⟩, "/us/pl/108/357/tIV/s408/c", d61⟩
def a951 : Amendment := ⟨⟨"US:988/note/id8a5becea-cef7-11f1-93b7-ecdb8f39b753/0", "8f48649c79a38bf9c8baa88dfe6e59bff135d417dd1025b2e45f7bc01031ea9e"⟩, "/us/pl/105/34/tXI/s1104/b", d31⟩
def a952 : Amendment := ⟨⟨"US:995/note/id8a5e3700-cef7-11f1-93b7-ecdb8f39b753/0", "ffdecacca0d0cc39c51593ae698951477989839c37e032bcb7cd03a615c05f68"⟩, "/us/pl/100/647/tX/s1012/bb/6/B", d16⟩
def d322 : Checked :=
  ⟨⟨.sale,.after,⟨2017,12,31⟩⟩,"sales","after",20171231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a953 : Amendment := ⟨⟨"US:1016/note/id8a63185f-cef7-11f1-93b7-ecdb8f39b753/0", "367fcc596b273bf2ea67ccb714ad8c5bbfb87450cf26acbb46195c38e8d9e979"⟩, "/us/pl/115/97/tI/s13313/c", d322⟩
def d323 : Checked :=
  ⟨⟨.sale,.after,⟨1997,8,5⟩⟩,"sales","after",19970805,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a954 : Amendment := ⟨⟨"US:1016/note/id8a656259-cef7-11f1-93b7-ecdb8f39b753/0", "db650acd7cf45fb4e1906644ed3448e25247258aaf9fb000ea97022a6532db8d"⟩, "/us/pl/105/34/tIII/s313/c", d323⟩
def d324 : Checked :=
  ⟨⟨.sale,.after,⟨1989,11,30⟩⟩,"sales","after",19891130,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a955 : Amendment := ⟨⟨"US:1016/note/id8a65625e-cef7-11f1-93b7-ecdb8f39b753/0", "a69eef88ae389c949e13060f95cd4ba57401c74f5897425cf4b113bd019e3fbd"⟩, "/us/pl/101/194/tV/s502/c", d324⟩
def d325 : Checked :=
  ⟨⟨.yearEnd,.from,⟨1977,4,20⟩⟩,"taxable years ending","on or after",19770420,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a956 : Amendment := ⟨⟨"US:1016/note/id8a656265-cef7-11f1-93b7-ecdb8f39b753/0", "1eae1e1e6820041db3cef8f6bbd6724e7b991e5dad6e21aa9828bcc0529c80a8"⟩, "/us/pl/95/618/tI/s101/c", d325⟩
def a957 : Amendment := ⟨⟨"US:1033/note/id8a67d365-cef7-11f1-93b7-ecdb8f39b753/0", "deff5296444cab70500e48a67c980d40cc39d5bc82d9e3fa3f59706c9cdb29ea"⟩, "/us/pl/94/455/tXXI/s2127/b", d297⟩
def d326 : Checked :=
  ⟨⟨.sale,.after,⟨2027,12,31⟩⟩,"sales","after",20271231,
   some false, some false, some false, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a958 : Amendment := ⟨⟨"US:1042/note/id8a6c8e42-cef7-11f1-93b7-ecdb8f39b753/0", "a5872bfc3724693d23df64026fdc9602eaf87f1bc14b8d9c35dfb79cc162bc25"⟩, "/us/pl/117/328/dT/tI/s114/c", d326⟩
def d327 : Checked :=
  ⟨⟨.sale,.after,⟨1997,12,31⟩⟩,"sales","after",19971231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a959 : Amendment := ⟨⟨"US:1042/note/id8a6c8e43-cef7-11f1-93b7-ecdb8f39b753/0", "a5b9f72f4d08aac56d418fc5ea46cc2239ddf34fd3a931f532284e3023e4688b"⟩, "/us/pl/105/34/tIX/s968/b", d327⟩
def d328 : Checked :=
  ⟨⟨.sale,.after,⟨1989,7,10⟩⟩,"sales","after",19890710,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a960 : Amendment := ⟨⟨"US:1042/note/id8a6c8e45-cef7-11f1-93b7-ecdb8f39b753/0", "eb3167933765a192938d9eeb92342d6f519e25480da4b8a001b5e91126d6639c"⟩, "/us/pl/101/239/tVII/s7303/b", d328⟩
def d329 : Checked :=
  ⟨⟨.sale,.after,⟨2006,12,20⟩⟩,"sales","after",20061220,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a961 : Amendment := ⟨⟨"US:1043/note/id8a6c8e65-cef7-11f1-93b7-ecdb8f39b753/0", "701d43ff54e54831b5dd89277a4db1c76e4ff3177cdbd9562ce239774378d169"⟩, "/us/pl/109/432/dA/tIV/s418/c", d329⟩
def a962 : Amendment := ⟨⟨"US:1043/note/id8a6c8e66-cef7-11f1-93b7-ecdb8f39b753/0", "b7555893f6635aaa6ea15685b646a93501bfa718e2a1a016780b06ec7b2e2eb6"⟩, "/us/pl/101/508/tXI/s11703/a/2", d324⟩
def a963 : Amendment := ⟨⟨"US:1061/note/id8a6eff7e-cef7-11f1-93b7-ecdb8f39b753/0", "68aae3ff274d4e9a3238f3d2f37bde23aee75607420ac5b74869259aa3665e74"⟩, "/us/pl/115/97/tI/s13309/c", d1⟩
def a964 : Amendment := ⟨⟨"US:1202/note/id8a73bafc-cef7-11f1-93b7-ecdb8f39b753/0", "79bc544eb139e99baaed03b03a4dcb34d413d04f202f6b8802cb74d80265c230"⟩, "/us/pl/119/21/tVII/s70431/b/4", d96⟩
def d330 : Checked :=
  ⟨⟨.stock,.after,⟨2025,7,4⟩⟩,"stock issued","after",20250704,
   some false, none, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a965 : Amendment := ⟨⟨"US:1202/note/id8a73bafc-cef7-11f1-93b7-ecdb8f39b753/1", "79bc544eb139e99baaed03b03a4dcb34d413d04f202f6b8802cb74d80265c230"⟩, "/us/pl/119/21/tVII/s70431/c/3", d330⟩
def a966 : Amendment := ⟨⟨"US:1211/note/id8a73bb19-cef7-11f1-93b7-ecdb8f39b753/0", "01f75f5ab7595b5dc5012cb8a78ad3c59c3f10bc41c266c0938e165991e487d9"⟩, "/us/pl/94/455/tXIV/s1401/c", d119⟩
def a967 : Amendment := ⟨⟨"US:1211/note/id8a73bb1a-cef7-11f1-93b7-ecdb8f39b753/0", "38446573a6cccf01cb082f9fcd6f16b5a1fa53bc192050e08f1748d588647139"⟩, "/us/pl/91/172/tV/s513/d", d218⟩
def a968 : Amendment := ⟨⟨"US:1212/note/id8a762b5f-cef7-11f1-93b7-ecdb8f39b753/0", "6353fcfb15c26f3dbf0c38cb731f371a522f21c0e19130ff1eda8bb7805e7635"⟩, "/us/pl/108/357/tIV/s413/c/20/B", d61⟩
def a969 : Amendment := ⟨⟨"US:1212/note/id8a762b69-cef7-11f1-93b7-ecdb8f39b753/1", "d1719da19618506a78a30406d18c849918f8cb602d38ac4c00b3dd5dc6c5cdbc"⟩, "/us/pl/88/272/tII/s230/c", d19⟩
def d331 : Checked :=
  ⟨⟨.yearStart,.after,⟨1957,12,31⟩⟩,"taxable years beginning","after",19571231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a970 : Amendment := ⟨⟨"US:1231/note/id8a787518-cef7-11f1-93b7-ecdb8f39b753/0", "7e78ee496f8fa7401e8c83f06c6c5a3b0d1572bc35c7bc3e3275bf5a5e02bd2f"⟩, "/us/pl/85/866/tI/s49/b", d331⟩
def a971 : Amendment := ⟨⟨"US:1248/note/id8a7fa0c4-cef7-11f1-93b7-ecdb8f39b753/0", "ac6c1a1ff15545366c5995cff58d1e5498d4fe91f611b3b71bd6cfc61c579ff1"⟩, "/us/pl/94/455/tX/s1022/b", d99⟩
def a972 : Amendment := ⟨⟨"US:1249/note/id8a7fa0d4-cef7-11f1-93b7-ecdb8f39b753/0", "81edba9c05ec85b8bb3bb0088c2ef8056396075476806d1bfd5887ea1c8b046a"⟩, "/us/pl/87/834/s16/c", d174⟩
def a973 : Amendment := ⟨⟨"US:1252/note/id8a821261-cef7-11f1-93b7-ecdb8f39b753/0", "922c8df800294e2da4cce8caff9764fee46142c84ce53c0ebef0864f9c50bc59"⟩, "/us/pl/91/172/tII/s214/c", d218⟩
def d332 : Checked :=
  ⟨⟨.yearStart,.after,⟨2010,7,21⟩⟩,"taxable years beginning","after",20100721,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a974 : Amendment := ⟨⟨"US:1256/note/id8a845c0f-cef7-11f1-93b7-ecdb8f39b753/0", "39cb8f2e37402384eba87e2a2900a99015cec6c70531398adfa258c4deb5af01"⟩, "/us/pl/111/203/tXVI/s1601/b", d332⟩
def a975 : Amendment := ⟨⟨"US:1256/note/id8a845c14-cef7-11f1-93b7-ecdb8f39b753/1", "f44dbfe251c9f39ac81f43182a44112c4c659453face1e80cb31edeca666f9ba"⟩, "/us/pl/98/369/dA/tI/s104/b", d12⟩
def a976 : Amendment := ⟨⟨"US:1272/note/id8a86cd35-cef7-11f1-93b7-ecdb8f39b753/0", "f75e9c01fb4d153375910e6e046691faf5a3e6070551a69000d76ab6578b9cde"⟩, "/us/pl/105/34/tX/s1004/b/1", d118⟩
def a977 : Amendment := ⟨⟨"US:1297/note/id8a90434d-cef7-11f1-93b7-ecdb8f39b753/0", "050ce6b3a1807f7067b746e970ec56c06234df22c3ee7f470f72900d3984cf4e"⟩, "/us/pl/115/97/tI/s14501/c", d1⟩
def a978 : Amendment := ⟨⟨"US:1301/note/id8a92b3c1-cef7-11f1-93b7-ecdb8f39b753/0", "6f5a53b5fa857739ffb009d592b71af6ee1dec3eebb315e1cd03d53197085637"⟩, "/us/pl/105/277/dJ/tII/s2011", d31⟩
def a979 : Amendment := ⟨⟨"US:1355/note/id8a952510-cef7-11f1-93b7-ecdb8f39b753/1", "1efec2543b6e89b192c891e78d18a6711b7dc8a83ff32c4540637e21902e85b9"⟩, "/us/pl/109/432/dA/tIV/s415/b", d105⟩
def a980 : Amendment := ⟨⟨"US:1355/note/id8a952510-cef7-11f1-93b7-ecdb8f39b753/2", "1efec2543b6e89b192c891e78d18a6711b7dc8a83ff32c4540637e21902e85b9"⟩, "/us/pl/109/222/tII/s205/b", d4⟩
def a981 : Amendment := ⟨⟨"US:1361/note/id8a976ecd-cef7-11f1-93b7-ecdb8f39b753/1", "f20b5a26a153e14539cc3f57317e35c3a12869977c085307f1a28a5c78af1896"⟩, "/us/pl/110/28/tVIII/s8233/b", d43⟩
def a982 : Amendment := ⟨⟨"US:1361/note/id8a976ecd-cef7-11f1-93b7-ecdb8f39b753/2", "f20b5a26a153e14539cc3f57317e35c3a12869977c085307f1a28a5c78af1896"⟩, "/us/pl/110/28/tVIII/s8234/b", d43⟩
def a983 : Amendment := ⟨⟨"US:1361/note/id8a976ecf-cef7-11f1-93b7-ecdb8f39b753/0", "9bfde7156f53862dde3c81903df3f975a3d722128c4b79cd47b24e2d2b32a075"⟩, "/us/pl/108/357/tII/s231/c/1", d61⟩
def a984 : Amendment := ⟨⟨"US:1361/note/id8a976ecf-cef7-11f1-93b7-ecdb8f39b753/1", "9bfde7156f53862dde3c81903df3f975a3d722128c4b79cd47b24e2d2b32a075"⟩, "/us/pl/108/357/tII/s232/b", d61⟩
def a985 : Amendment := ⟨⟨"US:1361/note/id8a976ecf-cef7-11f1-93b7-ecdb8f39b753/2", "9bfde7156f53862dde3c81903df3f975a3d722128c4b79cd47b24e2d2b32a075"⟩, "/us/pl/108/357/tII/s234/b", d61⟩
def d333 : Checked :=
  ⟨⟨.transfer,.after,⟨2004,12,31⟩⟩,"transfers made","after",20041231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a986 : Amendment := ⟨⟨"US:1361/note/id8a976ecf-cef7-11f1-93b7-ecdb8f39b753/3", "9bfde7156f53862dde3c81903df3f975a3d722128c4b79cd47b24e2d2b32a075"⟩, "/us/pl/108/357/tII/s236/b", d333⟩
def a987 : Amendment := ⟨⟨"US:1361/note/id8a976ecf-cef7-11f1-93b7-ecdb8f39b753/4", "9bfde7156f53862dde3c81903df3f975a3d722128c4b79cd47b24e2d2b32a075"⟩, "/us/pl/108/357/tII/s239/b", d61⟩
def a988 : Amendment := ⟨⟨"US:1361/note/id8a976ed6-cef7-11f1-93b7-ecdb8f39b753/0", "511b433619e618cbc93099693cd3a99f9122eff4febbd1a87cf9c2d67eb3db5e"⟩, "/us/pl/99/514/tXVIII/s1879/m/2", d13⟩
def a989 : Amendment := ⟨⟨"US:1362/note/id8a976f35-cef7-11f1-93b7-ecdb8f39b753/0", "1bebd7e342030ede1dd6fddf08d822e1e99e11d9ac8baca34a04eaf1002766f2"⟩, "/us/pl/110/28/tVIII/s8231/b", d3⟩
def a990 : Amendment := ⟨⟨"US:1362/note/id8a976f37-cef7-11f1-93b7-ecdb8f39b753/1", "5b3f2d84ef0a848f9749c4c3e3ac8b319ac5dad337a5acfb4310351065b4d6ea"⟩, "/us/pl/108/357/tII/s237/b", d61⟩
def a991 : Amendment := ⟨⟨"US:1367/note/id8a99e0b9-cef7-11f1-93b7-ecdb8f39b753/0", "705b2bf62be376dd5a448733f274a4295b6eb2a7c222daca92a1cdc8992d315f"⟩, "/us/pl/98/369/dA/tVII/s722/e/3/B", d13⟩
def a992 : Amendment := ⟨⟨"US:1374/note/id8a9c5158-cef7-11f1-93b7-ecdb8f39b753/0", "e37ac33eeea5b18d21aff6e60331958766531ec5577af9327185150f7e77bc7d"⟩, "/us/pl/114/113/dQ/tI/s127/b", d25⟩
def a993 : Amendment := ⟨⟨"US:1374/note/id8a9c5159-cef7-11f1-93b7-ecdb8f39b753/0", "f305556c4014ce8517e89303c1cdbd55149696c999dbccc94c300d4320d7aa3a"⟩, "/us/pl/113/295/dA/tI/s138/b", d57⟩
def a994 : Amendment := ⟨⟨"US:1374/note/id8a9c515a-cef7-11f1-93b7-ecdb8f39b753/0", "7f824f34759f9c6577376275a359d9a4ef39b138062550942d7027bb22d880ba"⟩, "/us/pl/112/240/tIII/s326/c", d21⟩
def a995 : Amendment := ⟨⟨"US:1374/note/id8a9c515b-cef7-11f1-93b7-ecdb8f39b753/0", "dcb77e2f642d35772de89e1c99af91ca22770f36908307312588c8c594ba75fb"⟩, "/us/pl/111/240/tII/s2014/b", d26⟩
def a996 : Amendment := ⟨⟨"US:1374/note/id8a9c515c-cef7-11f1-93b7-ecdb8f39b753/0", "a4bd3f0f8d1fd9d181fad3d50b353717241e81c86aa584059480467a5191e64d"⟩, "/us/pl/111/5/dB/tI/s1251/b", d27⟩
def a997 : Amendment := ⟨⟨"US:1391/note/id8aa10bc4-cef7-11f1-93b7-ecdb8f39b753/0", "9a237aaaffa487ef8f32d4007d1dbbd8254d0fac72155d2605ef965f3684611d"⟩, "/us/pl/116/260/dEE/tI/s118/e", d18⟩
def a998 : Amendment := ⟨⟨"US:1391/note/id8aa10bc5-cef7-11f1-93b7-ecdb8f39b753/0", "0328f5a3e75592e3665d4a81ebe8b321c1031211a5bd03f809b4d56e35d1002a"⟩, "/us/pl/116/94/dQ/tI/s118/c", d1⟩
def a999 : Amendment := ⟨⟨"US:1391/note/id8aa10bc6-cef7-11f1-93b7-ecdb8f39b753/0", "09a6492318746894664b8db9dfee6e93a36c2ec40dc3081f4b1154b3596756e5"⟩, "/us/pl/115/123/dD/tI/s40311/b", d86⟩
def a1000 : Amendment := ⟨⟨"US:1391/note/id8aa10bc7-cef7-11f1-93b7-ecdb8f39b753/0", "748a5a798608044ff3d82418cecdb775fb20358e7b5f65be680537c2e9f10059"⟩, "/us/pl/114/113/dQ/tI/s171/e/1", d25⟩
def a1001 : Amendment := ⟨⟨"US:1397A/note/id8aa35599-cef7-11f1-93b7-ecdb8f39b753/0", "748603e617957dafdd541110baace2429ee2c7a141318c9558e6ccac42ec0f71"⟩, "/us/pl/106/554/s1/a/7/tI/s114/c", d29⟩
def d334 : Checked :=
  ⟨⟨.payment,.after,⟨2007,12,31⟩⟩,"payments made","after",20071231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1002 : Amendment := ⟨⟨"US:1402/note/id8aacf28b-cef7-11f1-93b7-ecdb8f39b753/0", "8503121bec372c756b355ac7d791c9ad3edfc06a30418aabf82e896a44f38b20"⟩, "/us/pl/110/246/s4/a", d334⟩
def a1003 : Amendment := ⟨⟨"US:1402/note/id8aacf28b-cef7-11f1-93b7-ecdb8f39b753/1", "8503121bec372c756b355ac7d791c9ad3edfc06a30418aabf82e896a44f38b20"⟩, "/us/pl/110/246/s4/a", d28⟩
def a1004 : Amendment := ⟨⟨"US:1411/note/id8aaf63f0-cef7-11f1-93b7-ecdb8f39b753/0", "46f7e20f0a65d83a376a195a299deba264e43e347fab5c88d9a969bbaaccfa61"⟩, "/us/pl/111/152/tI/s1402/a/4", d2⟩
def a1005 : Amendment := ⟨⟨"US:1563/note/id8ab8d9d4-cef7-11f1-93b7-ecdb8f39b753/0", "142672fc0b3ea2c5591d3e51cb39f47b50bbe5e5f863baf442f9f4a1a10edab6"⟩, "/us/pl/108/357/tVIII/s900/c", d113⟩
def a1006 : Amendment := ⟨⟨"US:1563/note/id8ab8d9d5-cef7-11f1-93b7-ecdb8f39b753/0", "124ceb02bfbd709c7f69c1bd933e24c210465187ae9bf72b535dc367f3272420"⟩, "/us/pl/100/647/tI/s1018/s/3/B", d248⟩
def d335 : Checked :=
  ⟨⟨.deathGift,.after,⟨2017,12,31⟩⟩,"estates of decedents dying and gifts made","after",20171231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1007 : Amendment := ⟨⟨"US:2001/note/id8ab8da12-cef7-11f1-93b7-ecdb8f39b753/0", "cb8c2164b06a8fd5e347062b89073c5822f5096ed8cb35fae9b9154b3fde1174"⟩, "/us/pl/115/97/tI/s11061/c", d335⟩
def d336 : Checked :=
  ⟨⟨.death,.after,⟨1989,7,12⟩⟩,"estates of decedents dying","after",19890712,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1008 : Amendment := ⟨⟨"US:2002/note/id8abb4a28-cef7-11f1-93b7-ecdb8f39b753/0", "6c05f14e8b26aae6670bcaf7bedc92425ada1b41678f1ffa8f4a61409b7fba74"⟩, "/us/pl/101/239/tVII/s7304/b/3", d336⟩
def d337 : Checked :=
  ⟨⟨.deathGift,.after,⟨2025,12,31⟩⟩,"estates of decedents dying and gifts made","after",20251231,
   some false, some false, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1009 : Amendment := ⟨⟨"US:2010/note/id8abb4a4d-cef7-11f1-93b7-ecdb8f39b753/0", "ee468413353c013328fe6af7ad04b4c0335512f11372d82fab61d7a0b33b8686"⟩, "/us/pl/119/21/tVII/s70106/b", d337⟩
def d338 : Checked :=
  ⟨⟨.death,.after,⟨2000,12,31⟩⟩,"estates of decedents dying","after",20001231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1010 : Amendment := ⟨⟨"US:2031/note/id8abd94ea-cef7-11f1-93b7-ecdb8f39b753/0", "401ebd989fbad8defa07f02ac5fe199de6a53616c7ef68698d9beb8112e5dd3d"⟩, "/us/pl/107/16/tV/s551/c", d338⟩
def d339 : Checked :=
  ⟨⟨.transfer,.after,⟨1976,6,22⟩⟩,"transfers made","after",19760622,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1011 : Amendment := ⟨⟨"US:2036/note/id8ac00606-cef7-11f1-93b7-ecdb8f39b753/0", "d3390d8021d666680e5790d71c8402d3360cbecebd4263140495f6b653cd7083"⟩, "/us/pl/95/600/tVII/s702/i/3", d339⟩
def a1012 : Amendment := ⟨⟨"US:2036/note/id8ac00607-cef7-11f1-93b7-ecdb8f39b753/0", "0d7646cf21c66406a74e8af51118ea9cc4959c395e4e21576b82b18bb7d53938"⟩, "/us/pl/94/455/tXX/s2009/e/1", d339⟩
def d340 : Checked :=
  ⟨⟨.death,.after,⟨1986,10,22⟩⟩,"estates of decedents dying","after",19861022,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1013 : Amendment := ⟨⟨"US:2039/note/id8ac2762b-cef7-11f1-93b7-ecdb8f39b753/0", "cd93dbd7f953c1284e2528c1b98bf9da5dd2b979f3fac1c12d285dc1973d099f"⟩, "/us/pl/99/514/tXVIII/s1852/e/1/B", d340⟩
def d341 : Checked :=
  ⟨⟨.death,.after,⟨1984,7,18⟩⟩,"estates of decedents dying","after",19840718,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1014 : Amendment := ⟨⟨"US:2043/note/id8ac2767b-cef7-11f1-93b7-ecdb8f39b753/0", "4b68ff745e4e29e7ad84b17d04c9fe13794b7fabcec0b2c83174aa1e959f5e7c"⟩, "/us/pl/98/369/dA/tIV/s425/c/1", d341⟩
def d342 : Checked :=
  ⟨⟨.death,.after,⟨1976,12,31⟩⟩,"estates of decedents dying","after",19761231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1015 : Amendment := ⟨⟨"US:2051/note/id8ac276a4-cef7-11f1-93b7-ecdb8f39b753/0", "d50f8ee2027f74c1430a20f218b572ca04441e8068792d46aab6f2c40df23718"⟩, "/us/pl/95/600/tVII/s702/r/5", d342⟩
def a1016 : Amendment := ⟨⟨"US:2056/note/id8ac73170-cef7-11f1-93b7-ecdb8f39b753/0", "8ff6408ab3698e45b3ae8e7d336ef6a2a8193148fa314524fe032044c15a08b7"⟩, "/us/pl/105/34/tXIII/s1311/b", d304⟩
def a1017 : Amendment := ⟨⟨"US:2056A/note/id8ac9a2be-cef7-11f1-93b7-ecdb8f39b753/0", "fb8cdb590d6352ee556d22fd28807846627aa5220dfcc6a3d572b16cdf50a5cb"⟩, "/us/pl/105/34/tXIII/s1312/b", d304⟩
def a1018 : Amendment := ⟨⟨"US:2056A/note/id8ac9a2be-cef7-11f1-93b7-ecdb8f39b753/1", "fb8cdb590d6352ee556d22fd28807846627aa5220dfcc6a3d572b16cdf50a5cb"⟩, "/us/pl/105/34/tXIII/s1314/b", d304⟩
def d343 : Checked :=
  ⟨⟨.death,.after,⟨2009,12,31⟩⟩,"estates of decedents dying","after",20091231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1019 : Amendment := ⟨⟨"US:2105/note/id8ac9a336-cef7-11f1-93b7-ecdb8f39b753/0", "e3426515052510c817001dc29c9c5b91375ab68925aa381b7832227b4344d4ee"⟩, "/us/pl/111/312/tVII/s726/b", d343⟩
def a1020 : Amendment := ⟨⟨"US:2105/note/id8ac9a339-cef7-11f1-93b7-ecdb8f39b753/0", "54fa57e916dea0dd0ba27a88103b5f2e82b22c8661eec352b0e4daf81f985f12"⟩, "/us/pl/105/34/tXIII/s1304/b", d304⟩
def d344 : Checked :=
  ⟨⟨.death,.after,⟨2002,12,31⟩⟩,"estates of decedents dying","after",20021231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1021 : Amendment := ⟨⟨"US:2201/note/id8acbec97-cef7-11f1-93b7-ecdb8f39b753/0", "557681db5375a644751e04d1536e2becdd4c39fd5835441a4a51dd17ac622cff"⟩, "/us/pl/108/121/tI/s110/c/3", d344⟩
def d345 : Checked :=
  ⟨⟨.transfer,.after,⟨1974,5,7⟩⟩,"transfers made","after",19740507,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1022 : Amendment := ⟨⟨"US:2501/note/id8ace5d24-cef7-11f1-93b7-ecdb8f39b753/0", "ad3d208657df91f7db678ae1ffaf5af57b62afdef7108351f17cd89533c922d1"⟩, "/us/pl/93/625/s14/b", d345⟩
def d346 : Checked :=
  ⟨⟨.transfer,.after,⟨1976,12,31⟩⟩,"transfers made","after",19761231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1023 : Amendment := ⟨⟨"US:2503/note/id8ace5d65-cef7-11f1-93b7-ecdb8f39b753/0", "27a0e13ad68362a2486c35508e0f4108c1cf351ede4ea2af68b5801d969de23c"⟩, "/us/pl/95/600/tVII/s702/j/3/B", d346⟩
def d347 : Checked :=
  ⟨⟨.transfer,.after,⟨1985,12,31⟩⟩,"transfers made","after",19851231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1024 : Amendment := ⟨⟨"US:2523/note/id8ad31885-cef7-11f1-93b7-ecdb8f39b753/0", "78a0a106178e99971d26387578a534b219082e1f27994316ad20992619a56018"⟩, "/us/pl/99/514/tXVIII/s1879/n/2", d347⟩
def d348 : Checked :=
  ⟨⟨.remuneration,.after,⟨1983,12,31⟩⟩,"remuneration paid","after",19831231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1025 : Amendment := ⟨⟨"US:3101/note/id8ada4469-cef7-11f1-93b7-ecdb8f39b753/0", "96ccbcb4f46663ab89c2d9c42b26e4aea9de99b6c07db0efc734cd7e7e2c4cf6"⟩, "/us/pl/98/21/tI/s123/a/3", d348⟩
def d349 : Checked :=
  ⟨⟨.remuneration,.after,⟨1996,12,31⟩⟩,"remuneration paid","after",19961231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1026 : Amendment := ⟨⟨"US:3121/note/id8ae62b13-cef7-11f1-93b7-ecdb8f39b753/1", "7b5195392fd70af2f9ad043dc1cc9afd1f1903979e2d451ce66729227271e09c"⟩, "/us/pl/104/188/tI/s1458/c/2", d349⟩
def a1027 : Amendment := ⟨⟨"US:3121/note/id8ae62b1e-cef7-11f1-93b7-ecdb8f39b753/3", "e468b6f8d14f5430d292a4cad9c98d3bef63a3b168a6e893a5f8898787c017bd"⟩, "/us/pl/98/21/tIII/s323/c/1", d348⟩
def d350 : Checked :=
  ⟨⟨.remuneration,.after,⟨1982,12,31⟩⟩,"remuneration paid","after",19821231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1028 : Amendment := ⟨⟨"US:3121/note/id8ae62b1f-cef7-11f1-93b7-ecdb8f39b753/0", "70df9671a5389a1de60e45588046398a6b4fa35c0d81ee9dd8225c4e29231516"⟩, "/us/pl/97/248/tII/s278/c/1", d350⟩
def d351 : Checked :=
  ⟨⟨.remuneration,.after,⟨1989,12,31⟩⟩,"remuneration paid","after",19891231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1029 : Amendment := ⟨⟨"US:3231/note/id8af21251-cef7-11f1-93b7-ecdb8f39b753/2", "6023599480f25474a9da9d36f93069c3c42c6a4a096be2ea688d46d20431759b"⟩, "/us/pl/101/239/tX/s10207/c", d351⟩
def d352 : Checked :=
  ⟨⟨.remuneration,.after,⟨1984,12,31⟩⟩,"remuneration paid","after",19841231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1030 : Amendment := ⟨⟨"US:3231/note/id8af21254-cef7-11f1-93b7-ecdb8f39b753/0", "bd7e258023b01de40c47d52e7cceca3faae8b866d471df3d97d4f209abadc044"⟩, "/us/pl/98/612/s1/d/3", d352⟩
def d353 : Checked :=
  ⟨⟨.remuneration,.after,⟨1976,12,31⟩⟩,"remuneration paid","after",19761231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1031 : Amendment := ⟨⟨"US:3301/note/id8af48385-cef7-11f1-93b7-ecdb8f39b753/0", "5993eb9c7afa9ee90a3bfc5d86a1ed26dd6fcc83d3dba96710a003bc91ada136"⟩, "/us/pl/94/566/tII/s211/d/2", d353⟩
def a1032 : Amendment := ⟨⟨"US:3302/note/id8af483e3-cef7-11f1-93b7-ecdb8f39b753/0", "65268a7fbc30dc446d63c1ed43318221c9482bfeb41e612f28d0a9c79041a8f3"⟩, "/us/pl/97/248/tII/s272/b", d13⟩
def a1033 : Amendment := ⟨⟨"US:3302/note/id8af483e3-cef7-11f1-93b7-ecdb8f39b753/1", "65268a7fbc30dc446d63c1ed43318221c9482bfeb41e612f28d0a9c79041a8f3"⟩, "/us/pl/97/248/tII/s273/b", d13⟩
def a1034 : Amendment := ⟨⟨"US:3302/note/id8af483e4-cef7-11f1-93b7-ecdb8f39b753/0", "c5528b14408285664ff2c4576196c2566a7e7306c3a80b892b73c4c8ed9844cc"⟩, "/us/pl/97/35/tXXIV/s2406/b", d101⟩
def d354 : Checked :=
  ⟨⟨.payment,.after,⟨1996,12,31⟩⟩,"payments made","after",19961231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1035 : Amendment := ⟨⟨"US:3304/note/id8af93e5c-cef7-11f1-93b7-ecdb8f39b753/0", "a54e86cd99541e1363c80fdfb72d39f1f46946908e2dbd5ecc1fe5a9e47840b3"⟩, "/us/pl/103/465/tVII/s702/d", d354⟩
def d355 : Checked :=
  ⟨⟨.remuneration,.after,⟨1983,10,24⟩⟩,"remuneration paid","after",19831024,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1036 : Amendment := ⟨⟨"US:3306/note/id8b079654-cef7-11f1-93b7-ecdb8f39b753/0", "253bf405f99fe986e1a0d10bff618adb2515d73c0863fad46372ea686613cee5"⟩, "/us/pl/98/135/tII/s201/b", d355⟩
def d356 : Checked :=
  ⟨⟨.remuneration,.after,⟨1980,12,31⟩⟩,"remuneration paid","after",19801231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1037 : Amendment := ⟨⟨"US:3306/note/id8b079656-cef7-11f1-93b7-ecdb8f39b753/0", "3777f03ae183aa9677d8afd72f215876a5b6547490e8153e911133ed0d16e332"⟩, "/us/pl/99/272/tXIII/s13303/c/1", d356⟩
def d357 : Checked :=
  ⟨⟨.remuneration,.after,⟨1977,12,31⟩⟩,"remuneration paid","after",19771231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1038 : Amendment := ⟨⟨"US:3306/note/id8b07965b-cef7-11f1-93b7-ecdb8f39b753/4", "0b3ff5121dc21a23e98b7aa4035c3827abc178ed0d68e53c07874aa4f88d1549"⟩, "/us/pl/94/566/tII/s211/d/1", d357⟩
def d358 : Checked :=
  ⟨⟨.remuneration,.after,⟨1986,6,30⟩⟩,"remuneration paid","after",19860630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1039 : Amendment := ⟨⟨"US:3321/note/id8b0796c6-cef7-11f1-93b7-ecdb8f39b753/0", "58272b014227beb5374ddc8a74e6055e4c75e009b076b8db88c2abd2bd60779a"⟩, "/us/pl/98/76/tII/s231/d", d358⟩
def d359 : Checked :=
  ⟨⟨.remuneration,.after,⟨2008,12,31⟩⟩,"remuneration paid","after",20081231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1040 : Amendment := ⟨⟨"US:3401/note/id8b09e00e-cef7-11f1-93b7-ecdb8f39b753/0", "6396934ddaa7554b2830f2fb19311f5577b2b1664b35721c683ddeacb42724d7"⟩, "/us/pl/110/245/tI/s105/a/2", d359⟩
def a1041 : Amendment := ⟨⟨"US:3401/note/id8b09e014-cef7-11f1-93b7-ecdb8f39b753/0", "3c588654612f742361aad16dc2f4fca025baf748fd331d31efe1589654229f2c"⟩, "/us/pl/101/239/tVII/s7631/c", d351⟩
def a1042 : Amendment := ⟨⟨"US:3402/note/id8b0ec1ca-cef7-11f1-93b7-ecdb8f39b753/0", "9d6d786dd8ffd5939d4c779ba240c3ac9119519443fd6814c5068d3b7dbb49fd"⟩, "/us/pl/112/56/tI/s102/b", d94⟩
def a1043 : Amendment := ⟨⟨"US:3402/note/id8b0ec1cb-cef7-11f1-93b7-ecdb8f39b753/0", "ea54004678fbc5e4223e1861af0526f4a4dbbc930db18bc5886a93f3c2fd4724"⟩, "/us/pl/111/5/dB/tI/s1511", d94⟩
def d360 : Checked :=
  ⟨⟨.payment,.after,⟨1994,12,31⟩⟩,"payments made","after",19941231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1044 : Amendment := ⟨⟨"US:3402/note/id8b0ec1cd-cef7-11f1-93b7-ecdb8f39b753/0", "b417988e48e8415fce63e125381dd9b8a86dc5d3f7f1ac8ad3a0bacf7a830636"⟩, "/us/pl/103/465/tVII/s701/b", d360⟩
def d361 : Checked :=
  ⟨⟨.payment,.after,⟨1983,12,31⟩⟩,"payments made","after",19831231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1045 : Amendment := ⟨⟨"US:3402/note/id8b0ec1d4-cef7-11f1-93b7-ecdb8f39b753/0", "9ffa3f3621caffcfee12ce6c13c19e31961d0fb800818683ab4e399d102cfbca"⟩, "/us/pl/97/248/tIII/s317/b", d361⟩
def d362 : Checked :=
  ⟨⟨.remuneration,.after,⟨1978,12,31⟩⟩,"remuneration paid","after",19781231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1046 : Amendment := ⟨⟨"US:3402/note/id8b0ec1d7-cef7-11f1-93b7-ecdb8f39b753/0", "a4b2edc95bf8ea97271137d884bedd425ec248cbb3c8aebe74f5abcc230ecbf2"⟩, "/us/pl/95/600/tI/s101/f/2", d362⟩
def d363 : Checked :=
  ⟨⟨.distribution,.after,⟨1988,11,10⟩⟩,"distributions made","after",19881110,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1047 : Amendment := ⟨⟨"US:3405/note/id8b0ec245-cef7-11f1-93b7-ecdb8f39b753/0", "261362c8e0021b7747f1faa82d71135ba45bb39fead154675b2680e8c9f35bea"⟩, "/us/pl/100/647/tI/s1012/bb/2/D", d363⟩
def d364 : Checked :=
  ⟨⟨.remuneration,.after,⟨2015,12,31⟩⟩,"remuneration paid","after",20151231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1048 : Amendment := ⟨⟨"US:3512/note/id8b137ca6-cef7-11f1-93b7-ecdb8f39b753/0", "321896c49737c59c20f6967aa1c9e6765ab408750440e7059fe29881d1ad4c9f"⟩, "/us/pl/114/113/dQ/tIII/s346/c", d364⟩
def d365 : Checked :=
  ⟨⟨.sale,.after,⟨2005,9,30⟩⟩,"sales","after",20050930,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1049 : Amendment := ⟨⟨"US:4051/note/id8b1aa8bc-cef7-11f1-93b7-ecdb8f39b753/0", "b2ed0134fa1aa2c71dd1ee81ea5842c3d7a9cda4d3d84d188ec9808f44bc9368"⟩, "/us/pl/109/59/tXI/s11112/b", d365⟩
def d366 : Checked :=
  ⟨⟨.sale,.after,⟨1978,12,31⟩⟩,"sales","after",19781231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1050 : Amendment := ⟨⟨"US:4081/note/id8b1f63da-cef7-11f1-93b7-ecdb8f39b753/0", "d68c8610957c0560122344f7bf0a0edd32f35a35aac5952873872e5d1a59f9de"⟩, "/us/pl/96/223/tII/s232/a/3", d366⟩
def a1051 : Amendment := ⟨⟨"US:4082/note/id8b21d50d-cef7-11f1-93b7-ecdb8f39b753/0", "b5216ecb5a8183610a289e1eccc3fb4ef90665f9e9cd9f1cd3d34378b117995c"⟩, "/us/pl/108/357/tVIII/s851/d/4", d113⟩
def d367 : Checked :=
  ⟨⟨.sale,.after,⟨2005,12,31⟩⟩,"sales","after",20051231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1052 : Amendment := ⟨⟨"US:4101/note/id8b21d572-cef7-11f1-93b7-ecdb8f39b753/0", "22061147b6c434aeebae80478d96f143244427660ee7ccb8178a05c4e6a2b726"⟩, "/us/pl/109/59/tXI/s11163/e", d367⟩
def d368 : Checked :=
  ⟨⟨.sale,.after,⟨2020,12,31⟩⟩,"sales","after",20201231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1053 : Amendment := ⟨⟨"US:4121/note/id8b21d5c6-cef7-11f1-93b7-ecdb8f39b753/0", "b099af84b309f815657d9ae52b226109de51dae6d6481caae879ec71a40630ef"⟩, "/us/pl/116/260/dEE/tI/s149/b", d368⟩
def d369 : Checked :=
  ⟨⟨.sale,.after,⟨1986,3,31⟩⟩,"sales","after",19860331,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1054 : Amendment := ⟨⟨"US:4121/note/id8b21d5c8-cef7-11f1-93b7-ecdb8f39b753/1", "8032fbd693d389638dc7b99c63f15841b374fe0ca7a6f454bcb601c59d46f6d9"⟩, "/us/pl/99/272/tXIII/s13203/d", d369⟩
def d370 : Checked :=
  ⟨⟨.sale,.after,⟨1981,12,31⟩⟩,"sales","after",19811231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1055 : Amendment := ⟨⟨"US:4121/note/id8b21d5c9-cef7-11f1-93b7-ecdb8f39b753/0", "66ffd81adc59f35c62ef9cc9acd21a8d4923d301f67dee26754ead9ca4e4ec52"⟩, "/us/pl/97/119/tI/s102/b", d370⟩
def d371 : Checked :=
  ⟨⟨.sale,.after,⟨2019,12,31⟩⟩,"sales","after",20191231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1056 : Amendment := ⟨⟨"US:4221/note/id8b29003b-cef7-11f1-93b7-ecdb8f39b753/0", "095d709af1bd620963afc3bc76fea80b615b33f5af3d31abe0797495c8f770fc"⟩, "/us/pl/116/94/dN/tI/s501/d", d371⟩
def d372 : Checked :=
  ⟨⟨.sale,.after,⟨2012,12,31⟩⟩,"sales","after",20121231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1057 : Amendment := ⟨⟨"US:4221/note/id8b290040-cef7-11f1-93b7-ecdb8f39b753/0", "696c93c52343271a02285be2631eda6ac4ced5912048e913e15999e30586bd4c"⟩, "/us/pl/111/152/tI/s1405/c", d372⟩
def d373 : Checked :=
  ⟨⟨.transfer,.after,⟨2025,12,31⟩⟩,"transfers made","after",20251231,
   some false, some false, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1058 : Amendment := ⟨⟨"US:4475/note/id8b34e7ba-cef7-11f1-93b7-ecdb8f39b753/0", "a82fb766fd902fd09e3ee3fd998149ecc2eee46359b94d1b94494d78c33d63d2"⟩, "/us/pl/119/21/tVII/s70604/c", d373⟩
def d374 : Checked :=
  ⟨⟨.yearStart,.after,⟨1992,10,24⟩⟩,"taxable years beginning","after",19921024,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1059 : Amendment := ⟨⟨"US:4612/note/id8b37320e-cef7-11f1-93b7-ecdb8f39b753/0", "28e546ab3cff77718ba9fb136548f5544a3757dcbf14f40bb4ca2c920ce9ad72"⟩, "/us/pl/102/486/tXIX/s1922/b", d374⟩
def d375 : Checked :=
  ⟨⟨.yearStart,.after,⟨1987,12,22⟩⟩,"taxable years beginning","after",19871222,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1060 : Amendment := ⟨⟨"US:4912/note/id8b3c13c5-cef7-11f1-93b7-ecdb8f39b753/0", "a9e3a438aeab97ff657527ccf1a34934f109b08c9048b882c49a140ee2770ea8"⟩, "/us/pl/100/203/tX/s10714/e", d375⟩
def d376 : Checked :=
  ⟨⟨.yearStart,.after,⟨2019,12,20⟩⟩,"taxable years beginning","after",20191220,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1061 : Amendment := ⟨⟨"US:4940/note/id8b3e5cee-cef7-11f1-93b7-ecdb8f39b753/0", "87622324da8c796c6f62a5a61a897ff2fafa03f2124f2fa6b37fb66336c86a1c"⟩, "/us/pl/116/94/dQ/tII/s206/c", d376⟩
def a1062 : Amendment := ⟨⟨"US:4940/note/id8b3e5cf2-cef7-11f1-93b7-ecdb8f39b753/0", "ec1188e8b55c7457b401bb643f69e2025f530ad8eae7fd2539282a91643fc4dc"⟩, "/us/pl/98/369/dA/tIII/s302/c/1", d12⟩
def a1063 : Amendment := ⟨⟨"US:4940/note/id8b3e5cf2-cef7-11f1-93b7-ecdb8f39b753/1", "ec1188e8b55c7457b401bb643f69e2025f530ad8eae7fd2539282a91643fc4dc"⟩, "/us/pl/98/369/dA/tIII/s303/b", d12⟩
def a1064 : Amendment := ⟨⟨"US:4941/note/id8b3e5d2e-cef7-11f1-93b7-ecdb8f39b753/0", "efdeb7a8db6bfeee3dc1559e3ef50b3f8ab616cdcd6f0f61f052e532cd684a83"⟩, "/us/pl/109/280/tXII/s1212/f", d290⟩
def a1065 : Amendment := ⟨⟨"US:4942/note/id8b40cea4-cef7-11f1-93b7-ecdb8f39b753/0", "17e6218f4e0939f0ea40d6e99c9e4a62e2eb2426527b981aaaf5ba14920263be"⟩, "/us/pl/98/369/dA/tIII/s304/c", d12⟩
def a1066 : Amendment := ⟨⟨"US:4942/note/id8b40cea6-cef7-11f1-93b7-ecdb8f39b753/0", "863c2ea5dda11d0cd9bff57713faa48ff8bde490566cd2649cca6f430b277bbf"⟩, "/us/pl/97/34/tVIII/s823/b", d17⟩
def a1067 : Amendment := ⟨⟨"US:4942/note/id8b40cea8-cef7-11f1-93b7-ecdb8f39b753/0", "e5ffabe5817af48084e13b6d79b7d077b7b300087949bdd900314ca56e94ee50"⟩, "/us/pl/95/600/tV/s522/b", d218⟩
def a1068 : Amendment := ⟨⟨"US:4942/note/id8b40cea9-cef7-11f1-93b7-ecdb8f39b753/0", "96c8b0fb5913ab7627f355e97d077bacf3529a585abf88261dcf954a5da3f7c4"⟩, "/us/pl/94/455/tXIII/s1302/c", d285⟩
def a1069 : Amendment := ⟨⟨"US:4942/note/id8b40cea9-cef7-11f1-93b7-ecdb8f39b753/2", "96c8b0fb5913ab7627f355e97d077bacf3529a585abf88261dcf954a5da3f7c4"⟩, "/us/pl/94/455/tXIII/s1310/b", d302⟩
def a1070 : Amendment := ⟨⟨"US:4943/note/id8b433f29-cef7-11f1-93b7-ecdb8f39b753/0", "06e9c83de65b92e7b8d2792a0e76c8e240ef2ac66ab49c4720bda0fc8802e44e"⟩, "/us/pl/115/123/dD/tII/s41110/b", d1⟩
def a1071 : Amendment := ⟨⟨"US:4943/note/id8b433f2a-cef7-11f1-93b7-ecdb8f39b753/0", "93e04ef7d753e70f6f5adf106214e3f4a1899786561dfa345259016ffc7e139d"⟩, "/us/pl/109/280/tXII/s1233/b", d290⟩
def a1072 : Amendment := ⟨⟨"US:4943/note/id8b433f2a-cef7-11f1-93b7-ecdb8f39b753/1", "93e04ef7d753e70f6f5adf106214e3f4a1899786561dfa345259016ffc7e139d"⟩, "/us/pl/109/280/tXII/s1243/b", d290⟩
def a1073 : Amendment := ⟨⟨"US:4955/note/id8b45893e-cef7-11f1-93b7-ecdb8f39b753/0", "26d8d43cec251fcb9e5f9620de12ae4910b12633449d5ddfe787ba9c892bece1"⟩, "/us/pl/100/203/tX/s10712/d", d375⟩
def a1074 : Amendment := ⟨⟨"US:4960/note/id8b4589c0-cef7-11f1-93b7-ecdb8f39b753/0", "edac71de4501c8edb92462ce9a7393f3892280cdb82d51b246df52d7e303a6e5"⟩, "/us/pl/119/21/tVII/s70416/b", d0⟩
def a1075 : Amendment := ⟨⟨"US:4960/note/id8b4589c1-cef7-11f1-93b7-ecdb8f39b753/0", "a41cbe9150313059719fc9f7ee4ae8b2b209a9689b486115cd6c9b9a6fde8d3e"⟩, "/us/pl/115/97/tI/s13602/c", d1⟩
def a1076 : Amendment := ⟨⟨"US:4963/note/id8b47f9fd-cef7-11f1-93b7-ecdb8f39b753/0", "f5397b726eff50e066e650e77c2236834e19a8dc31843689641856f7cf43189a"⟩, "/us/pl/109/280/tXII/s1231/c", d290⟩
def a1077 : Amendment := ⟨⟨"US:4968/note/id8b47faa6-cef7-11f1-93b7-ecdb8f39b753/0", "2124442459bbb17d1ad8ae7c41ef4f4b0fd43752f4c1bdf46061924ef12335c2"⟩, "/us/pl/119/21/tVII/s70415/c", d0⟩
def a1078 : Amendment := ⟨⟨"US:4968/note/id8b47faa7-cef7-11f1-93b7-ecdb8f39b753/0", "ccb9476163e4933402b50d75d7696ac169a0c9316c97874b014b12318506e9e9"⟩, "/us/pl/115/123/dD/tII/s41109/b", d1⟩
def a1079 : Amendment := ⟨⟨"US:4968/note/id8b47faa8-cef7-11f1-93b7-ecdb8f39b753/0", "691d2b0fe0c384e88eb0f9856fe85e026a00e4cc92770fb3ebf38b0c638eb113"⟩, "/us/pl/115/97/tI/s13701/c", d1⟩
def a1080 : Amendment := ⟨⟨"US:4972/note/id8b4a441e-cef7-11f1-93b7-ecdb8f39b753/0", "68555b0a3562e23a348a5e724d234171954f723146157eb285890efd560d8a86"⟩, "/us/pl/107/16/tVI/s637/d", d29⟩
def a1081 : Amendment := ⟨⟨"US:4972/note/id8b4a441f-cef7-11f1-93b7-ecdb8f39b753/0", "4e76e3d084c06211c4fe008e64d47fba75cb6e4178e5a55b615b7c1455fe84e4"⟩, "/us/pl/105/34/tXV/s1507/b", d31⟩
def a1082 : Amendment := ⟨⟨"US:4974/note/id8b4cb590-cef7-11f1-93b7-ecdb8f39b753/0", "aa3ba17c9eceb13f1048ada03cb1eaf15b1437600dee82f1893085f0bbd50bc2"⟩, "/us/pl/117/328/dT/tIII/s302/c", d58⟩
def a1083 : Amendment := ⟨⟨"US:4974/note/id8b4cb592-cef7-11f1-93b7-ecdb8f39b753/0", "6e3d16bbc81edc089fa0a0b9d6ca192b6db4a52f7217726da1042b8cc1b9cefd"⟩, "/us/pl/95/600/tI/s157/i/2", d99⟩
def a1084 : Amendment := ⟨⟨"US:4978/note/id8b53e119-cef7-11f1-93b7-ecdb8f39b753/0", "f167c2814e6b9a06adc9b3869769930da509b7146fd75092e9c5dcd3dda8e8ec"⟩, "/us/pl/98/369/dA/tV/s545/c", d258⟩
def d377 : Checked :=
  ⟨⟨.plan,.after,⟨1989,12,31⟩⟩,"plan years beginning","after",19891231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1085 : Amendment := ⟨⟨"US:4980B/note/id8b565261-cef7-11f1-93b7-ecdb8f39b753/1", "38d0f32cf4691894fe87788a5ba1e2ca738582b27e6ad4d39fe68297cc5504b9"⟩, "/us/pl/104/188/tI/s1704/g/2", d377⟩
def a1086 : Amendment := ⟨⟨"US:4980B/note/id8b565264-cef7-11f1-93b7-ecdb8f39b753/1", "6b4073b4cf7c0e00bc623af5fdc6d6b86770db9f23c4ef0696a4536181a0ee50"⟩, "/us/pl/101/239/tVII/s7862/c/2/C", d377⟩
def a1087 : Amendment := ⟨⟨"US:4980B/note/id8b565264-cef7-11f1-93b7-ecdb8f39b753/2", "6b4073b4cf7c0e00bc623af5fdc6d6b86770db9f23c4ef0696a4536181a0ee50"⟩, "/us/pl/101/239/tVII/s7862/c/4/C", d377⟩
def a1088 : Amendment := ⟨⟨"US:4980B/note/id8b565264-cef7-11f1-93b7-ecdb8f39b753/3", "6b4073b4cf7c0e00bc623af5fdc6d6b86770db9f23c4ef0696a4536181a0ee50"⟩, "/us/pl/101/239/tVII/s7862/c/5/C", d377⟩
def a1089 : Amendment := ⟨⟨"US:4980F/note/id8b589cfa-cef7-11f1-93b7-ecdb8f39b753/0", "97812b14035bf779e209c4dc46bfc2b286f5010e9983b5815870ae3f1d45703b"⟩, "/us/pl/109/280/tV/s502/d", d263⟩
def a1090 : Amendment := ⟨⟨"US:4980G/note/id8b589d07-cef7-11f1-93b7-ecdb8f39b753/0", "f71eb135c33668b953c3ec1dfa562e7ebe62f9de18cba6b842563579519d38b7"⟩, "/us/pl/109/432/dA/tIII/s306/b", d43⟩
def a1091 : Amendment := ⟨⟨"US:5000A/note/id8b5d5782-cef7-11f1-93b7-ecdb8f39b753/0", "c332cb993790fdc5184edacb2db223549de152676ea0611606439e141a684809"⟩, "/us/pl/115/271/tIV/s4003/b", d175⟩
def a1092 : Amendment := ⟨⟨"US:5000A/note/id8b5d5785-cef7-11f1-93b7-ecdb8f39b753/0", "90a4543a44e50bf3ea9014782dfce90b69c5c8c3c7ef1c25e6e9936933765750"⟩, "/us/pl/111/148/tI/s1501/d", d56⟩
def d378 : Checked :=
  ⟨⟨.sale,.after,⟨2022,8,16⟩⟩,"sales","after",20220816,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1093 : Amendment := ⟨⟨"US:5000D/note/id8b5d57dd-cef7-11f1-93b7-ecdb8f39b753/0", "fa650a2935f54d72686e081659e403ef3bb5cc7bc23048c5e9bd46234a421302"⟩, "/us/pl/117/169/tI/s11003/d", d378⟩
def d379 : Checked :=
  ⟨⟨.payment,.after,⟨1978,12,31⟩⟩,"payments made","after",19781231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1094 : Amendment := ⟨⟨"US:6001/note/id8b885f39-cef7-11f1-93b7-ecdb8f39b753/0", "9de910e6ac5cfb022c5dca346ba82625f415c61df6cc71c63d17d2e82ef726db"⟩, "/us/pl/95/600/tV/s501/c", d379⟩
def a1095 : Amendment := ⟨⟨"US:6011/note/id8b885f70-cef7-11f1-93b7-ecdb8f39b753/0", "8a57fab78c0a20eaad89f19e4ca828fd1019b3450bf55ad2d83a0d03f884d87f"⟩, "/us/pl/119/21/tVII/s70421/d/5", d96⟩
def a1096 : Amendment := ⟨⟨"US:6012/note/id8b8aa8b5-cef7-11f1-93b7-ecdb8f39b753/0", "1e421716cfeb9a4b3d7ff38183072e320c87828131113c28e7be0b061d9144e2"⟩, "/us/pl/99/514/tXV/s1525/b", d11⟩
def d380 : Checked :=
  ⟨⟨.yearStart,.after,⟨1996,7,30⟩⟩,"taxable years beginning","after",19960730,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1097 : Amendment := ⟨⟨"US:6013/note/id8b8d1911-cef7-11f1-93b7-ecdb8f39b753/0", "122c25800170e4836fb3fe798031a1c9dc50d1a547273cb57e38f44972ed116c"⟩, "/us/pl/104/168/tIV/s402/b", d380⟩
def a1098 : Amendment := ⟨⟨"US:6013/note/id8b8d1917-cef7-11f1-93b7-ecdb8f39b753/1", "5b3881da65ce2af9f6c95e13e71fbe13484cebe1296b50a7bebf9ed301992b75"⟩, "/us/pl/95/600/tVII/s701/u/16/B", d99⟩
def a1099 : Amendment := ⟨⟨"US:6013/note/id8b8d1919-cef7-11f1-93b7-ecdb8f39b753/0", "75f4ad4016afab851f5ac68a1abd2d2b820baf8fb95975981b6b74cf7208d9db"⟩, "/us/pl/93/597/s3/c", d306⟩
def a1100 : Amendment := ⟨⟨"US:6014/note/id8b8d192c-cef7-11f1-93b7-ecdb8f39b753/0", "02b0788e97b1a055c3262b595a917b7736adc8cbdd2b59a3082eb5d373632f55"⟩, "/us/pl/91/172/tIX/s942/b", d218⟩
def a1101 : Amendment := ⟨⟨"US:6031/note/id8b8f8aff-cef7-11f1-93b7-ecdb8f39b753/0", "103efbc943537d3fdcc34d3b53f9a53ff9a191f2a3f170f27221baad66765c99"⟩, "/us/pl/105/34/tXI/s1141/c", d118⟩
def a1102 : Amendment := ⟨⟨"US:6031/note/id8b8f8b00-cef7-11f1-93b7-ecdb8f39b753/0", "3367e35ca6515a4cab16732195aab385cb00c67314b49490d366343753f16c15"⟩, "/us/pl/100/647/tV/s5074/b", d10⟩
def a1103 : Amendment := ⟨⟨"US:6033/note/id8b91d490-cef7-11f1-93b7-ecdb8f39b753/0", "d1613f7305a14be61637d70ac1755b354edc7ba8e159a7e3f9ef865cf338e03d"⟩, "/us/pl/96/603/s1/f", d101⟩
def a1104 : Amendment := ⟨⟨"US:6034A/note/id8b91d4cd-cef7-11f1-93b7-ecdb8f39b753/0", "3bf6af63793671b14fe656f2dbb24413df7f52310680fdc576b7a4a4dcb209e5"⟩, "/us/pl/98/369/dA/tVII/s714/q/5", d12⟩
def a1105 : Amendment := ⟨⟨"US:6038A/note/id8b94457f-cef7-11f1-93b7-ecdb8f39b753/0", "c53800224a47216c27863faec43a5c14a2b2d2d058374db0db4f82f08d6cdb35"⟩, "/us/pl/101/239/tVII/s7403/e", d318⟩
def a1106 : Amendment := ⟨⟨"US:6038A/note/id8b944580-cef7-11f1-93b7-ecdb8f39b753/0", "f0f098c2a8f45e1f0d4f6811fccd97cf383c7e9a40d5a937b8b738fbd91aa117"⟩, "/us/pl/99/514/tXII/s1245/c", d11⟩
def a1107 : Amendment := ⟨⟨"US:6038A/note/id8b944583-cef7-11f1-93b7-ecdb8f39b753/0", "0711ffcc281807bb7f10e1feb9f3f1c50733c42df8cb889c794f2dab59dcd53e"⟩, "/us/pl/97/248/tIII/s339/c", d13⟩
def d381 : Checked :=
  ⟨⟨.transfer,.after,⟨1997,8,5⟩⟩,"transfers made","after",19970805,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1108 : Amendment := ⟨⟨"US:6038B/note/id8b968f8b-cef7-11f1-93b7-ecdb8f39b753/0", "3c8a32cced79320062181f2221935c99a4a24ecb32b8c04a469a13ee97d19d5a"⟩, "/us/pl/105/34/tXI/s1144/d/1", d381⟩
def d382 : Checked :=
  ⟨⟨.yearStart,.after,⟨2010,3,18⟩⟩,"taxable years beginning","after",20100318,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1109 : Amendment := ⟨⟨"US:6038D/note/id8b968fc3-cef7-11f1-93b7-ecdb8f39b753/0", "27194ac2c012af8d8c0522423fcc20ad141de3690bfd43e8fcb871f8bc48ba56"⟩, "/us/pl/111/147/tV/s511/c", d382⟩
def a1110 : Amendment := ⟨⟨"US:6039H/note/id8b99007e-cef7-11f1-93b7-ecdb8f39b753/0", "2e70f8cc451c94c38d2ff61337bc9fde9f534530b6e29d684d251b6e58708def"⟩, "/us/pl/115/97/tI/s13821/c/3", d86⟩
def a1111 : Amendment := ⟨⟨"US:6041/note/id8b990102-cef7-11f1-93b7-ecdb8f39b753/0", "c1f7a4f8ced61058a7198361a0df06e22a881690cb5c1dff2179a541a294fda5"⟩, "/us/pl/112/9/s2/c", d94⟩
def d383 : Checked :=
  ⟨⟨.payment,.after,⟨2010,12,31⟩⟩,"payments made","after",20101231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1112 : Amendment := ⟨⟨"US:6041/note/id8b990102-cef7-11f1-93b7-ecdb8f39b753/1", "c1f7a4f8ced61058a7198361a0df06e22a881690cb5c1dff2179a541a294fda5"⟩, "/us/pl/112/9/s3/b", d383⟩
def a1113 : Amendment := ⟨⟨"US:6041/note/id8b990103-cef7-11f1-93b7-ecdb8f39b753/0", "8939defa411a6d325740913afa07b34b41fbf47300697db4349334f89cd97ced"⟩, "/us/pl/111/240/tII/s2101/b", d383⟩
def a1114 : Amendment := ⟨⟨"US:6041/note/id8b990103-cef7-11f1-93b7-ecdb8f39b753/1", "8939defa411a6d325740913afa07b34b41fbf47300697db4349334f89cd97ced"⟩, "/us/pl/111/148/tIX/s9006/c", d94⟩
def d384 : Checked :=
  ⟨⟨.payment,.after,⟨2002,12,31⟩⟩,"payments made","after",20021231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1115 : Amendment := ⟨⟨"US:6041/note/id8b990105-cef7-11f1-93b7-ecdb8f39b753/0", "7589e83f33ec301a80eddfa0a9a65f02374c302ec8ff29245e84b319264f0fd7"⟩, "/us/pl/108/173/tXII/s1203/b", d384⟩
def d385 : Checked :=
  ⟨⟨.transaction,.after,⟨1990,3,31⟩⟩,"transactions","after",19900331,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1116 : Amendment := ⟨⟨"US:6043/note/id8b9b716b-cef7-11f1-93b7-ecdb8f39b753/0", "e89c5ab4faffc2eadefcb44f924b6c1cd3344a46dc4cd58c5b78038d6a3d2b2e"⟩, "/us/pl/101/239/tVII/s7208/b/4", d385⟩
def d386 : Checked :=
  ⟨⟨.payment,.after,⟨1997,12,31⟩⟩,"payments made","after",19971231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1117 : Amendment := ⟨⟨"US:6045/note/id8b9dbae5-cef7-11f1-93b7-ecdb8f39b753/0", "7b471a05aa9e5177e69d2a64dfed94a9a75b550ee24ed912e42869f3ae4487f1"⟩, "/us/pl/105/34/tX/s1021/c", d386⟩
def d387 : Checked :=
  ⟨⟨.transaction,.after,⟨1992,12,31⟩⟩,"transactions","after",19921231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1118 : Amendment := ⟨⟨"US:6045/note/id8b9dbae7-cef7-11f1-93b7-ecdb8f39b753/0", "5f7f6c57f179d81218d50978e7782848b33641cf570f43fd074c29a331a121cd"⟩, "/us/pl/102/486/tXIX/s1939/b", d387⟩
def a1119 : Amendment := ⟨⟨"US:6048/note/id8ba02c9a-cef7-11f1-93b7-ecdb8f39b753/0", "0b1ea1f0ac0c2fd53198652f2a0c3a292b34003068ae113090eb61a2afa131b7"⟩, "/us/pl/111/147/tV/s534/b", d382⟩
def a1120 : Amendment := ⟨⟨"US:6050R/note/id8ba4e794-cef7-11f1-93b7-ecdb8f39b753/0", "879d1314c66667bb09c70b9958ce1d5e760c36ea0e4f78df1ccc5fc2e1a2a241"⟩, "/us/pl/104/188/tI/s1116/b/3", d386⟩
def a1121 : Amendment := ⟨⟨"US:6051/note/id8ba758d2-cef7-11f1-93b7-ecdb8f39b753/0", "fdfb72ed54767f1582ad9d7d7e7a0f61cce4d94353785d9f5b9500c8db8f3ef9"⟩, "/us/pl/116/94/dN/tI/s503/c", d55⟩
def a1122 : Amendment := ⟨⟨"US:6051/note/id8ba758d6-cef7-11f1-93b7-ecdb8f39b753/0", "e0f94ede2f5fae8cbd063c5f8b6489be1cbd04d29a00a84ad01294c49595d6d5"⟩, "/us/pl/111/148/tIX/s9002/b", d26⟩
def a1123 : Amendment := ⟨⟨"US:6109/note/id8bbf25d3-cef7-11f1-93b7-ecdb8f39b753/0", "e1e059798c98597869849361eae61b8c8f5a28ed8d8edd1b22219dd7511cf505"⟩, "/us/pl/102/486/tXIX/s1933/c", d138⟩
def d388 : Checked :=
  ⟨⟨.death,.after,⟨2001,12,31⟩⟩,"estates of decedents dying","after",20011231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1124 : Amendment := ⟨⟨"US:6166/note/id8bc6520f-cef7-11f1-93b7-ecdb8f39b753/0", "6f83a011b4e1a0cd2008b583699a7716dc999c5c6e26fadcb12020a83ad38d2d"⟩, "/us/pl/107/16/tV/s571/b", d388⟩
def a1125 : Amendment := ⟨⟨"US:6166/note/id8bc6520f-cef7-11f1-93b7-ecdb8f39b753/1", "6f83a011b4e1a0cd2008b583699a7716dc999c5c6e26fadcb12020a83ad38d2d"⟩, "/us/pl/107/16/tV/s572/b", d388⟩
def a1126 : Amendment := ⟨⟨"US:6166/note/id8bc6520f-cef7-11f1-93b7-ecdb8f39b753/2", "6f83a011b4e1a0cd2008b583699a7716dc999c5c6e26fadcb12020a83ad38d2d"⟩, "/us/pl/107/16/tV/s573/b", d388⟩
def d389 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1998,10,21⟩⟩,"taxable years ending","after",19981021,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1127 : Amendment := ⟨⟨"US:6213/note/id8bcd7e33-cef7-11f1-93b7-ecdb8f39b753/0", "ce66a06012e417e4aeb1bfc3349922168482fd04b433d3bffe8f4826b9e3665a"⟩, "/us/pl/105/277/dJ/tIII/s3003/c", d389⟩
def d390 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1998,7,22⟩⟩,"taxable years ending","after",19980722,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1128 : Amendment := ⟨⟨"US:6404/note/id8be090d1-cef7-11f1-93b7-ecdb8f39b753/0", "10203d75465feb7c8b0952276234518dc2a9d15dee5bf92de199412079f6ee5e"⟩, "/us/pl/105/206/tIII/s3305/b", d390⟩
def a1129 : Amendment := ⟨⟨"US:6416/note/id8be7bcc6-cef7-11f1-93b7-ecdb8f39b753/0", "394028796be15f41d61c48b8c4d97bd5022df3e616383f15de6de4a9087f6fe9"⟩, "/us/pl/105/34/tIX/s905/b", d323⟩
def a1130 : Amendment := ⟨⟨"US:6417/note/id8bea0732-cef7-11f1-93b7-ecdb8f39b753/0", "b0c1f0e594df0505e25635b3d611f6a36d6c8146f7bdcdc35d49701a386eb1f0"⟩, "/us/pl/117/169/tI/s13801/g", d15⟩
def a1131 : Amendment := ⟨⟨"US:6426/note/id8beee8ae-cef7-11f1-93b7-ecdb8f39b753/0", "16ac43957578dd91f2875e1e86d5d2b515d33faa012349f4256252a7b28fe10a"⟩, "/us/pl/117/169/tI/s13204/d/3", d77⟩
def d391 : Checked :=
  ⟨⟨.fuel,.after,⟨2020,12,31⟩⟩,"fuel sold or used","after",20201231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1132 : Amendment := ⟨⟨"US:6426/note/id8beee8af-cef7-11f1-93b7-ecdb8f39b753/0", "80507279a8cefcc535adca83afe774bfa85e91803b9f9a111643ca067c9265f0"⟩, "/us/pl/116/260/dEE/tI/s147/c", d391⟩
def a1133 : Amendment := ⟨⟨"US:6426/note/id8beee8b0-cef7-11f1-93b7-ecdb8f39b753/0", "b5298b5bc3bfb7c4b1b3c570a84d17078e7f6d78e49c4186995125228b518dbe"⟩, "/us/pl/116/94/dQ/tI/s121/b/2", d71⟩
def a1134 : Amendment := ⟨⟨"US:6426/note/id8beee8b0-cef7-11f1-93b7-ecdb8f39b753/1", "b5298b5bc3bfb7c4b1b3c570a84d17078e7f6d78e49c4186995125228b518dbe"⟩, "/us/pl/116/94/dQ/tI/s133/a/4", d71⟩
def a1135 : Amendment := ⟨⟨"US:6426/note/id8beee8b1-cef7-11f1-93b7-ecdb8f39b753/0", "bdd97b0b4b04ff74f09d5b7aaf782786702c01b1a59c533b793ee0fb429d67ee"⟩, "/us/pl/115/123/dD/tI/s40407/b/3", d72⟩
def a1136 : Amendment := ⟨⟨"US:6426/note/id8beee8b1-cef7-11f1-93b7-ecdb8f39b753/1", "bdd97b0b4b04ff74f09d5b7aaf782786702c01b1a59c533b793ee0fb429d67ee"⟩, "/us/pl/115/123/dD/tI/s40415/a/3", d72⟩
def a1137 : Amendment := ⟨⟨"US:6426/note/id8beee8b2-cef7-11f1-93b7-ecdb8f39b753/0", "5af29d404022e6ba00a0214b835dbcf1a79324953696b656580ee3ab5788db26"⟩, "/us/pl/114/113/dQ/tI/s185/b/3", d73⟩
def a1138 : Amendment := ⟨⟨"US:6426/note/id8beee8b2-cef7-11f1-93b7-ecdb8f39b753/1", "5af29d404022e6ba00a0214b835dbcf1a79324953696b656580ee3ab5788db26"⟩, "/us/pl/114/113/dQ/tI/s192/b", d73⟩
def d392 : Checked :=
  ⟨⟨.fuel,.after,⟨2015,12,31⟩⟩,"fuel sold or used","after",20151231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1139 : Amendment := ⟨⟨"US:6426/note/id8beee8b2-cef7-11f1-93b7-ecdb8f39b753/2", "5af29d404022e6ba00a0214b835dbcf1a79324953696b656580ee3ab5788db26"⟩, "/us/pl/114/113/dQ/tIII/s342/b", d392⟩
def a1140 : Amendment := ⟨⟨"US:6426/note/id8beee8b4-cef7-11f1-93b7-ecdb8f39b753/0", "980e863ae854e14620666ab94e287483bf7f9d857c8d3c8fff13a73d02c31a56"⟩, "/us/pl/112/240/tIV/s412/c", d75⟩
def a1141 : Amendment := ⟨⟨"US:6426/note/id8beee8b5-cef7-11f1-93b7-ecdb8f39b753/0", "62e6d3324f548aa25d5b2a03cca24a3e1155ec0a80648b69f8b9b9b4b2df6abc"⟩, "/us/pl/111/312/tVII/s704/d", d76⟩
def d393 : Checked :=
  ⟨⟨.fuel,.after,⟨2008,10,3⟩⟩,"fuel sold or used","after",20081003,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1142 : Amendment := ⟨⟨"US:6426/note/id8beee8b6-cef7-11f1-93b7-ecdb8f39b753/0", "9faf5297c652174c161c86e46e82dbb68d5aa07eb42c6eb97ce04886e01f45c6"⟩, "/us/pl/110/343/dB/tII/s204/d", d393⟩
def a1143 : Amendment := ⟨⟨"US:6427/note/id8bf3a332-cef7-11f1-93b7-ecdb8f39b753/0", "dfca02b42b0de34ae24d882a98755f44ed0f37d26c8015ae3703eb0b33bde1d5"⟩, "/us/pl/109/59/tXI/s11162/c", d365⟩
def a1144 : Amendment := ⟨⟨"US:6433/note/id8bf85ecc-cef7-11f1-93b7-ecdb8f39b753/0", "3b94b65e9d9eaab4b1aeaaba7cd25ab3ed443b4e02ad6e59cae803bf1514834a"⟩, "/us/pl/117/328/dT/tI/s103/f", d33⟩
def a1145 : Amendment := ⟨⟨"US:6501/note/id8bfd1943-cef7-11f1-93b7-ecdb8f39b753/3", "8a02cd8c4fc6e4256cf42f3b3fd7e2a1f9eafa5c23e0f7bf8b64de2b4a1e62a1"⟩, "/us/pl/105/34/tXII/s1284/b", d118⟩
def a1146 : Amendment := ⟨⟨"US:6501/note/id8bfd194d-cef7-11f1-93b7-ecdb8f39b753/1", "69ceecee376df1239246bd7e910ea36ad49c72dec55e07ae66334ef6748f366a"⟩, "/us/pl/96/222/tI/s103/a/6/B", d119⟩
def a1147 : Amendment := ⟨⟨"US:6652/note/id8c0b7139-cef7-11f1-93b7-ecdb8f39b753/0", "80ccec3d39860298c32da8578c294b5134bd5c372acb269cbe6cbc7e6ad9c866"⟩, "/us/pl/105/34/tXII/s1281/e", d118⟩
def a1148 : Amendment := ⟨⟨"US:6654/note/id8c0de2d5-cef7-11f1-93b7-ecdb8f39b753/1", "e5eca5f85e2533564ce9eeccc4435c1e466a069bab5048e0aeb4b1824136d957"⟩, "/us/pl/105/34/tXII/s1202/b", d31⟩
def a1149 : Amendment := ⟨⟨"US:6654/note/id8c0de2d7-cef7-11f1-93b7-ecdb8f39b753/0", "c9388e0f5d62f241342accd02bfde6ce181f6957569953b96a8c3bc0933a950c"⟩, "/us/pl/103/66/tXIII/s13214/c", d50⟩
def a1150 : Amendment := ⟨⟨"US:6654/note/id8c0de2d8-cef7-11f1-93b7-ecdb8f39b753/0", "ea3f407875e208742c5753f872d13ec444e2209966e6c8889ad6a83a570ece95"⟩, "/us/pl/102/164/tIV/s403/c", d138⟩
def a1151 : Amendment := ⟨⟨"US:6654/note/id8c0de2db-cef7-11f1-93b7-ecdb8f39b753/1", "dca8a2d18c8b82003b389b8aa7cf9eb900da433a6b294e10ee54effe72cb36cf"⟩, "/us/pl/99/514/tXV/s1541/c", d11⟩
def a1152 : Amendment := ⟨⟨"US:6654/note/id8c0de2de-cef7-11f1-93b7-ecdb8f39b753/0", "12dd97fa33da0615cd97e8ddb01e7b88d260fa3aba7d5eb49bfd3cc3dee83815"⟩, "/us/pl/97/248/tIII/s328/c", d13⟩
def a1153 : Amendment := ⟨⟨"US:6655/note/id8c102c6e-cef7-11f1-93b7-ecdb8f39b753/0", "9b0243742530f55bfead5a3a8aa4609a94b56d5ed75d03990b15d57238ad1dc7"⟩, "/us/pl/103/66/tXIII/s13225/c", d50⟩
def d394 : Checked :=
  ⟨⟨.yearStart,.after,⟨1992,6,30⟩⟩,"taxable years beginning","after",19920630,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1154 : Amendment := ⟨⟨"US:6655/note/id8c102c6f-cef7-11f1-93b7-ecdb8f39b753/0", "4142b2de0a99161c0ddb5911cbc575252a0b5f11fac6255b3d866e0ea6d8d7ae"⟩, "/us/pl/102/318/tV/s512/c", d394⟩
def a1155 : Amendment := ⟨⟨"US:6655/note/id8c102c6f-cef7-11f1-93b7-ecdb8f39b753/1", "4142b2de0a99161c0ddb5911cbc575252a0b5f11fac6255b3d866e0ea6d8d7ae"⟩, "/us/pl/102/244/s3/b", d8⟩
def a1156 : Amendment := ⟨⟨"US:6655/note/id8c102c70-cef7-11f1-93b7-ecdb8f39b753/0", "a3a52a767a6df6c6bff4cfdce48383031e771ceda8371a50d0ad7d5d959b5b7b"⟩, "/us/pl/102/227/tII/s201/c", d138⟩
def a1157 : Amendment := ⟨⟨"US:6655/note/id8c102c71-cef7-11f1-93b7-ecdb8f39b753/0", "e2067767892ed5c7545541301a00044293dd35d61204cb783f98ef574933957b"⟩, "/us/pl/101/239/tVII/s7209/b", d89⟩
def a1158 : Amendment := ⟨⟨"US:6655/note/id8c102c76-cef7-11f1-93b7-ecdb8f39b753/0", "1235472975ee957fd109f5e66046c100b7b24cc0bacc5062c627040f7f6193cf"⟩, "/us/pl/97/248/tII/s234/e", d13⟩
def a1159 : Amendment := ⟨⟨"US:6655/note/id8c102c77-cef7-11f1-93b7-ecdb8f39b753/0", "4c92dd637fc78d63b6e470695fa7f38a600847244a337d178910aa02e3d39f07"⟩, "/us/pl/97/34/tVII/s731/c", d17⟩
def a1160 : Amendment := ⟨⟨"US:6655/note/id8c102c78-cef7-11f1-93b7-ecdb8f39b753/0", "54968af0f5f5575103959d4bb7fa595200586071b87b06a0178d9d4d73b83e9e"⟩, "/us/pl/96/499/tXI/s1111/c", d101⟩
def a1161 : Amendment := ⟨⟨"US:6662/note/id8c150e51-cef7-11f1-93b7-ecdb8f39b753/1", "f250c474c89219a72840c36038ef49f17fdc63f4fb36d54a32f45b221459e98d"⟩, "/us/pl/111/147/tV/s512/b", d382⟩
def a1162 : Amendment := ⟨⟨"US:6662/note/id8c150e54-cef7-11f1-93b7-ecdb8f39b753/1", "5e38de4bba4f9262da8fd1c2525eaa3461c03787ad3f0e9e8c0916f2bb6ed24d"⟩, "/us/pl/108/357/tVIII/s819/c", d113⟩
def a1163 : Amendment := ⟨⟨"US:6662/note/id8c150e57-cef7-11f1-93b7-ecdb8f39b753/0", "e4e2210ae3a2401d18ab8b8fea8000fafb0a413307b647cc4f934b9976384fe5"⟩, "/us/pl/103/66/tXIII/s13236/e", d50⟩
def d395 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1990,11,5⟩⟩,"taxable years ending","after",19901105,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1164 : Amendment := ⟨⟨"US:6662/note/id8c150e58-cef7-11f1-93b7-ecdb8f39b753/0", "07aa538d1d717581ccfcc06a5fed924ae8f9f59d32d0d4bb9329dcb9b2ff464d"⟩, "/us/pl/101/508/tXI/s11312/c", d395⟩
def a1165 : Amendment := ⟨⟨"US:6695/note/id8c19ca1a-cef7-11f1-93b7-ecdb8f39b753/0", "a3a443c6e7b3f462dfba40641db1cc5b0422a6baa628b2dbf43928e4df51ac80"⟩, "/us/pl/114/113/dQ/tII/s207/c", d24⟩
def a1166 : Amendment := ⟨⟨"US:7508/note/id8c426044-cef7-11f1-93b7-ecdb8f39b753/0", "3da5df2ae4ca4bf0cb72d2465dd2392754bf811ddb3cf7425c9675c6d4a8c0de"⟩, "/us/pl/93/597/s5/b", d306⟩
def a1167 : Amendment := ⟨⟨"US:7518/note/id8c44aa1b-cef7-11f1-93b7-ecdb8f39b753/0", "4973af7d006ce02705f90ca108450db58479689a18113578f9e7875225386cc7"⟩, "/us/pl/99/514/tII/s261/g", d11⟩
def d396 : Checked :=
  ⟨⟨.yearStart,.after,⟨1962,10,16⟩⟩,"taxable years beginning","after",19621016,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1168 : Amendment := ⟨⟨"US:7701/note/id8c57bccb-cef7-11f1-93b7-ecdb8f39b753/1", "5225623a8387b58b260c9ca1d0bf1c3777508f62c5d948c969b25d1e0ba095b7"⟩, "/us/pl/87/834/s6/g/3", d396⟩
def a1169 : Amendment := ⟨⟨"US:7704/note/id8c5c9f68-cef7-11f1-93b7-ecdb8f39b753/0", "058505006eed27cf4347f19d54ea28675fe386be3ee99444ae45ab6b390a2869"⟩, "/us/pl/119/21/tVII/s70524/b", d0⟩
def a1170 : Amendment := ⟨⟨"US:7704/note/id8c5c9f6d-cef7-11f1-93b7-ecdb8f39b753/0", "2bd3eebbac080d4b602f6d8391e2725442799ed0e4b4a3611c416a99cf88e9d2"⟩, "/us/pl/105/34/tIX/s964/b", d31⟩
def a1171 : Amendment := ⟨⟨"US:7871/note/id8c688619-cef7-11f1-93b7-ecdb8f39b753/0", "bcc0b53f01e01169ed144d3a26917d6f2ce122b200612d5ec5abf149fe6d1454"⟩, "/us/pl/98/369/dA/tX/s1065/c", d12⟩
def d397 : Checked :=
  ⟨⟨.yearEnd,.after,⟨2003,3,4⟩⟩,"taxable years ending","after",20030304,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1172 : Amendment := ⟨⟨"US:7874/note/id8c6acfe4-cef7-11f1-93b7-ecdb8f39b753/0", "cae78d07c20b18060c79371d9056938692b572bc3ef068f0b837e5da6b7af126"⟩, "/us/pl/108/357/tVIII/s801/c", d397⟩
def d398 : Checked :=
  ⟨⟨.plan,.after,⟨2010,12,31⟩⟩,"plan years beginning","after",20101231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1173 : Amendment := ⟨⟨"US:9801/note/id8c82c4fc-cef7-11f1-93b7-ecdb8f39b753/0", "5f5f51ec18e0dd1159c245ebff7f49097aba826518e646839af928ab11e63d3c"⟩, "/us/pl/111/344/tI/s114/d", d398⟩
def d399 : Checked :=
  ⟨⟨.plan,.after,⟨2009,2,17⟩⟩,"plan years beginning","after",20090217,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1174 : Amendment := ⟨⟨"US:9801/note/id8c82c4fd-cef7-11f1-93b7-ecdb8f39b753/0", "d78948aa9865430ea96b2c88756d93e0c1558363b516f08f971049533afd1a6c"⟩, "/us/pl/111/5/dB/tI/s1899D/d", d399⟩
def d400 : Checked :=
  ⟨⟨.plan,.after,⟨2000,12,31⟩⟩,"plan years beginning","after",20001231,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1175 : Amendment := ⟨⟨"US:9812/note/id8c877edd-cef7-11f1-93b7-ecdb8f39b753/0", "5205f05df7519cf0d6f852693f061e85121c77daffdaf536b76070800a10c945"⟩, "/us/pl/107/147/tVI/s610/b", d400⟩
def d401 : Checked :=
  ⟨⟨.yearStart,.from,⟨2023,1,1⟩⟩,"taxable years beginning","on or after",20230101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1176 : Amendment := ⟨⟨"CA:12206@RTC12206.20269312/22", "a5d6248c8df15c40180cfdb0cfe5e1cd67394f0d5e90d66bd2956806b40d986c"⟩, "CA:12206@RTC12206.20269312", d401⟩
def a1177 : Amendment := ⟨⟨"CA:12206@RTC12206.20269312.5/22", "8f8730bb13d83b92c9b9c10a0fdf1707739553de63db9fb470a2462c2cc90a7c"⟩, "CA:12206@RTC12206.20269312.5", d401⟩
def d402 : Checked :=
  ⟨⟨.yearStart,.from,⟨2022,1,1⟩⟩,"taxable years beginning","on or after",20220101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1178 : Amendment := ⟨⟨"CA:17039.3@RTC17039.3.202237/18", "2553a622b24cbee4f778ff1b3d2b90588661d04bfdaa1b8ffebc9979ae005ecb"⟩, "CA:17039.3@RTC17039.3.202237", d402⟩
def d403 : Checked :=
  ⟨⟨.yearStart,.from,⟨2027,1,1⟩⟩,"taxable years beginning","on or after",20270101,
   some false, some false, some false, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1179 : Amendment := ⟨⟨"CA:17039.4@RTC17039.4.20263441/26", "fd95f74824f7b971ec398b1356e48d130c79c55f41921896c7503518377fe6cf"⟩, "CA:17039.4@RTC17039.4.20263441", d403⟩
def a1180 : Amendment := ⟨⟨"CA:17053.73@RTC17053.73.2023553/136", "fb23307ddc9f86f966f3539e28faf229a12df05b4a5ce06bb16418094535fd2f"⟩, "CA:17053.73@RTC17053.73.2023553", d401⟩
def d404 : Checked :=
  ⟨⟨.yearStart,.from,⟨1991,1,1⟩⟩,"taxable years beginning","on or after",19910101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1181 : Amendment := ⟨⟨"CA:17054.1@RTC17054.1.19914747/15", "f4e3538ecfbfe0eb94f69643f2d83921d7836ca606720dac905dae1e88d50287"⟩, "CA:17054.1@RTC17054.1.19914747", d404⟩
def a1182 : Amendment := ⟨⟨"CA:17058@RTC17058.20269313/23", "71a5defeca3ee1d0a039e8922a2e3430b2c81519ed5aa3d9e48ac8c91c4eb424"⟩, "CA:17058@RTC17058.20269313", d401⟩
def a1183 : Amendment := ⟨⟨"CA:17058@RTC17058.20269313.5/23", "02bcb9e2189311e68aa52113b42ce8700fd2351db05e7ab8e0ea6016a0a0475e"⟩, "CA:17058@RTC17058.20269313.5", d401⟩
def d405 : Checked :=
  ⟨⟨.yearStart,.from,⟨2010,12,23⟩⟩,"taxable years beginning","on or after",20101223,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1184 : Amendment := ⟨⟨"CA:17145@RTC17145.20114902/15", "063224cdd3a4394eff35210b1419531f2eb68daa48ee0d08c672f1d041501d21"⟩, "CA:17145@RTC17145.20114902", d405⟩
def d406 : Checked :=
  ⟨⟨.yearStart,.from,⟨1999,1,1⟩⟩,"taxable years beginning","on or after",19990101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1185 : Amendment := ⟨⟨"CA:17156@RTC17156.19996192/1", "2975c43149a9d464e46a8891faf0b3a152ac71b286f2edbf6ae40700e108527c"⟩, "CA:17156@RTC17156.19996192", d406⟩
def d407 : Checked :=
  ⟨⟨.yearStart,.from,⟨2020,1,1⟩⟩,"taxable years beginning","on or after",20200101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1186 : Amendment := ⟨⟨"CA:17158.2@RTC17158.2.2022311/4", "cfe67ab63d020867cecd0fd61a522aa7efd1ce38d78cb4c85961ebdb45c57574"⟩, "CA:17158.2@RTC17158.2.2022311", d407⟩
def d408 : Checked :=
  ⟨⟨.yearStart,.from,⟨2019,1,1⟩⟩,"taxable years beginning","on or after",20190101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1187 : Amendment := ⟨⟨"CA:17158.3@RTC17158.3.2022312/9", "81eed9a5c6cc359af91c0e96342ead44c3024ae36651fabc5e9eb702138b2630"⟩, "CA:17158.3@RTC17158.3.2022312", d408⟩
def a1188 : Amendment := ⟨⟨"CA:17276.23@RTC17276.23.2022313/15", "874590181cd6115fc024ae3ac57b85edfa21a23ca98a71269038ee109b242ea8"⟩, "CA:17276.23@RTC17276.23.2022313", d402⟩
def a1189 : Amendment := ⟨⟨"CA:17760.5@RTC17760.5.199832235/9", "392daf650d48c2651973107ebd5ad6707c250a1feb88348225c0950551f91707"⟩, "CA:17760.5@RTC17760.5.199832235", d277⟩
def d409 : Checked :=
  ⟨⟨.yearStart,.from,⟨1998,1,1⟩⟩,"taxable years beginning","on or after",19980101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1190 : Amendment := ⟨⟨"CA:17760.5@RTC17760.5.199832235/10", "acf654e492bbbaf8694595109502c6481597044571fa87207f5e270dc5ffb196"⟩, "CA:17760.5@RTC17760.5.199832235", d409⟩
def d410 : Checked :=
  ⟨⟨.payment,.from,⟨2010,1,1⟩⟩,"payments made","on or after",20100101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1191 : Amendment := ⟨⟨"CA:18664@RTC18664.2009163/12", "91ca7e4e3f418ca3d9321b0e2f170b7fbc8ba10ad2dfeba79b1f86043bfc77a7"⟩, "CA:18664@RTC18664.2009163", d410⟩
def d411 : Checked :=
  ⟨⟨.yearEnd,.after,⟨1999,10,10⟩⟩,"taxable years ending","after",19991010,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1192 : Amendment := ⟨⟨"CA:19116@RTC19116.2011144/23", "faf916b3c734fafe6efc3f4aa8bea2d7d8e6e9b4223e6ba088736c320e12a6ba"⟩, "CA:19116@RTC19116.2011144", d411⟩
def d412 : Checked :=
  ⟨⟨.yearStart,.from,⟨2009,1,1⟩⟩,"taxable years beginning","on or after",20090101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1193 : Amendment := ⟨⟨"CA:19136.3@RTC19136.3.200813/1", "5d413a1d55bd9719f9b3cb888c063b3da1fb699b327fae81376c213ebce2fe6e"⟩, "CA:19136.3@RTC19136.3.200813", d412⟩
def d413 : Checked :=
  ⟨⟨.yearStart,.from,⟨2016,1,1⟩⟩,"taxable years beginning","on or after",20160101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1194 : Amendment := ⟨⟨"CA:19141.5@RTC19141.5.202523168/24", "393144176cdee3465286925a8c934cee95459b5674c1cba4b0e7fa125f22699e"⟩, "CA:19141.5@RTC19141.5.202523168", d413⟩
def a1195 : Amendment := ⟨⟨"CA:23036.3@RTC23036.3.2022316/7", "fc85db122c8a81f4cda95df90ad81c181809e96a770b4cf51a93ec9bf128dfa7"⟩, "CA:23036.3@RTC23036.3.2022316", d402⟩
def a1196 : Amendment := ⟨⟨"CA:23036.4@RTC23036.4.20263446/12", "ff57a0e2aaa2c09fd83c63687beb40429a300fa4b28bd8acad7bc9148bd09af7"⟩, "CA:23036.4@RTC23036.4.20263446", d403⟩
def a1197 : Amendment := ⟨⟨"CA:23040.1@RTC23040.1.200154323/24", "6678e90c9c8092b64b3339e979ef7128401f54912de5bee0b7f1ac89537d7e57"⟩, "CA:23040.1@RTC23040.1.200154323", d406⟩
def a1198 : Amendment := ⟨⟨"CA:23281@RTC23281.20163484/6", "591bf6d44852a40085f23ba4e7eb305790a1dd40c4718a01dcfe9c3a7fe6036b"⟩, "CA:23281@RTC23281.20163484", d413⟩
def a1199 : Amendment := ⟨⟨"CA:23610.5@RTC23610.5.20269314/23", "d1e2116245ce4c239fad01f9b48f0341e63fc93c14feccd6b3a767b0502020a0"⟩, "CA:23610.5@RTC23610.5.20269314", d401⟩
def a1200 : Amendment := ⟨⟨"CA:23610.5@RTC23610.5.20269314.5/23", "767822bc8cc9709752e6fb96dfaa81e668c27777d1983ea0335a28ba323f4cba"⟩, "CA:23610.5@RTC23610.5.20269314.5", d401⟩
def a1201 : Amendment := ⟨⟨"CA:23626@RTC23626.20235512/136", "e1a5a5c5a810ed38130d31b0ab1d7b7d4aee06316b58d0a1829b89c0b1dfdd53"⟩, "CA:23626@RTC23626.20235512", d401⟩
def a1202 : Amendment := ⟨⟨"CA:23701t@RTC23701t.200362291/20", "e994f052a2fd8985a5d43e69651a8a20bd846f112cbdb4003093cd36c472b582"⟩, "CA:23701t@RTC23701t.200362291", d409⟩
def a1203 : Amendment := ⟨⟨"CA:24308.2@RTC24308.2.2022317/4", "d2db36412d59d907b9cda85d333a12d595dd782d2ec54a07b55f8c9f10846268"⟩, "CA:24308.2@RTC24308.2.2022317", d407⟩
def a1204 : Amendment := ⟨⟨"CA:24308.3@RTC24308.3.2022318/9", "888387f665aa7fe042bfde03cc5270474e5cbd73016087833f452e4a846fc72c"⟩, "CA:24308.3@RTC24308.3.2022318", d408⟩
def d414 : Checked :=
  ⟨⟨.contribution,.from,⟨2010,1,1⟩⟩,"contributions made","on or after",20100101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1205 : Amendment := ⟨⟨"CA:24357.7@RTC24357.7.20101472/38", "3369b9ea6cdf1126c6873563ced2c5ac8d71ea1547ce4c47f80f37d971d87c15"⟩, "CA:24357.7@RTC24357.7.20101472", d414⟩
def a1206 : Amendment := ⟨⟨"CA:24383@RTC24383.2000862153/8", "6199938b4019e2e0d9de3296a1100b4213abfe1a91bac29fc2133c8ec0dd931d"⟩, "CA:24383@RTC24383.2000862153", d119⟩
def d415 : Checked :=
  ⟨⟨.paidIncurred,.from,⟨2005,1,1⟩⟩,"amounts paid or incurred","on or after",20050101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1207 : Amendment := ⟨⟨"CA:24407@RTC24407.200569166/5", "5f3e4b25c7b40dd94f23695ac15a6a656f27b9d9406498ea55a5ce40b2575d48"⟩, "CA:24407@RTC24407.200569166", d415⟩
def a1208 : Amendment := ⟨⟨"CA:24416.23@RTC24416.23.2022321/6", "416d3b5aa4f8dca11dda28e915ca7e7cdaff781fbf70d0fe12c8adca994808d3"⟩, "CA:24416.23@RTC24416.23.2022321", d402⟩
def a1209 : Amendment := ⟨⟨"CA:24872.7@RTC24872.7.2000862198/4", "667d41d8f66d1486d67f6aad55353015d34633b8a78337246f8c1dd16f6073ba"⟩, "CA:24872.7@RTC24872.7.2000862198", d118⟩
def a1210 : Amendment := ⟨⟨"CA:24872.7@RTC24872.7.2000862198/5", "a6e8c0eead58660b01618cacad82c85d55b527958e83cda8f8b2b8f1402ae9ec"⟩, "CA:24872.7@RTC24872.7.2000862198", d409⟩
def d416 : Checked :=
  ⟨⟨.yearStart,.from,⟨1995,1,1⟩⟩,"taxable years beginning","on or after",19950101,
   some true, some true, some true, ⟨rfl,rfl⟩, by decide +kernel, by decide +kernel⟩
def a1211 : Amendment := ⟨⟨"CA:25105@RTC25105.2000862215/38", "fb8ef9d8ef15a661b4ca0d7286955cefb8dcba497e28f71cfb00f025ec07cbd7"⟩, "CA:25105@RTC25105.2000862215", d416⟩
def b0 : List Amendment := [Amendments.a0,Amendments.a1,Amendments.a2,Amendments.a3,Amendments.a4,Amendments.a5,Amendments.a6,Amendments.a7,Amendments.a8,Amendments.a9,Amendments.a10,Amendments.a11,Amendments.a12,Amendments.a13,Amendments.a14,Amendments.a15,Amendments.a16,Amendments.a17,Amendments.a18,Amendments.a19,Amendments.a20,Amendments.a21,Amendments.a22,Amendments.a23,Amendments.a24,Amendments.a25,Amendments.a26,Amendments.a27,Amendments.a28,Amendments.a29,Amendments.a30,Amendments.a31,Amendments.a32,Amendments.a33,Amendments.a34,Amendments.a35,Amendments.a36,Amendments.a37,Amendments.a38,Amendments.a39,Amendments.a40,Amendments.a41,Amendments.a42,Amendments.a43,Amendments.a44,Amendments.a45,Amendments.a46,Amendments.a47,Amendments.a48,Amendments.a49,Amendments.a50,Amendments.a51,Amendments.a52,Amendments.a53,Amendments.a54,Amendments.a55,Amendments.a56,Amendments.a57,Amendments.a58,Amendments.a59,Amendments.a60,Amendments.a61,Amendments.a62,Amendments.a63]
def b64 : List Amendment := [Amendments.a64,Amendments.a65,Amendments.a66,Amendments.a67,Amendments.a68,Amendments.a69,Amendments.a70,Amendments.a71,Amendments.a72,Amendments.a73,Amendments.a74,Amendments.a75,Amendments.a76,Amendments.a77,Amendments.a78,Amendments.a79,Amendments.a80,Amendments.a81,Amendments.a82,Amendments.a83,Amendments.a84,Amendments.a85,Amendments.a86,Amendments.a87,Amendments.a88,Amendments.a89,Amendments.a90,Amendments.a91,Amendments.a92,Amendments.a93,Amendments.a94,Amendments.a95,Amendments.a96,Amendments.a97,Amendments.a98,Amendments.a99,Amendments.a100,Amendments.a101,Amendments.a102,Amendments.a103,Amendments.a104,Amendments.a105,Amendments.a106,Amendments.a107,Amendments.a108,Amendments.a109,Amendments.a110,Amendments.a111,Amendments.a112,Amendments.a113,Amendments.a114,Amendments.a115,Amendments.a116,Amendments.a117,Amendments.a118,Amendments.a119,Amendments.a120,Amendments.a121,Amendments.a122,Amendments.a123,Amendments.a124,Amendments.a125,Amendments.a126,Amendments.a127]
def b128 : List Amendment := [Amendments.a128,Amendments.a129,Amendments.a130,Amendments.a131,Amendments.a132,Amendments.a133,Amendments.a134,Amendments.a135,Amendments.a136,Amendments.a137,Amendments.a138,Amendments.a139,Amendments.a140,Amendments.a141,Amendments.a142,Amendments.a143,Amendments.a144,Amendments.a145,Amendments.a146,Amendments.a147,Amendments.a148,Amendments.a149,Amendments.a150,Amendments.a151,Amendments.a152,Amendments.a153,Amendments.a154,Amendments.a155,Amendments.a156,Amendments.a157,Amendments.a158,Amendments.a159,Amendments.a160,Amendments.a161,Amendments.a162,Amendments.a163,Amendments.a164,Amendments.a165,Amendments.a166,Amendments.a167,Amendments.a168,Amendments.a169,Amendments.a170,Amendments.a171,Amendments.a172,Amendments.a173,Amendments.a174,Amendments.a175,Amendments.a176,Amendments.a177,Amendments.a178,Amendments.a179,Amendments.a180,Amendments.a181,Amendments.a182,Amendments.a183,Amendments.a184,Amendments.a185,Amendments.a186,Amendments.a187,Amendments.a188,Amendments.a189,Amendments.a190,Amendments.a191]
def b192 : List Amendment := [Amendments.a192,Amendments.a193,Amendments.a194,Amendments.a195,Amendments.a196,Amendments.a197,Amendments.a198,Amendments.a199,Amendments.a200,Amendments.a201,Amendments.a202,Amendments.a203,Amendments.a204,Amendments.a205,Amendments.a206,Amendments.a207,Amendments.a208,Amendments.a209,Amendments.a210,Amendments.a211,Amendments.a212,Amendments.a213,Amendments.a214,Amendments.a215,Amendments.a216,Amendments.a217,Amendments.a218,Amendments.a219,Amendments.a220,Amendments.a221,Amendments.a222,Amendments.a223,Amendments.a224,Amendments.a225,Amendments.a226,Amendments.a227,Amendments.a228,Amendments.a229,Amendments.a230,Amendments.a231,Amendments.a232,Amendments.a233,Amendments.a234,Amendments.a235,Amendments.a236,Amendments.a237,Amendments.a238,Amendments.a239,Amendments.a240,Amendments.a241,Amendments.a242,Amendments.a243,Amendments.a244,Amendments.a245,Amendments.a246,Amendments.a247,Amendments.a248,Amendments.a249,Amendments.a250,Amendments.a251,Amendments.a252,Amendments.a253,Amendments.a254,Amendments.a255]
def b256 : List Amendment := [Amendments.a256,Amendments.a257,Amendments.a258,Amendments.a259,Amendments.a260,Amendments.a261,Amendments.a262,Amendments.a263,Amendments.a264,Amendments.a265,Amendments.a266,Amendments.a267,Amendments.a268,Amendments.a269,Amendments.a270,Amendments.a271,Amendments.a272,Amendments.a273,Amendments.a274,Amendments.a275,Amendments.a276,Amendments.a277,Amendments.a278,Amendments.a279,Amendments.a280,Amendments.a281,Amendments.a282,Amendments.a283,Amendments.a284,Amendments.a285,Amendments.a286,Amendments.a287,Amendments.a288,Amendments.a289,Amendments.a290,Amendments.a291,Amendments.a292,Amendments.a293,Amendments.a294,Amendments.a295,Amendments.a296,Amendments.a297,Amendments.a298,Amendments.a299,Amendments.a300,Amendments.a301,Amendments.a302,Amendments.a303,Amendments.a304,Amendments.a305,Amendments.a306,Amendments.a307,Amendments.a308,Amendments.a309,Amendments.a310,Amendments.a311,Amendments.a312,Amendments.a313,Amendments.a314,Amendments.a315,Amendments.a316,Amendments.a317,Amendments.a318,Amendments.a319]
def b320 : List Amendment := [Amendments.a320,Amendments.a321,Amendments.a322,Amendments.a323,Amendments.a324,Amendments.a325,Amendments.a326,Amendments.a327,Amendments.a328,Amendments.a329,Amendments.a330,Amendments.a331,Amendments.a332,Amendments.a333,Amendments.a334,Amendments.a335,Amendments.a336,Amendments.a337,Amendments.a338,Amendments.a339,Amendments.a340,Amendments.a341,Amendments.a342,Amendments.a343,Amendments.a344,Amendments.a345,Amendments.a346,Amendments.a347,Amendments.a348,Amendments.a349,Amendments.a350,Amendments.a351,Amendments.a352,Amendments.a353,Amendments.a354,Amendments.a355,Amendments.a356,Amendments.a357,Amendments.a358,Amendments.a359,Amendments.a360,Amendments.a361,Amendments.a362,Amendments.a363,Amendments.a364,Amendments.a365,Amendments.a366,Amendments.a367,Amendments.a368,Amendments.a369,Amendments.a370,Amendments.a371,Amendments.a372,Amendments.a373,Amendments.a374,Amendments.a375,Amendments.a376,Amendments.a377,Amendments.a378,Amendments.a379,Amendments.a380,Amendments.a381,Amendments.a382,Amendments.a383]
def b384 : List Amendment := [Amendments.a384,Amendments.a385,Amendments.a386,Amendments.a387,Amendments.a388,Amendments.a389,Amendments.a390,Amendments.a391,Amendments.a392,Amendments.a393,Amendments.a394,Amendments.a395,Amendments.a396,Amendments.a397,Amendments.a398,Amendments.a399,Amendments.a400,Amendments.a401,Amendments.a402,Amendments.a403,Amendments.a404,Amendments.a405,Amendments.a406,Amendments.a407,Amendments.a408,Amendments.a409,Amendments.a410,Amendments.a411,Amendments.a412,Amendments.a413,Amendments.a414,Amendments.a415,Amendments.a416,Amendments.a417,Amendments.a418,Amendments.a419,Amendments.a420,Amendments.a421,Amendments.a422,Amendments.a423,Amendments.a424,Amendments.a425,Amendments.a426,Amendments.a427,Amendments.a428,Amendments.a429,Amendments.a430,Amendments.a431,Amendments.a432,Amendments.a433,Amendments.a434,Amendments.a435,Amendments.a436,Amendments.a437,Amendments.a438,Amendments.a439,Amendments.a440,Amendments.a441,Amendments.a442,Amendments.a443,Amendments.a444,Amendments.a445,Amendments.a446,Amendments.a447]
def b448 : List Amendment := [Amendments.a448,Amendments.a449,Amendments.a450,Amendments.a451,Amendments.a452,Amendments.a453,Amendments.a454,Amendments.a455,Amendments.a456,Amendments.a457,Amendments.a458,Amendments.a459,Amendments.a460,Amendments.a461,Amendments.a462,Amendments.a463,Amendments.a464,Amendments.a465,Amendments.a466,Amendments.a467,Amendments.a468,Amendments.a469,Amendments.a470,Amendments.a471,Amendments.a472,Amendments.a473,Amendments.a474,Amendments.a475,Amendments.a476,Amendments.a477,Amendments.a478,Amendments.a479,Amendments.a480,Amendments.a481,Amendments.a482,Amendments.a483,Amendments.a484,Amendments.a485,Amendments.a486,Amendments.a487,Amendments.a488,Amendments.a489,Amendments.a490,Amendments.a491,Amendments.a492,Amendments.a493,Amendments.a494,Amendments.a495,Amendments.a496,Amendments.a497,Amendments.a498,Amendments.a499,Amendments.a500,Amendments.a501,Amendments.a502,Amendments.a503,Amendments.a504,Amendments.a505,Amendments.a506,Amendments.a507,Amendments.a508,Amendments.a509,Amendments.a510,Amendments.a511]
def b512 : List Amendment := [Amendments.a512,Amendments.a513,Amendments.a514,Amendments.a515,Amendments.a516,Amendments.a517,Amendments.a518,Amendments.a519,Amendments.a520,Amendments.a521,Amendments.a522,Amendments.a523,Amendments.a524,Amendments.a525,Amendments.a526,Amendments.a527,Amendments.a528,Amendments.a529,Amendments.a530,Amendments.a531,Amendments.a532,Amendments.a533,Amendments.a534,Amendments.a535,Amendments.a536,Amendments.a537,Amendments.a538,Amendments.a539,Amendments.a540,Amendments.a541,Amendments.a542,Amendments.a543,Amendments.a544,Amendments.a545,Amendments.a546,Amendments.a547,Amendments.a548,Amendments.a549,Amendments.a550,Amendments.a551,Amendments.a552,Amendments.a553,Amendments.a554,Amendments.a555,Amendments.a556,Amendments.a557,Amendments.a558,Amendments.a559,Amendments.a560,Amendments.a561,Amendments.a562,Amendments.a563,Amendments.a564,Amendments.a565,Amendments.a566,Amendments.a567,Amendments.a568,Amendments.a569,Amendments.a570,Amendments.a571,Amendments.a572,Amendments.a573,Amendments.a574,Amendments.a575]
def b576 : List Amendment := [Amendments.a576,Amendments.a577,Amendments.a578,Amendments.a579,Amendments.a580,Amendments.a581,Amendments.a582,Amendments.a583,Amendments.a584,Amendments.a585,Amendments.a586,Amendments.a587,Amendments.a588,Amendments.a589,Amendments.a590,Amendments.a591,Amendments.a592,Amendments.a593,Amendments.a594,Amendments.a595,Amendments.a596,Amendments.a597,Amendments.a598,Amendments.a599,Amendments.a600,Amendments.a601,Amendments.a602,Amendments.a603,Amendments.a604,Amendments.a605,Amendments.a606,Amendments.a607,Amendments.a608,Amendments.a609,Amendments.a610,Amendments.a611,Amendments.a612,Amendments.a613,Amendments.a614,Amendments.a615,Amendments.a616,Amendments.a617,Amendments.a618,Amendments.a619,Amendments.a620,Amendments.a621,Amendments.a622,Amendments.a623,Amendments.a624,Amendments.a625,Amendments.a626,Amendments.a627,Amendments.a628,Amendments.a629,Amendments.a630,Amendments.a631,Amendments.a632,Amendments.a633,Amendments.a634,Amendments.a635,Amendments.a636,Amendments.a637,Amendments.a638,Amendments.a639]
def b640 : List Amendment := [Amendments.a640,Amendments.a641,Amendments.a642,Amendments.a643,Amendments.a644,Amendments.a645,Amendments.a646,Amendments.a647,Amendments.a648,Amendments.a649,Amendments.a650,Amendments.a651,Amendments.a652,Amendments.a653,Amendments.a654,Amendments.a655,Amendments.a656,Amendments.a657,Amendments.a658,Amendments.a659,Amendments.a660,Amendments.a661,Amendments.a662,Amendments.a663,Amendments.a664,Amendments.a665,Amendments.a666,Amendments.a667,Amendments.a668,Amendments.a669,Amendments.a670,Amendments.a671,Amendments.a672,Amendments.a673,Amendments.a674,Amendments.a675,Amendments.a676,Amendments.a677,Amendments.a678,Amendments.a679,Amendments.a680,Amendments.a681,Amendments.a682,Amendments.a683,Amendments.a684,Amendments.a685,Amendments.a686,Amendments.a687,Amendments.a688,Amendments.a689,Amendments.a690,Amendments.a691,Amendments.a692,Amendments.a693,Amendments.a694,Amendments.a695,Amendments.a696,Amendments.a697,Amendments.a698,Amendments.a699,Amendments.a700,Amendments.a701,Amendments.a702,Amendments.a703]
def b704 : List Amendment := [Amendments.a704,Amendments.a705,Amendments.a706,Amendments.a707,Amendments.a708,Amendments.a709,Amendments.a710,Amendments.a711,Amendments.a712,Amendments.a713,Amendments.a714,Amendments.a715,Amendments.a716,Amendments.a717,Amendments.a718,Amendments.a719,Amendments.a720,Amendments.a721,Amendments.a722,Amendments.a723,Amendments.a724,Amendments.a725,Amendments.a726,Amendments.a727,Amendments.a728,Amendments.a729,Amendments.a730,Amendments.a731,Amendments.a732,Amendments.a733,Amendments.a734,Amendments.a735,Amendments.a736,Amendments.a737,Amendments.a738,Amendments.a739,Amendments.a740,Amendments.a741,Amendments.a742,Amendments.a743,Amendments.a744,Amendments.a745,Amendments.a746,Amendments.a747,Amendments.a748,Amendments.a749,Amendments.a750,Amendments.a751,Amendments.a752,Amendments.a753,Amendments.a754,Amendments.a755,Amendments.a756,Amendments.a757,Amendments.a758,Amendments.a759,Amendments.a760,Amendments.a761,Amendments.a762,Amendments.a763,Amendments.a764,Amendments.a765,Amendments.a766,Amendments.a767]
def b768 : List Amendment := [Amendments.a768,Amendments.a769,Amendments.a770,Amendments.a771,Amendments.a772,Amendments.a773,Amendments.a774,Amendments.a775,Amendments.a776,Amendments.a777,Amendments.a778,Amendments.a779,Amendments.a780,Amendments.a781,Amendments.a782,Amendments.a783,Amendments.a784,Amendments.a785,Amendments.a786,Amendments.a787,Amendments.a788,Amendments.a789,Amendments.a790,Amendments.a791,Amendments.a792,Amendments.a793,Amendments.a794,Amendments.a795,Amendments.a796,Amendments.a797,Amendments.a798,Amendments.a799,Amendments.a800,Amendments.a801,Amendments.a802,Amendments.a803,Amendments.a804,Amendments.a805,Amendments.a806,Amendments.a807,Amendments.a808,Amendments.a809,Amendments.a810,Amendments.a811,Amendments.a812,Amendments.a813,Amendments.a814,Amendments.a815,Amendments.a816,Amendments.a817,Amendments.a818,Amendments.a819,Amendments.a820,Amendments.a821,Amendments.a822,Amendments.a823,Amendments.a824,Amendments.a825,Amendments.a826,Amendments.a827,Amendments.a828,Amendments.a829,Amendments.a830,Amendments.a831]
def b832 : List Amendment := [Amendments.a832,Amendments.a833,Amendments.a834,Amendments.a835,Amendments.a836,Amendments.a837,Amendments.a838,Amendments.a839,Amendments.a840,Amendments.a841,Amendments.a842,Amendments.a843,Amendments.a844,Amendments.a845,Amendments.a846,Amendments.a847,Amendments.a848,Amendments.a849,Amendments.a850,Amendments.a851,Amendments.a852,Amendments.a853,Amendments.a854,Amendments.a855,Amendments.a856,Amendments.a857,Amendments.a858,Amendments.a859,Amendments.a860,Amendments.a861,Amendments.a862,Amendments.a863,Amendments.a864,Amendments.a865,Amendments.a866,Amendments.a867,Amendments.a868,Amendments.a869,Amendments.a870,Amendments.a871,Amendments.a872,Amendments.a873,Amendments.a874,Amendments.a875,Amendments.a876,Amendments.a877,Amendments.a878,Amendments.a879,Amendments.a880,Amendments.a881,Amendments.a882,Amendments.a883,Amendments.a884,Amendments.a885,Amendments.a886,Amendments.a887,Amendments.a888,Amendments.a889,Amendments.a890,Amendments.a891,Amendments.a892,Amendments.a893,Amendments.a894,Amendments.a895]
def b896 : List Amendment := [Amendments.a896,Amendments.a897,Amendments.a898,Amendments.a899,Amendments.a900,Amendments.a901,Amendments.a902,Amendments.a903,Amendments.a904,Amendments.a905,Amendments.a906,Amendments.a907,Amendments.a908,Amendments.a909,Amendments.a910,Amendments.a911,Amendments.a912,Amendments.a913,Amendments.a914,Amendments.a915,Amendments.a916,Amendments.a917,Amendments.a918,Amendments.a919,Amendments.a920,Amendments.a921,Amendments.a922,Amendments.a923,Amendments.a924,Amendments.a925,Amendments.a926,Amendments.a927,Amendments.a928,Amendments.a929,Amendments.a930,Amendments.a931,Amendments.a932,Amendments.a933,Amendments.a934,Amendments.a935,Amendments.a936,Amendments.a937,Amendments.a938,Amendments.a939,Amendments.a940,Amendments.a941,Amendments.a942,Amendments.a943,Amendments.a944,Amendments.a945,Amendments.a946,Amendments.a947,Amendments.a948,Amendments.a949,Amendments.a950,Amendments.a951,Amendments.a952,Amendments.a953,Amendments.a954,Amendments.a955,Amendments.a956,Amendments.a957,Amendments.a958,Amendments.a959]
def b960 : List Amendment := [Amendments.a960,Amendments.a961,Amendments.a962,Amendments.a963,Amendments.a964,Amendments.a965,Amendments.a966,Amendments.a967,Amendments.a968,Amendments.a969,Amendments.a970,Amendments.a971,Amendments.a972,Amendments.a973,Amendments.a974,Amendments.a975,Amendments.a976,Amendments.a977,Amendments.a978,Amendments.a979,Amendments.a980,Amendments.a981,Amendments.a982,Amendments.a983,Amendments.a984,Amendments.a985,Amendments.a986,Amendments.a987,Amendments.a988,Amendments.a989,Amendments.a990,Amendments.a991,Amendments.a992,Amendments.a993,Amendments.a994,Amendments.a995,Amendments.a996,Amendments.a997,Amendments.a998,Amendments.a999,Amendments.a1000,Amendments.a1001,Amendments.a1002,Amendments.a1003,Amendments.a1004,Amendments.a1005,Amendments.a1006,Amendments.a1007,Amendments.a1008,Amendments.a1009,Amendments.a1010,Amendments.a1011,Amendments.a1012,Amendments.a1013,Amendments.a1014,Amendments.a1015,Amendments.a1016,Amendments.a1017,Amendments.a1018,Amendments.a1019,Amendments.a1020,Amendments.a1021,Amendments.a1022,Amendments.a1023]
def b1024 : List Amendment := [Amendments.a1024,Amendments.a1025,Amendments.a1026,Amendments.a1027,Amendments.a1028,Amendments.a1029,Amendments.a1030,Amendments.a1031,Amendments.a1032,Amendments.a1033,Amendments.a1034,Amendments.a1035,Amendments.a1036,Amendments.a1037,Amendments.a1038,Amendments.a1039,Amendments.a1040,Amendments.a1041,Amendments.a1042,Amendments.a1043,Amendments.a1044,Amendments.a1045,Amendments.a1046,Amendments.a1047,Amendments.a1048,Amendments.a1049,Amendments.a1050,Amendments.a1051,Amendments.a1052,Amendments.a1053,Amendments.a1054,Amendments.a1055,Amendments.a1056,Amendments.a1057,Amendments.a1058,Amendments.a1059,Amendments.a1060,Amendments.a1061,Amendments.a1062,Amendments.a1063,Amendments.a1064,Amendments.a1065,Amendments.a1066,Amendments.a1067,Amendments.a1068,Amendments.a1069,Amendments.a1070,Amendments.a1071,Amendments.a1072,Amendments.a1073,Amendments.a1074,Amendments.a1075,Amendments.a1076,Amendments.a1077,Amendments.a1078,Amendments.a1079,Amendments.a1080,Amendments.a1081,Amendments.a1082,Amendments.a1083,Amendments.a1084,Amendments.a1085,Amendments.a1086,Amendments.a1087]
def b1088 : List Amendment := [Amendments.a1088,Amendments.a1089,Amendments.a1090,Amendments.a1091,Amendments.a1092,Amendments.a1093,Amendments.a1094,Amendments.a1095,Amendments.a1096,Amendments.a1097,Amendments.a1098,Amendments.a1099,Amendments.a1100,Amendments.a1101,Amendments.a1102,Amendments.a1103,Amendments.a1104,Amendments.a1105,Amendments.a1106,Amendments.a1107,Amendments.a1108,Amendments.a1109,Amendments.a1110,Amendments.a1111,Amendments.a1112,Amendments.a1113,Amendments.a1114,Amendments.a1115,Amendments.a1116,Amendments.a1117,Amendments.a1118,Amendments.a1119,Amendments.a1120,Amendments.a1121,Amendments.a1122,Amendments.a1123,Amendments.a1124,Amendments.a1125,Amendments.a1126,Amendments.a1127,Amendments.a1128,Amendments.a1129,Amendments.a1130,Amendments.a1131,Amendments.a1132,Amendments.a1133,Amendments.a1134,Amendments.a1135,Amendments.a1136,Amendments.a1137,Amendments.a1138,Amendments.a1139,Amendments.a1140,Amendments.a1141,Amendments.a1142,Amendments.a1143,Amendments.a1144,Amendments.a1145,Amendments.a1146,Amendments.a1147,Amendments.a1148,Amendments.a1149,Amendments.a1150,Amendments.a1151]
def b1152 : List Amendment := [Amendments.a1152,Amendments.a1153,Amendments.a1154,Amendments.a1155,Amendments.a1156,Amendments.a1157,Amendments.a1158,Amendments.a1159,Amendments.a1160,Amendments.a1161,Amendments.a1162,Amendments.a1163,Amendments.a1164,Amendments.a1165,Amendments.a1166,Amendments.a1167,Amendments.a1168,Amendments.a1169,Amendments.a1170,Amendments.a1171,Amendments.a1172,Amendments.a1173,Amendments.a1174,Amendments.a1175,Amendments.a1176,Amendments.a1177,Amendments.a1178,Amendments.a1179,Amendments.a1180,Amendments.a1181,Amendments.a1182,Amendments.a1183,Amendments.a1184,Amendments.a1185,Amendments.a1186,Amendments.a1187,Amendments.a1188,Amendments.a1189,Amendments.a1190,Amendments.a1191,Amendments.a1192,Amendments.a1193,Amendments.a1194,Amendments.a1195,Amendments.a1196,Amendments.a1197,Amendments.a1198,Amendments.a1199,Amendments.a1200,Amendments.a1201,Amendments.a1202,Amendments.a1203,Amendments.a1204,Amendments.a1205,Amendments.a1206,Amendments.a1207,Amendments.a1208,Amendments.a1209,Amendments.a1210,Amendments.a1211]
def rows : List Amendment := [b0,b64,b128,b192,b256,b320,b384,b448,b512,b576,b640,b704,b768,b832,b896,b960,b1024,b1088,b1152].flatten
end Amendments
