module

public import PrismProofs.Seven.Cert.Tree
public import PrismProofs.Seven.Cert.Data.PositivePole
public import PrismProofs.Seven.Cert.Data.PositiveZero
public import PrismProofs.Seven.Cert.Data.PositiveOne
public import PrismProofs.Seven.Cert.Data.PositiveTwo
public import PrismProofs.Seven.Cert.Data.PositiveThree
public import PrismProofs.Seven.Cert.Data.NegativePole
public import PrismProofs.Seven.Cert.Data.NegativeZero
public import PrismProofs.Seven.Cert.Data.NegativeOne
public import PrismProofs.Seven.Cert.Data.NegativeTwo
public import PrismProofs.Seven.Cert.Data.NegativeThree

@[expose] public section

namespace Seven.Cert.Data

theorem solvedPositivePole (ha : Analytic) : Solves false .pole full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositivePole1 cellPositivePole1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellPositivePole2 cellPositivePole2_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellPositivePole3 cellPositivePole3_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,4⟩,⟨1,2,2⟩⟩) .z
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,4⟩,⟨2,3,4⟩⟩) .x
  (Tree.sound ha cellPositivePole4 cellPositivePole4_ok)
  (Tree.sound ha cellPositivePole5 cellPositivePole5_ok))
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,4⟩,⟨3,4,4⟩⟩) .x
  (join (B := ⟨⟨2,3,8⟩,⟨1,2,4⟩,⟨3,4,4⟩⟩) .y
  (Tree.sound ha cellPositivePole6 cellPositivePole6_ok)
  (Tree.sound ha cellPositivePole7 cellPositivePole7_ok))
  (Tree.sound ha cellPositivePole8 cellPositivePole8_ok))))))
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositivePole9 cellPositivePole9_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (join (B := ⟨⟨0,1,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellPositivePole10 cellPositivePole10_ok)
  (Tree.sound ha cellPositivePole11 cellPositivePole11_ok))
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (join (B := ⟨⟨1,2,4⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩) .z
  (join (B := ⟨⟨1,2,4⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩) .x
  (Tree.sound ha cellPositivePole12 cellPositivePole12_ok)
  (join (B := ⟨⟨3,4,8⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩) .y
  (join (B := ⟨⟨3,4,8⟩,⟨4,5,8⟩,⟨2,3,4⟩⟩) .z
  (join (B := ⟨⟨3,4,8⟩,⟨4,5,8⟩,⟨4,5,8⟩⟩) .x
  (join (B := ⟨⟨6,7,16⟩,⟨4,5,8⟩,⟨4,5,8⟩⟩) .y
  (join (B := ⟨⟨6,7,16⟩,⟨8,9,16⟩,⟨4,5,8⟩⟩) .z
  (Tree.sound ha cellPositivePole13 cellPositivePole13_ok)
  (join (B := ⟨⟨6,7,16⟩,⟨8,9,16⟩,⟨9,10,16⟩⟩) .x
  (Tree.sound ha cellPositivePole14 cellPositivePole14_ok)
  (Tree.sound ha cellPositivePole15 cellPositivePole15_ok)))
  (join (B := ⟨⟨6,7,16⟩,⟨9,10,16⟩,⟨4,5,8⟩⟩) .z
  (Tree.sound ha cellPositivePole16 cellPositivePole16_ok)
  (join (B := ⟨⟨6,7,16⟩,⟨9,10,16⟩,⟨9,10,16⟩⟩) .x
  (Tree.sound ha cellPositivePole17 cellPositivePole17_ok)
  (join (B := ⟨⟨13,14,32⟩,⟨9,10,16⟩,⟨9,10,16⟩⟩) .y
  (join (B := ⟨⟨13,14,32⟩,⟨18,19,32⟩,⟨9,10,16⟩⟩) .z
  (join (B := ⟨⟨13,14,32⟩,⟨18,19,32⟩,⟨18,19,32⟩⟩) .x
  (join (B := ⟨⟨26,27,64⟩,⟨18,19,32⟩,⟨18,19,32⟩⟩) .y
  (join (B := ⟨⟨26,27,64⟩,⟨36,37,64⟩,⟨18,19,32⟩⟩) .z
  (Tree.sound ha cellPositivePole18 cellPositivePole18_ok)
  (join (B := ⟨⟨26,27,64⟩,⟨36,37,64⟩,⟨37,38,64⟩⟩) .x
  (Tree.sound ha cellPositivePole19 cellPositivePole19_ok)
  (join (B := ⟨⟨53,54,128⟩,⟨36,37,64⟩,⟨37,38,64⟩⟩) .y
  (Tree.sound ha cellPositivePole20 cellPositivePole20_ok)
  (join (B := ⟨⟨53,54,128⟩,⟨73,74,128⟩,⟨37,38,64⟩⟩) .z
  (join (B := ⟨⟨53,54,128⟩,⟨73,74,128⟩,⟨74,75,128⟩⟩) .x
  (Tree.sound ha cellPositivePole21 cellPositivePole21_ok)
  (join (B := ⟨⟨107,108,256⟩,⟨73,74,128⟩,⟨74,75,128⟩⟩) .y
  (Tree.sound ha cellPositivePole22 cellPositivePole22_ok)
  (join (B := ⟨⟨107,108,256⟩,⟨147,148,256⟩,⟨74,75,128⟩⟩) .z
  (join (B := ⟨⟨107,108,256⟩,⟨147,148,256⟩,⟨148,149,256⟩⟩) .x
  (Tree.sound ha cellPositivePole23 cellPositivePole23_ok)
  (join (B := ⟨⟨215,216,512⟩,⟨147,148,256⟩,⟨148,149,256⟩⟩) .y
  (Tree.sound ha cellPositivePole24 cellPositivePole24_ok)
  (Tree.sound ha cellPositivePole25 cellPositivePole25_ok)))
  (Tree.sound ha cellPositivePole26 cellPositivePole26_ok))))
  (Tree.sound ha cellPositivePole27 cellPositivePole27_ok)))))
  (join (B := ⟨⟨26,27,64⟩,⟨37,38,64⟩,⟨18,19,32⟩⟩) .z
  (Tree.sound ha cellPositivePole28 cellPositivePole28_ok)
  (join (B := ⟨⟨26,27,64⟩,⟨37,38,64⟩,⟨37,38,64⟩⟩) .x
  (Tree.sound ha cellPositivePole29 cellPositivePole29_ok)
  (join (B := ⟨⟨53,54,128⟩,⟨37,38,64⟩,⟨37,38,64⟩⟩) .y
  (join (B := ⟨⟨53,54,128⟩,⟨74,75,128⟩,⟨37,38,64⟩⟩) .z
  (join (B := ⟨⟨53,54,128⟩,⟨74,75,128⟩,⟨74,75,128⟩⟩) .x
  (Tree.sound ha cellPositivePole30 cellPositivePole30_ok)
  (join (B := ⟨⟨107,108,256⟩,⟨74,75,128⟩,⟨74,75,128⟩⟩) .y
  (join (B := ⟨⟨107,108,256⟩,⟨148,149,256⟩,⟨74,75,128⟩⟩) .z
  (join (B := ⟨⟨107,108,256⟩,⟨148,149,256⟩,⟨148,149,256⟩⟩) .x
  (Tree.sound ha cellPositivePole31 cellPositivePole31_ok)
  (join (B := ⟨⟨215,216,512⟩,⟨148,149,256⟩,⟨148,149,256⟩⟩) .y
  (join (B := ⟨⟨215,216,512⟩,⟨296,297,512⟩,⟨148,149,256⟩⟩) .z
  (join (B := ⟨⟨215,216,512⟩,⟨296,297,512⟩,⟨296,297,512⟩⟩) .x
  (join (B := ⟨⟨430,431,1024⟩,⟨296,297,512⟩,⟨296,297,512⟩⟩) .y
  (join (B := ⟨⟨430,431,1024⟩,⟨592,593,1024⟩,⟨296,297,512⟩⟩) .z
  (Tree.sound ha cellPositivePole32 cellPositivePole32_ok)
  (join (B := ⟨⟨430,431,1024⟩,⟨592,593,1024⟩,⟨593,594,1024⟩⟩) .x
  (Tree.sound ha cellPositivePole33 cellPositivePole33_ok)
  (join (B := ⟨⟨861,862,2048⟩,⟨592,593,1024⟩,⟨593,594,1024⟩⟩) .y
  (Tree.sound ha cellPositivePole34 cellPositivePole34_ok)
  (join (B := ⟨⟨861,862,2048⟩,⟨1185,1186,2048⟩,⟨593,594,1024⟩⟩) .z
  (join (B := ⟨⟨861,862,2048⟩,⟨1185,1186,2048⟩,⟨1186,1187,2048⟩⟩) .x
  (Tree.sound ha cellPositivePole35 cellPositivePole35_ok)
  (join (B := ⟨⟨1723,1724,4096⟩,⟨1185,1186,2048⟩,⟨1186,1187,2048⟩⟩) .y
  (Tree.sound ha cellPositivePole36 cellPositivePole36_ok)
  (join (B := ⟨⟨1723,1724,4096⟩,⟨2371,2372,4096⟩,⟨1186,1187,2048⟩⟩) .z
  (Tree.sound ha cellPositivePole37 cellPositivePole37_ok)
  (Tree.sound ha cellPositivePole38 cellPositivePole38_ok))))
  (Tree.sound ha cellPositivePole39 cellPositivePole39_ok)))))
  (join (B := ⟨⟨430,431,1024⟩,⟨593,594,1024⟩,⟨296,297,512⟩⟩) .z
  (Tree.sound ha cellPositivePole40 cellPositivePole40_ok)
  (join (B := ⟨⟨430,431,1024⟩,⟨593,594,1024⟩,⟨593,594,1024⟩⟩) .x
  (Tree.sound ha cellPositivePole41 cellPositivePole41_ok)
  (join (B := ⟨⟨861,862,2048⟩,⟨593,594,1024⟩,⟨593,594,1024⟩⟩) .y
  (join (B := ⟨⟨861,862,2048⟩,⟨1186,1187,2048⟩,⟨593,594,1024⟩⟩) .z
  (join (B := ⟨⟨861,862,2048⟩,⟨1186,1187,2048⟩,⟨1186,1187,2048⟩⟩) .x
  (Tree.sound ha cellPositivePole42 cellPositivePole42_ok)
  (join (B := ⟨⟨1723,1724,4096⟩,⟨1186,1187,2048⟩,⟨1186,1187,2048⟩⟩) .y
  (join (B := ⟨⟨1723,1724,4096⟩,⟨2372,2373,4096⟩,⟨1186,1187,2048⟩⟩) .z
  (join (B := ⟨⟨1723,1724,4096⟩,⟨2372,2373,4096⟩,⟨2372,2373,4096⟩⟩) .x
  (Tree.sound ha cellPositivePole43 cellPositivePole43_ok)
  (join (B := ⟨⟨3447,3448,8192⟩,⟨2372,2373,4096⟩,⟨2372,2373,4096⟩⟩) .y
  (join (B := ⟨⟨3447,3448,8192⟩,⟨4744,4745,8192⟩,⟨2372,2373,4096⟩⟩) .z
  (join (B := ⟨⟨3447,3448,8192⟩,⟨4744,4745,8192⟩,⟨4744,4745,8192⟩⟩) .x
  (join (B := ⟨⟨6894,6895,16384⟩,⟨4744,4745,8192⟩,⟨4744,4745,8192⟩⟩) .y
  (Tree.sound ha cellPositivePole44 cellPositivePole44_ok)
  (join (B := ⟨⟨6894,6895,16384⟩,⟨9489,9490,16384⟩,⟨4744,4745,8192⟩⟩) .z
  (Tree.sound ha cellPositivePole45 cellPositivePole45_ok)
  (join (B := ⟨⟨6894,6895,16384⟩,⟨9489,9490,16384⟩,⟨9489,9490,16384⟩⟩) .x
  (join (B := ⟨⟨13788,13789,32768⟩,⟨9489,9490,16384⟩,⟨9489,9490,16384⟩⟩) .y
  (join (B := ⟨⟨13788,13789,32768⟩,⟨18978,18979,32768⟩,⟨9489,9490,16384⟩⟩) .z
  (Tree.sound ha cellPositivePole46 cellPositivePole46_ok)
  (join (B := ⟨⟨13788,13789,32768⟩,⟨18978,18979,32768⟩,⟨18979,18980,32768⟩⟩) .x
  (Tree.sound ha cellPositivePole47 cellPositivePole47_ok)
  (Tree.sound ha cellPositivePole48 cellPositivePole48_ok)))
  (Tree.sound ha cellPositivePole49 cellPositivePole49_ok))
  (join (B := ⟨⟨13789,13790,32768⟩,⟨9489,9490,16384⟩,⟨9489,9490,16384⟩⟩) .y
  (join (B := ⟨⟨13789,13790,32768⟩,⟨18978,18979,32768⟩,⟨9489,9490,16384⟩⟩) .z
  (Tree.sound ha cellPositivePole50 cellPositivePole50_ok)
  (join (B := ⟨⟨13789,13790,32768⟩,⟨18978,18979,32768⟩,⟨18979,18980,32768⟩⟩) .x
  (join (B := ⟨⟨27578,27579,65536⟩,⟨18978,18979,32768⟩,⟨18979,18980,32768⟩⟩) .y
  (Tree.sound ha cellPositivePole51 cellPositivePole51_ok)
  (Tree.sound ha cellPositivePole52 cellPositivePole52_ok))
  (Tree.sound ha cellPositivePole53 cellPositivePole53_ok)))
  (Tree.sound ha cellPositivePole54 cellPositivePole54_ok)))))
  (Tree.sound ha cellPositivePole55 cellPositivePole55_ok))
  (join (B := ⟨⟨3447,3448,8192⟩,⟨4744,4745,8192⟩,⟨4745,4746,8192⟩⟩) .x
  (join (B := ⟨⟨6894,6895,16384⟩,⟨4744,4745,8192⟩,⟨4745,4746,8192⟩⟩) .y
  (Tree.sound ha cellPositivePole56 cellPositivePole56_ok)
  (Tree.sound ha cellPositivePole57 cellPositivePole57_ok))
  (Tree.sound ha cellPositivePole58 cellPositivePole58_ok)))
  (Tree.sound ha cellPositivePole59 cellPositivePole59_ok)))
  (Tree.sound ha cellPositivePole60 cellPositivePole60_ok))
  (Tree.sound ha cellPositivePole61 cellPositivePole61_ok)))
  (Tree.sound ha cellPositivePole62 cellPositivePole62_ok))
  (Tree.sound ha cellPositivePole63 cellPositivePole63_ok)))))
  (join (B := ⟨⟨431,432,1024⟩,⟨296,297,512⟩,⟨296,297,512⟩⟩) .y
  (join (B := ⟨⟨431,432,1024⟩,⟨592,593,1024⟩,⟨296,297,512⟩⟩) .z
  (Tree.sound ha cellPositivePole64 cellPositivePole64_ok)
  (Tree.sound ha cellPositivePole65 cellPositivePole65_ok))
  (Tree.sound ha cellPositivePole66 cellPositivePole66_ok)))
  (Tree.sound ha cellPositivePole67 cellPositivePole67_ok))
  (Tree.sound ha cellPositivePole68 cellPositivePole68_ok)))
  (Tree.sound ha cellPositivePole69 cellPositivePole69_ok))
  (Tree.sound ha cellPositivePole70 cellPositivePole70_ok)))
  (Tree.sound ha cellPositivePole71 cellPositivePole71_ok))
  (Tree.sound ha cellPositivePole72 cellPositivePole72_ok)))))
  (join (B := ⟨⟨27,28,64⟩,⟨18,19,32⟩,⟨18,19,32⟩⟩) .y
  (join (B := ⟨⟨27,28,64⟩,⟨36,37,64⟩,⟨18,19,32⟩⟩) .z
  (Tree.sound ha cellPositivePole73 cellPositivePole73_ok)
  (join (B := ⟨⟨27,28,64⟩,⟨36,37,64⟩,⟨37,38,64⟩⟩) .x
  (join (B := ⟨⟨54,55,128⟩,⟨36,37,64⟩,⟨37,38,64⟩⟩) .y
  (Tree.sound ha cellPositivePole74 cellPositivePole74_ok)
  (Tree.sound ha cellPositivePole75 cellPositivePole75_ok))
  (Tree.sound ha cellPositivePole76 cellPositivePole76_ok)))
  (Tree.sound ha cellPositivePole77 cellPositivePole77_ok)))
  (Tree.sound ha cellPositivePole78 cellPositivePole78_ok))
  (Tree.sound ha cellPositivePole79 cellPositivePole79_ok)))))
  (Tree.sound ha cellPositivePole80 cellPositivePole80_ok))
  (join (B := ⟨⟨3,4,8⟩,⟨4,5,8⟩,⟨5,6,8⟩⟩) .x
  (Tree.sound ha cellPositivePole81 cellPositivePole81_ok)
  (Tree.sound ha cellPositivePole82 cellPositivePole82_ok)))
  (Tree.sound ha cellPositivePole83 cellPositivePole83_ok)))
  (Tree.sound ha cellPositivePole84 cellPositivePole84_ok))
  (Tree.sound ha cellPositivePole85 cellPositivePole85_ok)))))
  (Tree.sound ha cellPositivePole86 cellPositivePole86_ok))

theorem solvedPositiveZero (ha : Analytic) : Solves false .zero full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositiveZero1 cellPositiveZero1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellPositiveZero2 cellPositiveZero2_ok)
  (Tree.sound ha cellPositiveZero3 cellPositiveZero3_ok)))
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositiveZero4 cellPositiveZero4_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellPositiveZero5 cellPositiveZero5_ok)
  (Tree.sound ha cellPositiveZero6 cellPositiveZero6_ok))))
  (Tree.sound ha cellPositiveZero7 cellPositiveZero7_ok))

theorem solvedPositiveOne (ha : Analytic) : Solves false .one full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositiveOne1 cellPositiveOne1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellPositiveOne2 cellPositiveOne2_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellPositiveOne3 cellPositiveOne3_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,4⟩,⟨1,2,2⟩⟩) .z
  (Tree.sound ha cellPositiveOne4 cellPositiveOne4_ok)
  (Tree.sound ha cellPositiveOne5 cellPositiveOne5_ok)))))
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositiveOne6 cellPositiveOne6_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellPositiveOne7 cellPositiveOne7_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (join (B := ⟨⟨1,2,4⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩) .z
  (join (B := ⟨⟨1,2,4⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩) .x
  (Tree.sound ha cellPositiveOne8 cellPositiveOne8_ok)
  (join (B := ⟨⟨3,4,8⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩) .y
  (join (B := ⟨⟨3,4,8⟩,⟨4,5,8⟩,⟨2,3,4⟩⟩) .z
  (join (B := ⟨⟨3,4,8⟩,⟨4,5,8⟩,⟨4,5,8⟩⟩) .x
  (Tree.sound ha cellPositiveOne9 cellPositiveOne9_ok)
  (Tree.sound ha cellPositiveOne10 cellPositiveOne10_ok))
  (Tree.sound ha cellPositiveOne11 cellPositiveOne11_ok))
  (Tree.sound ha cellPositiveOne12 cellPositiveOne12_ok)))
  (Tree.sound ha cellPositiveOne13 cellPositiveOne13_ok))
  (Tree.sound ha cellPositiveOne14 cellPositiveOne14_ok)))))
  (Tree.sound ha cellPositiveOne15 cellPositiveOne15_ok))

theorem solvedPositiveTwo (ha : Analytic) : Solves false .two full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositiveTwo1 cellPositiveTwo1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellPositiveTwo2 cellPositiveTwo2_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨0,1,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellPositiveTwo3 cellPositiveTwo3_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,4⟩,⟨1,2,2⟩⟩) .z
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,4⟩,⟨2,3,4⟩⟩) .x
  (Tree.sound ha cellPositiveTwo4 cellPositiveTwo4_ok)
  (join (B := ⟨⟨3,4,8⟩,⟨1,2,4⟩,⟨2,3,4⟩⟩) .y
  (Tree.sound ha cellPositiveTwo5 cellPositiveTwo5_ok)
  (join (B := ⟨⟨3,4,8⟩,⟨3,4,8⟩,⟨2,3,4⟩⟩) .z
  (Tree.sound ha cellPositiveTwo6 cellPositiveTwo6_ok)
  (Tree.sound ha cellPositiveTwo7 cellPositiveTwo7_ok))))
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,4⟩,⟨3,4,4⟩⟩) .x
  (join (B := ⟨⟨2,3,8⟩,⟨1,2,4⟩,⟨3,4,4⟩⟩) .y
  (Tree.sound ha cellPositiveTwo8 cellPositiveTwo8_ok)
  (Tree.sound ha cellPositiveTwo9 cellPositiveTwo9_ok))
  (Tree.sound ha cellPositiveTwo10 cellPositiveTwo10_ok))))))
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositiveTwo11 cellPositiveTwo11_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellPositiveTwo12 cellPositiveTwo12_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (join (B := ⟨⟨1,2,4⟩,⟨2,3,4⟩,⟨1,2,2⟩⟩) .z
  (join (B := ⟨⟨1,2,4⟩,⟨2,3,4⟩,⟨2,3,4⟩⟩) .x
  (Tree.sound ha cellPositiveTwo13 cellPositiveTwo13_ok)
  (Tree.sound ha cellPositiveTwo14 cellPositiveTwo14_ok))
  (Tree.sound ha cellPositiveTwo15 cellPositiveTwo15_ok))
  (Tree.sound ha cellPositiveTwo16 cellPositiveTwo16_ok)))))
  (Tree.sound ha cellPositiveTwo17 cellPositiveTwo17_ok))

theorem solvedPositiveThree (ha : Analytic) : Solves false .three full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellPositiveThree1 cellPositiveThree1_ok)
  (Tree.sound ha cellPositiveThree2 cellPositiveThree2_ok))
  (Tree.sound ha cellPositiveThree3 cellPositiveThree3_ok))
  (Tree.sound ha cellPositiveThree4 cellPositiveThree4_ok))

theorem solvedNegativePole (ha : Analytic) : Solves true .pole full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativePole1 cellNegativePole1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .x
  (Tree.sound ha cellNegativePole2 cellNegativePole2_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .y
  (Tree.sound ha cellNegativePole3 cellNegativePole3_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨0,1,2⟩⟩) .z
  (Tree.sound ha cellNegativePole4 cellNegativePole4_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩) .x
  (Tree.sound ha cellNegativePole5 cellNegativePole5_ok)
  (join (B := ⟨⟨3,4,8⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩) .y
  (Tree.sound ha cellNegativePole6 cellNegativePole6_ok)
  (join (B := ⟨⟨3,4,8⟩,⟨7,8,8⟩,⟨1,2,4⟩⟩) .z
  (Tree.sound ha cellNegativePole7 cellNegativePole7_ok)
  (Tree.sound ha cellNegativePole8 cellNegativePole8_ok)))))))
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellNegativePole9 cellNegativePole9_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellNegativePole10 cellNegativePole10_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩) .z
  (join (B := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩) .x
  (Tree.sound ha cellNegativePole11 cellNegativePole11_ok)
  (join (B := ⟨⟨3,4,8⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩) .y
  (Tree.sound ha cellNegativePole12 cellNegativePole12_ok)
  (Tree.sound ha cellNegativePole13 cellNegativePole13_ok)))
  (Tree.sound ha cellNegativePole14 cellNegativePole14_ok))))))
  (join (B := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativePole15 cellNegativePole15_ok)
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .x
  (join (B := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .y
  (Tree.sound ha cellNegativePole16 cellNegativePole16_ok)
  (join (B := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨0,1,2⟩⟩) .z
  (Tree.sound ha cellNegativePole17 cellNegativePole17_ok)
  (join (B := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩) .x
  (join (B := ⟨⟨4,5,8⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩) .y
  (Tree.sound ha cellNegativePole18 cellNegativePole18_ok)
  (Tree.sound ha cellNegativePole19 cellNegativePole19_ok))
  (Tree.sound ha cellNegativePole20 cellNegativePole20_ok))))
  (Tree.sound ha cellNegativePole21 cellNegativePole21_ok))
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (join (B := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellNegativePole22 cellNegativePole22_ok)
  (join (B := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩) .z
  (join (B := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩) .x
  (Tree.sound ha cellNegativePole23 cellNegativePole23_ok)
  (Tree.sound ha cellNegativePole24 cellNegativePole24_ok))
  (Tree.sound ha cellNegativePole25 cellNegativePole25_ok)))
  (Tree.sound ha cellNegativePole26 cellNegativePole26_ok)))))

theorem solvedNegativeZero (ha : Analytic) : Solves true .zero full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativeZero1 cellNegativeZero1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellNegativeZero2 cellNegativeZero2_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellNegativeZero3 cellNegativeZero3_ok)
  (Tree.sound ha cellNegativeZero4 cellNegativeZero4_ok))))
  (join (B := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativeZero5 cellNegativeZero5_ok)
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellNegativeZero6 cellNegativeZero6_ok)
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellNegativeZero7 cellNegativeZero7_ok)
  (Tree.sound ha cellNegativeZero8 cellNegativeZero8_ok)))))

theorem solvedNegativeOne (ha : Analytic) : Solves true .one full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativeOne1 cellNegativeOne1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .x
  (Tree.sound ha cellNegativeOne2 cellNegativeOne2_ok)
  (Tree.sound ha cellNegativeOne3 cellNegativeOne3_ok))
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellNegativeOne4 cellNegativeOne4_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellNegativeOne5 cellNegativeOne5_ok)
  (Tree.sound ha cellNegativeOne6 cellNegativeOne6_ok)))))
  (join (B := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativeOne7 cellNegativeOne7_ok)
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellNegativeOne8 cellNegativeOne8_ok)
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (join (B := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellNegativeOne9 cellNegativeOne9_ok)
  (Tree.sound ha cellNegativeOne10 cellNegativeOne10_ok))
  (Tree.sound ha cellNegativeOne11 cellNegativeOne11_ok)))))

theorem solvedNegativeTwo (ha : Analytic) : Solves true .two full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativeTwo1 cellNegativeTwo1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .x
  (Tree.sound ha cellNegativeTwo2 cellNegativeTwo2_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .y
  (Tree.sound ha cellNegativeTwo3 cellNegativeTwo3_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨0,1,2⟩⟩) .z
  (Tree.sound ha cellNegativeTwo4 cellNegativeTwo4_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩) .x
  (Tree.sound ha cellNegativeTwo5 cellNegativeTwo5_ok)
  (join (B := ⟨⟨3,4,8⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩) .y
  (join (B := ⟨⟨3,4,8⟩,⟨6,7,8⟩,⟨1,2,4⟩⟩) .z
  (Tree.sound ha cellNegativeTwo6 cellNegativeTwo6_ok)
  (Tree.sound ha cellNegativeTwo7 cellNegativeTwo7_ok))
  (join (B := ⟨⟨3,4,8⟩,⟨7,8,8⟩,⟨1,2,4⟩⟩) .z
  (join (B := ⟨⟨3,4,8⟩,⟨7,8,8⟩,⟨2,3,8⟩⟩) .x
  (join (B := ⟨⟨6,7,16⟩,⟨7,8,8⟩,⟨2,3,8⟩⟩) .y
  (Tree.sound ha cellNegativeTwo8 cellNegativeTwo8_ok)
  (Tree.sound ha cellNegativeTwo9 cellNegativeTwo9_ok))
  (join (B := ⟨⟨7,8,16⟩,⟨7,8,8⟩,⟨2,3,8⟩⟩) .y
  (Tree.sound ha cellNegativeTwo10 cellNegativeTwo10_ok)
  (Tree.sound ha cellNegativeTwo11 cellNegativeTwo11_ok)))
  (join (B := ⟨⟨3,4,8⟩,⟨7,8,8⟩,⟨3,4,8⟩⟩) .x
  (join (B := ⟨⟨6,7,16⟩,⟨7,8,8⟩,⟨3,4,8⟩⟩) .y
  (Tree.sound ha cellNegativeTwo12 cellNegativeTwo12_ok)
  (Tree.sound ha cellNegativeTwo13 cellNegativeTwo13_ok))
  (join (B := ⟨⟨7,8,16⟩,⟨7,8,8⟩,⟨3,4,8⟩⟩) .y
  (Tree.sound ha cellNegativeTwo14 cellNegativeTwo14_ok)
  (Tree.sound ha cellNegativeTwo15 cellNegativeTwo15_ok)))))))))
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellNegativeTwo16 cellNegativeTwo16_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellNegativeTwo17 cellNegativeTwo17_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨1,2,2⟩⟩) .z
  (join (B := ⟨⟨1,2,4⟩,⟨3,4,4⟩,⟨2,3,4⟩⟩) .x
  (Tree.sound ha cellNegativeTwo18 cellNegativeTwo18_ok)
  (Tree.sound ha cellNegativeTwo19 cellNegativeTwo19_ok))
  (Tree.sound ha cellNegativeTwo20 cellNegativeTwo20_ok))))))
  (join (B := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativeTwo21 cellNegativeTwo21_ok)
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .x
  (join (B := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .y
  (Tree.sound ha cellNegativeTwo22 cellNegativeTwo22_ok)
  (join (B := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨0,1,2⟩⟩) .z
  (Tree.sound ha cellNegativeTwo23 cellNegativeTwo23_ok)
  (join (B := ⟨⟨2,3,4⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩) .x
  (join (B := ⟨⟨4,5,8⟩,⟨3,4,4⟩,⟨1,2,4⟩⟩) .y
  (Tree.sound ha cellNegativeTwo24 cellNegativeTwo24_ok)
  (Tree.sound ha cellNegativeTwo25 cellNegativeTwo25_ok))
  (Tree.sound ha cellNegativeTwo26 cellNegativeTwo26_ok))))
  (Tree.sound ha cellNegativeTwo27 cellNegativeTwo27_ok))
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (join (B := ⟨⟨2,3,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellNegativeTwo28 cellNegativeTwo28_ok)
  (Tree.sound ha cellNegativeTwo29 cellNegativeTwo29_ok))
  (Tree.sound ha cellNegativeTwo30 cellNegativeTwo30_ok)))))

theorem solvedNegativeThree (ha : Analytic) : Solves true .three full :=
  (join (B := ⟨⟨0,1,1⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .x
  (join (B := ⟨⟨0,1,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativeThree1 cellNegativeThree1_ok)
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨0,1,2⟩⟩) .x
  (Tree.sound ha cellNegativeThree2 cellNegativeThree2_ok)
  (Tree.sound ha cellNegativeThree3 cellNegativeThree3_ok))
  (join (B := ⟨⟨0,1,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellNegativeThree4 cellNegativeThree4_ok)
  (join (B := ⟨⟨1,2,4⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .y
  (Tree.sound ha cellNegativeThree5 cellNegativeThree5_ok)
  (Tree.sound ha cellNegativeThree6 cellNegativeThree6_ok)))))
  (join (B := ⟨⟨1,2,2⟩,⟨0,1,1⟩,⟨0,1,1⟩⟩) .y
  (Tree.sound ha cellNegativeThree7 cellNegativeThree7_ok)
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨0,1,1⟩⟩) .z
  (Tree.sound ha cellNegativeThree8 cellNegativeThree8_ok)
  (join (B := ⟨⟨1,2,2⟩,⟨1,2,2⟩,⟨1,2,2⟩⟩) .x
  (Tree.sound ha cellNegativeThree9 cellNegativeThree9_ok)
  (Tree.sound ha cellNegativeThree10 cellNegativeThree10_ok)))))

theorem complete : Coverage := by
  intro neg r ha
  cases neg <;> cases r
  · exact solvedPositivePole ha
  · exact solvedPositiveZero ha
  · exact solvedPositiveOne ha
  · exact solvedPositiveTwo ha
  · exact solvedPositiveThree ha
  · exact solvedNegativePole ha
  · exact solvedNegativeZero ha
  · exact solvedNegativeOne ha
  · exact solvedNegativeTwo ha
  · exact solvedNegativeThree ha

end Seven.Cert.Data
