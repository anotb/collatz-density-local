module
public import FanSeedRiseIndex

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Account
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

open Archive

theorem part0 : Receipt bank 0 9 28031523092992 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 0 (by decide))
        (one (F:=item1) bank 1 (by decide) rfl checked1))
      (Receipt.join
        (one (F:=item2) bank 2 (by decide) rfl checked2)
        (zero bank 3 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item4) bank 4 (by decide) rfl checked4)
        (one (F:=item5) bank 5 (by decide) rfl checked5))
      (Receipt.join
        (zero bank 6 (by decide))
        (Receipt.join
          (one (F:=item7) bank 7 (by decide) rfl checked7)
          (one (F:=item8) bank 8 (by decide) rfl checked8))))

theorem part1 : Receipt bank 9 9 28089196349760 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 9 (by decide))
        (one (F:=item10) bank 10 (by decide) rfl checked10))
      (Receipt.join
        (one (F:=item11) bank 11 (by decide) rfl checked11)
        (zero bank 12 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item13) bank 13 (by decide) rfl checked13)
        (one (F:=item14) bank 14 (by decide) rfl checked14))
      (Receipt.join
        (zero bank 15 (by decide))
        (Receipt.join
          (one (F:=item16) bank 16 (by decide) rfl checked16)
          (one (F:=item17) bank 17 (by decide) rfl checked17))))

theorem part2 : Receipt bank 18 9 35660531399552 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 18 (by decide))
        (one (F:=item19) bank 19 (by decide) rfl checked19))
      (Receipt.join
        (one (F:=item20) bank 20 (by decide) rfl checked20)
        (zero bank 21 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item22) bank 22 (by decide) rfl checked22)
        (one (F:=item23) bank 23 (by decide) rfl checked23))
      (Receipt.join
        (zero bank 24 (by decide))
        (Receipt.join
          (one (F:=item25) bank 25 (by decide) rfl checked25)
          (one (F:=item26) bank 26 (by decide) rfl checked26))))

theorem part3 : Receipt bank 27 9 21685493464960 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 27 (by decide))
        (one (F:=item28) bank 28 (by decide) rfl checked28))
      (Receipt.join
        (one (F:=item29) bank 29 (by decide) rfl checked29)
        (zero bank 30 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item31) bank 31 (by decide) rfl checked31)
        (one (F:=item32) bank 32 (by decide) rfl checked32))
      (Receipt.join
        (zero bank 33 (by decide))
        (Receipt.join
          (one (F:=item34) bank 34 (by decide) rfl checked34)
          (one (F:=item35) bank 35 (by decide) rfl checked35))))

theorem part4 : Receipt bank 36 9 32280651531776 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 36 (by decide))
        (one (F:=item37) bank 37 (by decide) rfl checked37))
      (Receipt.join
        (one (F:=item38) bank 38 (by decide) rfl checked38)
        (zero bank 39 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item40) bank 40 (by decide) rfl checked40)
        (one (F:=item41) bank 41 (by decide) rfl checked41))
      (Receipt.join
        (zero bank 42 (by decide))
        (Receipt.join
          (one (F:=item43) bank 43 (by decide) rfl checked43)
          (one (F:=item44) bank 44 (by decide) rfl checked44))))

theorem part5 : Receipt bank 45 9 21617483692256 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 45 (by decide))
        (one (F:=item46) bank 46 (by decide) rfl checked46))
      (Receipt.join
        (one (F:=item47) bank 47 (by decide) rfl checked47)
        (zero bank 48 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item49) bank 49 (by decide) rfl checked49)
        (one (F:=item50) bank 50 (by decide) rfl checked50))
      (Receipt.join
        (zero bank 51 (by decide))
        (Receipt.join
          (one (F:=item52) bank 52 (by decide) rfl checked52)
          (one (F:=item53) bank 53 (by decide) rfl checked53))))

theorem part6 : Receipt bank 54 9 25687356472960 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 54 (by decide))
        (one (F:=item55) bank 55 (by decide) rfl checked55))
      (Receipt.join
        (one (F:=item56) bank 56 (by decide) rfl checked56)
        (zero bank 57 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item58) bank 58 (by decide) rfl checked58)
        (one (F:=item59) bank 59 (by decide) rfl checked59))
      (Receipt.join
        (zero bank 60 (by decide))
        (Receipt.join
          (one (F:=item61) bank 61 (by decide) rfl checked61)
          (one (F:=item62) bank 62 (by decide) rfl checked62))))

theorem part7 : Receipt bank 63 9 30459682014656 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 63 (by decide))
        (one (F:=item64) bank 64 (by decide) rfl checked64))
      (Receipt.join
        (one (F:=item65) bank 65 (by decide) rfl checked65)
        (zero bank 66 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item67) bank 67 (by decide) rfl checked67)
        (one (F:=item68) bank 68 (by decide) rfl checked68))
      (Receipt.join
        (zero bank 69 (by decide))
        (Receipt.join
          (one (F:=item70) bank 70 (by decide) rfl checked70)
          (one (F:=item71) bank 71 (by decide) rfl checked71))))

theorem part8 : Receipt bank 72 9 31686488784256 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 72 (by decide))
        (one (F:=item73) bank 73 (by decide) rfl checked73))
      (Receipt.join
        (one (F:=item74) bank 74 (by decide) rfl checked74)
        (zero bank 75 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item76) bank 76 (by decide) rfl checked76)
        (one (F:=item77) bank 77 (by decide) rfl checked77))
      (Receipt.join
        (zero bank 78 (by decide))
        (Receipt.join
          (one (F:=item79) bank 79 (by decide) rfl checked79)
          (one (F:=item80) bank 80 (by decide) rfl checked80))))

theorem part9 : Receipt bank 81 9 21778192918464 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 81 (by decide))
        (one (F:=item82) bank 82 (by decide) rfl checked82))
      (Receipt.join
        (one (F:=item83) bank 83 (by decide) rfl checked83)
        (zero bank 84 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item85) bank 85 (by decide) rfl checked85)
        (one (F:=item86) bank 86 (by decide) rfl checked86))
      (Receipt.join
        (zero bank 87 (by decide))
        (Receipt.join
          (one (F:=item88) bank 88 (by decide) rfl checked88)
          (one (F:=item89) bank 89 (by decide) rfl checked89))))

theorem part10 : Receipt bank 90 9 35779422095520 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 90 (by decide))
        (one (F:=item91) bank 91 (by decide) rfl checked91))
      (Receipt.join
        (one (F:=item92) bank 92 (by decide) rfl checked92)
        (zero bank 93 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item94) bank 94 (by decide) rfl checked94)
        (one (F:=item95) bank 95 (by decide) rfl checked95))
      (Receipt.join
        (zero bank 96 (by decide))
        (Receipt.join
          (one (F:=item97) bank 97 (by decide) rfl checked97)
          (one (F:=item98) bank 98 (by decide) rfl checked98))))

theorem part11 : Receipt bank 99 9 49097857065184 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 99 (by decide))
        (one (F:=item100) bank 100 (by decide) rfl checked100))
      (Receipt.join
        (one (F:=item101) bank 101 (by decide) rfl checked101)
        (zero bank 102 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item103) bank 103 (by decide) rfl checked103)
        (one (F:=item104) bank 104 (by decide) rfl checked104))
      (Receipt.join
        (zero bank 105 (by decide))
        (Receipt.join
          (one (F:=item106) bank 106 (by decide) rfl checked106)
          (one (F:=item107) bank 107 (by decide) rfl checked107))))

theorem part12 : Receipt bank 108 9 20444240153984 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 108 (by decide))
        (one (F:=item109) bank 109 (by decide) rfl checked109))
      (Receipt.join
        (one (F:=item110) bank 110 (by decide) rfl checked110)
        (zero bank 111 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item112) bank 112 (by decide) rfl checked112)
        (one (F:=item113) bank 113 (by decide) rfl checked113))
      (Receipt.join
        (zero bank 114 (by decide))
        (Receipt.join
          (one (F:=item115) bank 115 (by decide) rfl checked115)
          (one (F:=item116) bank 116 (by decide) rfl checked116))))

theorem part13 : Receipt bank 117 9 46382402825024 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 117 (by decide))
        (one (F:=item118) bank 118 (by decide) rfl checked118))
      (Receipt.join
        (one (F:=item119) bank 119 (by decide) rfl checked119)
        (zero bank 120 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item121) bank 121 (by decide) rfl checked121)
        (one (F:=item122) bank 122 (by decide) rfl checked122))
      (Receipt.join
        (zero bank 123 (by decide))
        (Receipt.join
          (one (F:=item124) bank 124 (by decide) rfl checked124)
          (one (F:=item125) bank 125 (by decide) rfl checked125))))

theorem part14 : Receipt bank 126 9 23661390079360 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 126 (by decide))
        (one (F:=item127) bank 127 (by decide) rfl checked127))
      (Receipt.join
        (one (F:=item128) bank 128 (by decide) rfl checked128)
        (zero bank 129 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item130) bank 130 (by decide) rfl checked130)
        (one (F:=item131) bank 131 (by decide) rfl checked131))
      (Receipt.join
        (zero bank 132 (by decide))
        (Receipt.join
          (one (F:=item133) bank 133 (by decide) rfl checked133)
          (one (F:=item134) bank 134 (by decide) rfl checked134))))

theorem part15 : Receipt bank 135 9 28377557446720 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 135 (by decide))
        (one (F:=item136) bank 136 (by decide) rfl checked136))
      (Receipt.join
        (one (F:=item137) bank 137 (by decide) rfl checked137)
        (zero bank 138 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item139) bank 139 (by decide) rfl checked139)
        (one (F:=item140) bank 140 (by decide) rfl checked140))
      (Receipt.join
        (zero bank 141 (by decide))
        (Receipt.join
          (one (F:=item142) bank 142 (by decide) rfl checked142)
          (one (F:=item143) bank 143 (by decide) rfl checked143))))

theorem part16 : Receipt bank 144 9 41606898805856 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 144 (by decide))
        (one (F:=item145) bank 145 (by decide) rfl checked145))
      (Receipt.join
        (one (F:=item146) bank 146 (by decide) rfl checked146)
        (zero bank 147 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item148) bank 148 (by decide) rfl checked148)
        (one (F:=item149) bank 149 (by decide) rfl checked149))
      (Receipt.join
        (zero bank 150 (by decide))
        (Receipt.join
          (one (F:=item151) bank 151 (by decide) rfl checked151)
          (one (F:=item152) bank 152 (by decide) rfl checked152))))

theorem part17 : Receipt bank 153 9 43991511098496 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 153 (by decide))
        (one (F:=item154) bank 154 (by decide) rfl checked154))
      (Receipt.join
        (one (F:=item155) bank 155 (by decide) rfl checked155)
        (zero bank 156 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item157) bank 157 (by decide) rfl checked157)
        (one (F:=item158) bank 158 (by decide) rfl checked158))
      (Receipt.join
        (zero bank 159 (by decide))
        (Receipt.join
          (one (F:=item160) bank 160 (by decide) rfl checked160)
          (one (F:=item161) bank 161 (by decide) rfl checked161))))

theorem part18 : Receipt bank 162 9 27842993377024 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 162 (by decide))
        (one (F:=item163) bank 163 (by decide) rfl checked163))
      (Receipt.join
        (one (F:=item164) bank 164 (by decide) rfl checked164)
        (zero bank 165 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item166) bank 166 (by decide) rfl checked166)
        (one (F:=item167) bank 167 (by decide) rfl checked167))
      (Receipt.join
        (zero bank 168 (by decide))
        (Receipt.join
          (one (F:=item169) bank 169 (by decide) rfl checked169)
          (one (F:=item170) bank 170 (by decide) rfl checked170))))

theorem part19 : Receipt bank 171 9 34820165857056 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 171 (by decide))
        (one (F:=item172) bank 172 (by decide) rfl checked172))
      (Receipt.join
        (one (F:=item173) bank 173 (by decide) rfl checked173)
        (zero bank 174 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item175) bank 175 (by decide) rfl checked175)
        (one (F:=item176) bank 176 (by decide) rfl checked176))
      (Receipt.join
        (zero bank 177 (by decide))
        (Receipt.join
          (one (F:=item178) bank 178 (by decide) rfl checked178)
          (one (F:=item179) bank 179 (by decide) rfl checked179))))

theorem part20 : Receipt bank 180 9 49462127836928 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 180 (by decide))
        (one (F:=item181) bank 181 (by decide) rfl checked181))
      (Receipt.join
        (one (F:=item182) bank 182 (by decide) rfl checked182)
        (zero bank 183 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item184) bank 184 (by decide) rfl checked184)
        (one (F:=item185) bank 185 (by decide) rfl checked185))
      (Receipt.join
        (zero bank 186 (by decide))
        (Receipt.join
          (one (F:=item187) bank 187 (by decide) rfl checked187)
          (one (F:=item188) bank 188 (by decide) rfl checked188))))

theorem part21 : Receipt bank 189 9 22333582146240 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 189 (by decide))
        (one (F:=item190) bank 190 (by decide) rfl checked190))
      (Receipt.join
        (one (F:=item191) bank 191 (by decide) rfl checked191)
        (zero bank 192 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item193) bank 193 (by decide) rfl checked193)
        (one (F:=item194) bank 194 (by decide) rfl checked194))
      (Receipt.join
        (zero bank 195 (by decide))
        (Receipt.join
          (one (F:=item196) bank 196 (by decide) rfl checked196)
          (one (F:=item197) bank 197 (by decide) rfl checked197))))

theorem part22 : Receipt bank 198 9 41211076396832 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 198 (by decide))
        (one (F:=item199) bank 199 (by decide) rfl checked199))
      (Receipt.join
        (one (F:=item200) bank 200 (by decide) rfl checked200)
        (zero bank 201 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item202) bank 202 (by decide) rfl checked202)
        (one (F:=item203) bank 203 (by decide) rfl checked203))
      (Receipt.join
        (zero bank 204 (by decide))
        (Receipt.join
          (one (F:=item205) bank 205 (by decide) rfl checked205)
          (one (F:=item206) bank 206 (by decide) rfl checked206))))

theorem part23 : Receipt bank 207 9 25134313765504 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 207 (by decide))
        (one (F:=item208) bank 208 (by decide) rfl checked208))
      (Receipt.join
        (one (F:=item209) bank 209 (by decide) rfl checked209)
        (zero bank 210 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item211) bank 211 (by decide) rfl checked211)
        (one (F:=item212) bank 212 (by decide) rfl checked212))
      (Receipt.join
        (zero bank 213 (by decide))
        (Receipt.join
          (one (F:=item214) bank 214 (by decide) rfl checked214)
          (one (F:=item215) bank 215 (by decide) rfl checked215))))

theorem part24 : Receipt bank 216 9 25614252377472 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 216 (by decide))
        (one (F:=item217) bank 217 (by decide) rfl checked217))
      (Receipt.join
        (one (F:=item218) bank 218 (by decide) rfl checked218)
        (zero bank 219 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item220) bank 220 (by decide) rfl checked220)
        (one (F:=item221) bank 221 (by decide) rfl checked221))
      (Receipt.join
        (zero bank 222 (by decide))
        (Receipt.join
          (one (F:=item223) bank 223 (by decide) rfl checked223)
          (one (F:=item224) bank 224 (by decide) rfl checked224))))

theorem part25 : Receipt bank 225 9 32544665335680 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 225 (by decide))
        (one (F:=item226) bank 226 (by decide) rfl checked226))
      (Receipt.join
        (one (F:=item227) bank 227 (by decide) rfl checked227)
        (zero bank 228 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item229) bank 229 (by decide) rfl checked229)
        (one (F:=item230) bank 230 (by decide) rfl checked230))
      (Receipt.join
        (zero bank 231 (by decide))
        (Receipt.join
          (one (F:=item232) bank 232 (by decide) rfl checked232)
          (one (F:=item233) bank 233 (by decide) rfl checked233))))

theorem part26 : Receipt bank 234 9 54543997683136 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (zero bank 234 (by decide))
        (one (F:=item235) bank 235 (by decide) rfl checked235))
      (Receipt.join
        (one (F:=item236) bank 236 (by decide) rfl checked236)
        (zero bank 237 (by decide))))
    (Receipt.join
      (Receipt.join
        (one (F:=item238) bank 238 (by decide) rfl checked238)
        (one (F:=item239) bank 239 (by decide) rfl checked239))
      (Receipt.join
        (zero bank 240 (by decide))
        (Receipt.join
          (one (F:=item241) bank 241 (by decide) rfl checked241)
          (one (F:=item242) bank 242 (by decide) rfl checked242))))

theorem aggregate : Receipt bank 0 243 879825054067648 :=
  Receipt.join
    (Receipt.join
      (Receipt.join
        (Receipt.join
          (part0)
          (Receipt.join
            (part1)
            (part2)))
        (Receipt.join
          (part3)
          (Receipt.join
            (part4)
            (part5))))
      (Receipt.join
        (Receipt.join
          (part6)
          (Receipt.join
            (part7)
            (part8)))
        (Receipt.join
          (Receipt.join
            (part9)
            (part10))
          (Receipt.join
            (part11)
            (part12)))))
    (Receipt.join
      (Receipt.join
        (Receipt.join
          (part13)
          (Receipt.join
            (part14)
            (part15)))
        (Receipt.join
          (Receipt.join
            (part16)
            (part17))
          (Receipt.join
            (part18)
            (part19))))
      (Receipt.join
        (Receipt.join
          (part20)
          (Receipt.join
            (part21)
            (part22)))
        (Receipt.join
          (Receipt.join
            (part23)
            (part24))
          (Receipt.join
            (part25)
            (part26)))))
#print axioms aggregate

end CollatzLocal.Frugal.Rise.Gain.Books.Account
end
