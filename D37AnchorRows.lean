module
public import D37AnchorRow0At609
public import D37AnchorRow0At765
public import D37AnchorRow0At921
public import D37AnchorRow0At1077
public import D37AnchorRow0At1233
public import D37AnchorRow0At1389
public import D37AnchorRow1At650
public import D37AnchorRow1At806
public import D37AnchorRow1At962
public import D37AnchorRow1At1118
public import D37AnchorRow1At1274
public import D37AnchorRow2At698
public import D37AnchorRow2At854
public import D37AnchorRow2At1010
public import D37AnchorRow2At1166
public import D37AnchorRow2At1322
public import D37AnchorRow3At740
public import D37AnchorRow3At896
public import D37AnchorRow3At1052
public import D37AnchorRow3At1208
public import D37AnchorRow3At1364
public import D37AnchorRow4At783
public import D37AnchorRow4At939
public import D37AnchorRow4At1095
public import D37AnchorRow4At1251
public import D37AnchorRow5At828
public import D37AnchorRow5At984
public import D37AnchorRow5At1140
public import D37AnchorRow5At1296
public import D37AnchorRow6At874
public import D37AnchorRow6At1030
public import D37AnchorRow6At1186
public import D37AnchorRow6At1342

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem row0 : block 0 609 783 :=
  (merge (r:=0) (i:=609) (m:=156) (n:=627) Row0At609
      (merge (r:=0) (i:=765) (m:=156) (n:=471) Row0At765
      (merge (r:=0) (i:=921) (m:=156) (n:=315) Row0At921
      (merge (r:=0) (i:=1077) (m:=156) (n:=159) Row0At1077
      (merge (r:=0) (i:=1233) (m:=156) (n:=3) Row0At1233
      Row0At1389)))))
#print axioms row0

theorem row1 : block 1 650 742 :=
  (merge (r:=1) (i:=650) (m:=156) (n:=586) Row1At650
      (merge (r:=1) (i:=806) (m:=156) (n:=430) Row1At806
      (merge (r:=1) (i:=962) (m:=156) (n:=274) Row1At962
      (merge (r:=1) (i:=1118) (m:=156) (n:=118) Row1At1118
      Row1At1274))))
#print axioms row1

theorem row2 : block 2 698 694 :=
  (merge (r:=2) (i:=698) (m:=156) (n:=538) Row2At698
      (merge (r:=2) (i:=854) (m:=156) (n:=382) Row2At854
      (merge (r:=2) (i:=1010) (m:=156) (n:=226) Row2At1010
      (merge (r:=2) (i:=1166) (m:=156) (n:=70) Row2At1166
      Row2At1322))))
#print axioms row2

theorem row3 : block 3 740 652 :=
  (merge (r:=3) (i:=740) (m:=156) (n:=496) Row3At740
      (merge (r:=3) (i:=896) (m:=156) (n:=340) Row3At896
      (merge (r:=3) (i:=1052) (m:=156) (n:=184) Row3At1052
      (merge (r:=3) (i:=1208) (m:=156) (n:=28) Row3At1208
      Row3At1364))))
#print axioms row3

theorem row4 : block 4 783 609 :=
  (merge (r:=4) (i:=783) (m:=156) (n:=453) Row4At783
      (merge (r:=4) (i:=939) (m:=156) (n:=297) Row4At939
      (merge (r:=4) (i:=1095) (m:=156) (n:=141) Row4At1095
      Row4At1251)))
#print axioms row4

theorem row5 : block 5 828 564 :=
  (merge (r:=5) (i:=828) (m:=156) (n:=408) Row5At828
      (merge (r:=5) (i:=984) (m:=156) (n:=252) Row5At984
      (merge (r:=5) (i:=1140) (m:=156) (n:=96) Row5At1140
      Row5At1296)))
#print axioms row5

theorem row6 : block 6 874 518 :=
  (merge (r:=6) (i:=874) (m:=156) (n:=362) Row6At874
      (merge (r:=6) (i:=1030) (m:=156) (n:=206) Row6At1030
      (merge (r:=6) (i:=1186) (m:=156) (n:=50) Row6At1186
      Row6At1342)))
#print axioms row6
end CollatzLocal.AnchorRaw
end
