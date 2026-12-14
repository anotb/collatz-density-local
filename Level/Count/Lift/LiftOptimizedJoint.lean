module

public import Level.Count.Lift.LiftBridge
public import Level.Count.Lift.LiftOptimizedCheckA
public import Level.Count.Lift.LiftOptimizedCheckB
public import Level.Count.Lift.LiftOptimizedCheckC

/-! Independent integer replay and arithmetic endpoint for the 398 bit schedule. -/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Optimized

private def coarse398 : List ℕ := [
    0, 0, 0, 0, 0, 0,
    claimsc006, claimsc007, claimsc008, claimsc009, claimsc010, claimsc011,
    claimsc012, claimsc013, claimsc014, claimsc015, claimsc016, claimsc017,
    claimsc018, claimsc019, claimsc020, claimsc021, claimsc022, claimsc023,
    claimsc024, claimsc025, claimsc026, claimsc027, claimsc028, claimsc029,
    claimsc030, claimsc031, claimsc032, claimsc033, claimsc034, claimsc035,
    claimsc036, claimsc037, claimsc038, claimsc039, claimsc040, claimsc041,
    claimsc042, claimsc043, claimsc044, claimsc045, claimsc046, claimsc047,
    claimsc048, claimsc049, claimsc050, claimsc051, claimsc052, claimsc053,
    claimsc054, claimsc055, claimsc056, claimsc057, claimsc058, claimsc059,
    claimsc060, claimsc061, claimsc062, claimsc063, claimsc064, claimsc065,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0]

private def fine398 : List ℕ := [
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    0, 0, 0, claimsf039, claimsf040, claimsf041,
    claimsf042, claimsf043, claimsf044, claimsf045, claimsf046, claimsf047,
    claimsf048, claimsf049, claimsf050, claimsf051, claimsf052, claimsf053,
    claimsf054, claimsf055, claimsf056, claimsf057, claimsf058, claimsf059,
    claimsf060, claimsf061, claimsf062, claimsf063, claimsf064, claimsf065,
    claimsf066, claimsf067, claimsf068, claimsf069, claimsf070, claimsf071,
    claimsf072, claimsf073, claimsf074, claimsf075, claimsf076, claimsf077,
    claimsf078, claimsf079, claimsf080, claimsf081, claimsf082, claimsf083,
    claimsf084, claimsf085, claimsf086, claimsf087, claimsf088, claimsf089,
    claimsf090, claimsf091, claimsf092, claimsf093, claimsf094, claimsf095,
    claimsf096, claimsf097, claimsf098, claimsf099, claimsf100, claimsf101,
    claimsf102, claimsf103, claimsf104, claimsf105, claimsf106, claimsf107,
    claimsf108, claimsf109, claimsf110, claimsf111, claimsf112, claimsf113,
    claimsf114, claimsf115, claimsf116, claimsf117, claimsf118, claimsf119,
    claimsf120, claimsf121, claimsf122, claimsf123, claimsf124, claimsf125,
    claimsf126, claimsf127, claimsf128, claimsf129, claimsf130, claimsf131,
    claimsf132, claimsf133, claimsf134, claimsf135, claimsf136, claimsf137,
    claimsf138, claimsf139, claimsf140, claimsf141, claimsf142, claimsf143,
    claimsf144, claimsf145, claimsf146, claimsf147, claimsf148, claimsf149,
    claimsf150, 0, claimsf152, 0, claimsf154, 0,
    claimsf156, 0, claimsf158, 0, claimsf160, 0,
    claimsf162, 0, claimsf164, 0, claimsf166, 0,
    claimsf168, 0, claimsf170, 0, claimsf172, 0,
    claimsf174, 0, claimsf176, 0, claimsf178, 0,
    claimsf180, 0, claimsf182]

private def rows398 (q k : ℕ) : ℕ :=
  (if q = 600 then coarse398 else fine398).getD k 0

private def line398 (q k : ℕ) : Prop :=
  size (rows398 q k) = 0 ∨
    (0 < k ∧ 6 ≤ k ∧ ∃ w, checkLine chart398 q k (rows398 q (k-1)) (rows398 q (k-2))
      (if q = 2400 then rows398 600 k else 0) (rows398 q k) w = true)

private theorem verified0 : Certified chart398 6 0 rows398 := by
  intro k hk q hq
  obtain rfl := Nat.eq_zero_of_le_zero hk
  rcases hq with rfl | rfl <;> exact .inl rfl

private theorem extend {k : ℕ} (h : Certified chart398 6 k rows398)
    (hc : line398 600 (k+1)) (hf : line398 2400 (k+1)) :
    Certified chart398 6 (k+1) rows398 := by
  intro j hj q hq
  rcases hj.eq_or_lt with rfl | hlt
  · rcases hq with rfl | rfl
    · exact hc
    exact hf
  exact h _ (Nat.le_of_lt_succ hlt) _ hq

private theorem verified1 : Certified chart398 6 1 rows398 :=
  extend (k := 0) verified0
    (.inl rfl)
    (.inl rfl)

private theorem verified2 : Certified chart398 6 2 rows398 :=
  extend (k := 1) verified1
    (.inl rfl)
    (.inl rfl)

private theorem verified3 : Certified chart398 6 3 rows398 :=
  extend (k := 2) verified2
    (.inl rfl)
    (.inl rfl)

private theorem verified4 : Certified chart398 6 4 rows398 :=
  extend (k := 3) verified3
    (.inl rfl)
    (.inl rfl)

private theorem verified5 : Certified chart398 6 5 rows398 :=
  extend (k := 4) verified4
    (.inl rfl)
    (.inl rfl)

private theorem verified6 : Certified chart398 6 6 rows398 :=
  extend (k := 5) verified5
    (.inr ⟨by decide, by decide, movesc006, acceptedc006⟩)
    (.inl rfl)

private theorem verified7 : Certified chart398 6 7 rows398 :=
  extend (k := 6) verified6
    (.inr ⟨by decide, by decide, movesc007, acceptedc007⟩)
    (.inl rfl)

private theorem verified8 : Certified chart398 6 8 rows398 :=
  extend (k := 7) verified7
    (.inr ⟨by decide, by decide, movesc008, acceptedc008⟩)
    (.inl rfl)

private theorem verified9 : Certified chart398 6 9 rows398 :=
  extend (k := 8) verified8
    (.inr ⟨by decide, by decide, movesc009, acceptedc009⟩)
    (.inl rfl)

private theorem verified10 : Certified chart398 6 10 rows398 :=
  extend (k := 9) verified9
    (.inr ⟨by decide, by decide, movesc010, acceptedc010⟩)
    (.inl rfl)

private theorem verified11 : Certified chart398 6 11 rows398 :=
  extend (k := 10) verified10
    (.inr ⟨by decide, by decide, movesc011, acceptedc011⟩)
    (.inl rfl)

private theorem verified12 : Certified chart398 6 12 rows398 :=
  extend (k := 11) verified11
    (.inr ⟨by decide, by decide, movesc012, acceptedc012⟩)
    (.inl rfl)

private theorem verified13 : Certified chart398 6 13 rows398 :=
  extend (k := 12) verified12
    (.inr ⟨by decide, by decide, movesc013, acceptedc013⟩)
    (.inl rfl)

private theorem verified14 : Certified chart398 6 14 rows398 :=
  extend (k := 13) verified13
    (.inr ⟨by decide, by decide, movesc014, acceptedc014⟩)
    (.inl rfl)

private theorem verified15 : Certified chart398 6 15 rows398 :=
  extend (k := 14) verified14
    (.inr ⟨by decide, by decide, movesc015, acceptedc015⟩)
    (.inl rfl)

private theorem verified16 : Certified chart398 6 16 rows398 :=
  extend (k := 15) verified15
    (.inr ⟨by decide, by decide, movesc016, acceptedc016⟩)
    (.inl rfl)

private theorem verified17 : Certified chart398 6 17 rows398 :=
  extend (k := 16) verified16
    (.inr ⟨by decide, by decide, movesc017, acceptedc017⟩)
    (.inl rfl)

private theorem verified18 : Certified chart398 6 18 rows398 :=
  extend (k := 17) verified17
    (.inr ⟨by decide, by decide, movesc018, acceptedc018⟩)
    (.inl rfl)

private theorem verified19 : Certified chart398 6 19 rows398 :=
  extend (k := 18) verified18
    (.inr ⟨by decide, by decide, movesc019, acceptedc019⟩)
    (.inl rfl)

private theorem verified20 : Certified chart398 6 20 rows398 :=
  extend (k := 19) verified19
    (.inr ⟨by decide, by decide, movesc020, acceptedc020⟩)
    (.inl rfl)

private theorem verified21 : Certified chart398 6 21 rows398 :=
  extend (k := 20) verified20
    (.inr ⟨by decide, by decide, movesc021, acceptedc021⟩)
    (.inl rfl)

private theorem verified22 : Certified chart398 6 22 rows398 :=
  extend (k := 21) verified21
    (.inr ⟨by decide, by decide, movesc022, acceptedc022⟩)
    (.inl rfl)

private theorem verified23 : Certified chart398 6 23 rows398 :=
  extend (k := 22) verified22
    (.inr ⟨by decide, by decide, movesc023, acceptedc023⟩)
    (.inl rfl)

private theorem verified24 : Certified chart398 6 24 rows398 :=
  extend (k := 23) verified23
    (.inr ⟨by decide, by decide, movesc024, acceptedc024⟩)
    (.inl rfl)

private theorem verified25 : Certified chart398 6 25 rows398 :=
  extend (k := 24) verified24
    (.inr ⟨by decide, by decide, movesc025, acceptedc025⟩)
    (.inl rfl)

private theorem verified26 : Certified chart398 6 26 rows398 :=
  extend (k := 25) verified25
    (.inr ⟨by decide, by decide, movesc026, acceptedc026⟩)
    (.inl rfl)

private theorem verified27 : Certified chart398 6 27 rows398 :=
  extend (k := 26) verified26
    (.inr ⟨by decide, by decide, movesc027, acceptedc027⟩)
    (.inl rfl)

private theorem verified28 : Certified chart398 6 28 rows398 :=
  extend (k := 27) verified27
    (.inr ⟨by decide, by decide, movesc028, acceptedc028⟩)
    (.inl rfl)

private theorem verified29 : Certified chart398 6 29 rows398 :=
  extend (k := 28) verified28
    (.inr ⟨by decide, by decide, movesc029, acceptedc029⟩)
    (.inl rfl)

private theorem verified30 : Certified chart398 6 30 rows398 :=
  extend (k := 29) verified29
    (.inr ⟨by decide, by decide, movesc030, acceptedc030⟩)
    (.inl rfl)

private theorem verified31 : Certified chart398 6 31 rows398 :=
  extend (k := 30) verified30
    (.inr ⟨by decide, by decide, movesc031, acceptedc031⟩)
    (.inl rfl)

private theorem verified32 : Certified chart398 6 32 rows398 :=
  extend (k := 31) verified31
    (.inr ⟨by decide, by decide, movesc032, acceptedc032⟩)
    (.inl rfl)

private theorem verified33 : Certified chart398 6 33 rows398 :=
  extend (k := 32) verified32
    (.inr ⟨by decide, by decide, movesc033, acceptedc033⟩)
    (.inl rfl)

private theorem verified34 : Certified chart398 6 34 rows398 :=
  extend (k := 33) verified33
    (.inr ⟨by decide, by decide, movesc034, acceptedc034⟩)
    (.inl rfl)

private theorem verified35 : Certified chart398 6 35 rows398 :=
  extend (k := 34) verified34
    (.inr ⟨by decide, by decide, movesc035, acceptedc035⟩)
    (.inl rfl)

private theorem verified36 : Certified chart398 6 36 rows398 :=
  extend (k := 35) verified35
    (.inr ⟨by decide, by decide, movesc036, acceptedc036⟩)
    (.inl rfl)

private theorem verified37 : Certified chart398 6 37 rows398 :=
  extend (k := 36) verified36
    (.inr ⟨by decide, by decide, movesc037, acceptedc037⟩)
    (.inl rfl)

private theorem verified38 : Certified chart398 6 38 rows398 :=
  extend (k := 37) verified37
    (.inr ⟨by decide, by decide, movesc038, acceptedc038⟩)
    (.inl rfl)

private theorem verified39 : Certified chart398 6 39 rows398 :=
  extend (k := 38) verified38
    (.inr ⟨by decide, by decide, movesc039, acceptedc039⟩)
    (.inr ⟨by decide, by decide, movesf039, acceptedf039⟩)

private theorem verified40 : Certified chart398 6 40 rows398 :=
  extend (k := 39) verified39
    (.inr ⟨by decide, by decide, movesc040, acceptedc040⟩)
    (.inr ⟨by decide, by decide, movesf040, acceptedf040⟩)

private theorem verified41 : Certified chart398 6 41 rows398 :=
  extend (k := 40) verified40
    (.inr ⟨by decide, by decide, movesc041, acceptedc041⟩)
    (.inr ⟨by decide, by decide, movesf041, acceptedf041⟩)

private theorem verified42 : Certified chart398 6 42 rows398 :=
  extend (k := 41) verified41
    (.inr ⟨by decide, by decide, movesc042, acceptedc042⟩)
    (.inr ⟨by decide, by decide, movesf042, acceptedf042⟩)

private theorem verified43 : Certified chart398 6 43 rows398 :=
  extend (k := 42) verified42
    (.inr ⟨by decide, by decide, movesc043, acceptedc043⟩)
    (.inr ⟨by decide, by decide, movesf043, acceptedf043⟩)

private theorem verified44 : Certified chart398 6 44 rows398 :=
  extend (k := 43) verified43
    (.inr ⟨by decide, by decide, movesc044, acceptedc044⟩)
    (.inr ⟨by decide, by decide, movesf044, acceptedf044⟩)

private theorem verified45 : Certified chart398 6 45 rows398 :=
  extend (k := 44) verified44
    (.inr ⟨by decide, by decide, movesc045, acceptedc045⟩)
    (.inr ⟨by decide, by decide, movesf045, acceptedf045⟩)

private theorem verified46 : Certified chart398 6 46 rows398 :=
  extend (k := 45) verified45
    (.inr ⟨by decide, by decide, movesc046, acceptedc046⟩)
    (.inr ⟨by decide, by decide, movesf046, acceptedf046⟩)

private theorem verified47 : Certified chart398 6 47 rows398 :=
  extend (k := 46) verified46
    (.inr ⟨by decide, by decide, movesc047, acceptedc047⟩)
    (.inr ⟨by decide, by decide, movesf047, acceptedf047⟩)

private theorem verified48 : Certified chart398 6 48 rows398 :=
  extend (k := 47) verified47
    (.inr ⟨by decide, by decide, movesc048, acceptedc048⟩)
    (.inr ⟨by decide, by decide, movesf048, acceptedf048⟩)

private theorem verified49 : Certified chart398 6 49 rows398 :=
  extend (k := 48) verified48
    (.inr ⟨by decide, by decide, movesc049, acceptedc049⟩)
    (.inr ⟨by decide, by decide, movesf049, acceptedf049⟩)

private theorem verified50 : Certified chart398 6 50 rows398 :=
  extend (k := 49) verified49
    (.inr ⟨by decide, by decide, movesc050, acceptedc050⟩)
    (.inr ⟨by decide, by decide, movesf050, acceptedf050⟩)

private theorem verified51 : Certified chart398 6 51 rows398 :=
  extend (k := 50) verified50
    (.inr ⟨by decide, by decide, movesc051, acceptedc051⟩)
    (.inr ⟨by decide, by decide, movesf051, acceptedf051⟩)

private theorem verified52 : Certified chart398 6 52 rows398 :=
  extend (k := 51) verified51
    (.inr ⟨by decide, by decide, movesc052, acceptedc052⟩)
    (.inr ⟨by decide, by decide, movesf052, acceptedf052⟩)

private theorem verified53 : Certified chart398 6 53 rows398 :=
  extend (k := 52) verified52
    (.inr ⟨by decide, by decide, movesc053, acceptedc053⟩)
    (.inr ⟨by decide, by decide, movesf053, acceptedf053⟩)

private theorem verified54 : Certified chart398 6 54 rows398 :=
  extend (k := 53) verified53
    (.inr ⟨by decide, by decide, movesc054, acceptedc054⟩)
    (.inr ⟨by decide, by decide, movesf054, acceptedf054⟩)

private theorem verified55 : Certified chart398 6 55 rows398 :=
  extend (k := 54) verified54
    (.inr ⟨by decide, by decide, movesc055, acceptedc055⟩)
    (.inr ⟨by decide, by decide, movesf055, acceptedf055⟩)

private theorem verified56 : Certified chart398 6 56 rows398 :=
  extend (k := 55) verified55
    (.inr ⟨by decide, by decide, movesc056, acceptedc056⟩)
    (.inr ⟨by decide, by decide, movesf056, acceptedf056⟩)

private theorem verified57 : Certified chart398 6 57 rows398 :=
  extend (k := 56) verified56
    (.inr ⟨by decide, by decide, movesc057, acceptedc057⟩)
    (.inr ⟨by decide, by decide, movesf057, acceptedf057⟩)

private theorem verified58 : Certified chart398 6 58 rows398 :=
  extend (k := 57) verified57
    (.inr ⟨by decide, by decide, movesc058, acceptedc058⟩)
    (.inr ⟨by decide, by decide, movesf058, acceptedf058⟩)

private theorem verified59 : Certified chart398 6 59 rows398 :=
  extend (k := 58) verified58
    (.inr ⟨by decide, by decide, movesc059, acceptedc059⟩)
    (.inr ⟨by decide, by decide, movesf059, acceptedf059⟩)

private theorem verified60 : Certified chart398 6 60 rows398 :=
  extend (k := 59) verified59
    (.inr ⟨by decide, by decide, movesc060, acceptedc060⟩)
    (.inr ⟨by decide, by decide, movesf060, acceptedf060⟩)

private theorem verified61 : Certified chart398 6 61 rows398 :=
  extend (k := 60) verified60
    (.inr ⟨by decide, by decide, movesc061, acceptedc061⟩)
    (.inr ⟨by decide, by decide, movesf061, acceptedf061⟩)

private theorem verified62 : Certified chart398 6 62 rows398 :=
  extend (k := 61) verified61
    (.inr ⟨by decide, by decide, movesc062, acceptedc062⟩)
    (.inr ⟨by decide, by decide, movesf062, acceptedf062⟩)

private theorem verified63 : Certified chart398 6 63 rows398 :=
  extend (k := 62) verified62
    (.inr ⟨by decide, by decide, movesc063, acceptedc063⟩)
    (.inr ⟨by decide, by decide, movesf063, acceptedf063⟩)

private theorem verified64 : Certified chart398 6 64 rows398 :=
  extend (k := 63) verified63
    (.inr ⟨by decide, by decide, movesc064, acceptedc064⟩)
    (.inr ⟨by decide, by decide, movesf064, acceptedf064⟩)

private theorem verified65 : Certified chart398 6 65 rows398 :=
  extend (k := 64) verified64
    (.inr ⟨by decide, by decide, movesc065, acceptedc065⟩)
    (.inr ⟨by decide, by decide, movesf065, acceptedf065⟩)

private theorem verified66 : Certified chart398 6 66 rows398 :=
  extend (k := 65) verified65
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf066, acceptedf066⟩)

private theorem verified67 : Certified chart398 6 67 rows398 :=
  extend (k := 66) verified66
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf067, acceptedf067⟩)

private theorem verified68 : Certified chart398 6 68 rows398 :=
  extend (k := 67) verified67
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf068, acceptedf068⟩)

private theorem verified69 : Certified chart398 6 69 rows398 :=
  extend (k := 68) verified68
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf069, acceptedf069⟩)

private theorem verified70 : Certified chart398 6 70 rows398 :=
  extend (k := 69) verified69
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf070, acceptedf070⟩)

private theorem verified71 : Certified chart398 6 71 rows398 :=
  extend (k := 70) verified70
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf071, acceptedf071⟩)

private theorem verified72 : Certified chart398 6 72 rows398 :=
  extend (k := 71) verified71
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf072, acceptedf072⟩)

private theorem verified73 : Certified chart398 6 73 rows398 :=
  extend (k := 72) verified72
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf073, acceptedf073⟩)

private theorem verified74 : Certified chart398 6 74 rows398 :=
  extend (k := 73) verified73
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf074, acceptedf074⟩)

private theorem verified75 : Certified chart398 6 75 rows398 :=
  extend (k := 74) verified74
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf075, acceptedf075⟩)

private theorem verified76 : Certified chart398 6 76 rows398 :=
  extend (k := 75) verified75
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf076, acceptedf076⟩)

private theorem verified77 : Certified chart398 6 77 rows398 :=
  extend (k := 76) verified76
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf077, acceptedf077⟩)

private theorem verified78 : Certified chart398 6 78 rows398 :=
  extend (k := 77) verified77
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf078, acceptedf078⟩)

private theorem verified79 : Certified chart398 6 79 rows398 :=
  extend (k := 78) verified78
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf079, acceptedf079⟩)

private theorem verified80 : Certified chart398 6 80 rows398 :=
  extend (k := 79) verified79
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf080, acceptedf080⟩)

private theorem verified81 : Certified chart398 6 81 rows398 :=
  extend (k := 80) verified80
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf081, acceptedf081⟩)

private theorem verified82 : Certified chart398 6 82 rows398 :=
  extend (k := 81) verified81
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf082, acceptedf082⟩)

private theorem verified83 : Certified chart398 6 83 rows398 :=
  extend (k := 82) verified82
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf083, acceptedf083⟩)

private theorem verified84 : Certified chart398 6 84 rows398 :=
  extend (k := 83) verified83
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf084, acceptedf084⟩)

private theorem verified85 : Certified chart398 6 85 rows398 :=
  extend (k := 84) verified84
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf085, acceptedf085⟩)

private theorem verified86 : Certified chart398 6 86 rows398 :=
  extend (k := 85) verified85
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf086, acceptedf086⟩)

private theorem verified87 : Certified chart398 6 87 rows398 :=
  extend (k := 86) verified86
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf087, acceptedf087⟩)

private theorem verified88 : Certified chart398 6 88 rows398 :=
  extend (k := 87) verified87
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf088, acceptedf088⟩)

private theorem verified89 : Certified chart398 6 89 rows398 :=
  extend (k := 88) verified88
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf089, acceptedf089⟩)

private theorem verified90 : Certified chart398 6 90 rows398 :=
  extend (k := 89) verified89
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf090, acceptedf090⟩)

private theorem verified91 : Certified chart398 6 91 rows398 :=
  extend (k := 90) verified90
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf091, acceptedf091⟩)

private theorem verified92 : Certified chart398 6 92 rows398 :=
  extend (k := 91) verified91
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf092, acceptedf092⟩)

private theorem verified93 : Certified chart398 6 93 rows398 :=
  extend (k := 92) verified92
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf093, acceptedf093⟩)

private theorem verified94 : Certified chart398 6 94 rows398 :=
  extend (k := 93) verified93
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf094, acceptedf094⟩)

private theorem verified95 : Certified chart398 6 95 rows398 :=
  extend (k := 94) verified94
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf095, acceptedf095⟩)

private theorem verified96 : Certified chart398 6 96 rows398 :=
  extend (k := 95) verified95
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf096, acceptedf096⟩)

private theorem verified97 : Certified chart398 6 97 rows398 :=
  extend (k := 96) verified96
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf097, acceptedf097⟩)

private theorem verified98 : Certified chart398 6 98 rows398 :=
  extend (k := 97) verified97
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf098, acceptedf098⟩)

private theorem verified99 : Certified chart398 6 99 rows398 :=
  extend (k := 98) verified98
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf099, acceptedf099⟩)

private theorem verified100 : Certified chart398 6 100 rows398 :=
  extend (k := 99) verified99
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf100, acceptedf100⟩)

private theorem verified101 : Certified chart398 6 101 rows398 :=
  extend (k := 100) verified100
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf101, acceptedf101⟩)

private theorem verified102 : Certified chart398 6 102 rows398 :=
  extend (k := 101) verified101
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf102, acceptedf102⟩)

private theorem verified103 : Certified chart398 6 103 rows398 :=
  extend (k := 102) verified102
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf103, acceptedf103⟩)

private theorem verified104 : Certified chart398 6 104 rows398 :=
  extend (k := 103) verified103
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf104, acceptedf104⟩)

private theorem verified105 : Certified chart398 6 105 rows398 :=
  extend (k := 104) verified104
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf105, acceptedf105⟩)

private theorem verified106 : Certified chart398 6 106 rows398 :=
  extend (k := 105) verified105
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf106, acceptedf106⟩)

private theorem verified107 : Certified chart398 6 107 rows398 :=
  extend (k := 106) verified106
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf107, acceptedf107⟩)

private theorem verified108 : Certified chart398 6 108 rows398 :=
  extend (k := 107) verified107
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf108, acceptedf108⟩)

private theorem verified109 : Certified chart398 6 109 rows398 :=
  extend (k := 108) verified108
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf109, acceptedf109⟩)

private theorem verified110 : Certified chart398 6 110 rows398 :=
  extend (k := 109) verified109
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf110, acceptedf110⟩)

private theorem verified111 : Certified chart398 6 111 rows398 :=
  extend (k := 110) verified110
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf111, acceptedf111⟩)

private theorem verified112 : Certified chart398 6 112 rows398 :=
  extend (k := 111) verified111
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf112, acceptedf112⟩)

private theorem verified113 : Certified chart398 6 113 rows398 :=
  extend (k := 112) verified112
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf113, acceptedf113⟩)

private theorem verified114 : Certified chart398 6 114 rows398 :=
  extend (k := 113) verified113
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf114, acceptedf114⟩)

private theorem verified115 : Certified chart398 6 115 rows398 :=
  extend (k := 114) verified114
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf115, acceptedf115⟩)

private theorem verified116 : Certified chart398 6 116 rows398 :=
  extend (k := 115) verified115
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf116, acceptedf116⟩)

private theorem verified117 : Certified chart398 6 117 rows398 :=
  extend (k := 116) verified116
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf117, acceptedf117⟩)

private theorem verified118 : Certified chart398 6 118 rows398 :=
  extend (k := 117) verified117
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf118, acceptedf118⟩)

private theorem verified119 : Certified chart398 6 119 rows398 :=
  extend (k := 118) verified118
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf119, acceptedf119⟩)

private theorem verified120 : Certified chart398 6 120 rows398 :=
  extend (k := 119) verified119
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf120, acceptedf120⟩)

private theorem verified121 : Certified chart398 6 121 rows398 :=
  extend (k := 120) verified120
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf121, acceptedf121⟩)

private theorem verified122 : Certified chart398 6 122 rows398 :=
  extend (k := 121) verified121
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf122, acceptedf122⟩)

private theorem verified123 : Certified chart398 6 123 rows398 :=
  extend (k := 122) verified122
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf123, acceptedf123⟩)

private theorem verified124 : Certified chart398 6 124 rows398 :=
  extend (k := 123) verified123
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf124, acceptedf124⟩)

private theorem verified125 : Certified chart398 6 125 rows398 :=
  extend (k := 124) verified124
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf125, acceptedf125⟩)

private theorem verified126 : Certified chart398 6 126 rows398 :=
  extend (k := 125) verified125
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf126, acceptedf126⟩)

private theorem verified127 : Certified chart398 6 127 rows398 :=
  extend (k := 126) verified126
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf127, acceptedf127⟩)

private theorem verified128 : Certified chart398 6 128 rows398 :=
  extend (k := 127) verified127
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf128, acceptedf128⟩)

private theorem verified129 : Certified chart398 6 129 rows398 :=
  extend (k := 128) verified128
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf129, acceptedf129⟩)

private theorem verified130 : Certified chart398 6 130 rows398 :=
  extend (k := 129) verified129
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf130, acceptedf130⟩)

private theorem verified131 : Certified chart398 6 131 rows398 :=
  extend (k := 130) verified130
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf131, acceptedf131⟩)

private theorem verified132 : Certified chart398 6 132 rows398 :=
  extend (k := 131) verified131
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf132, acceptedf132⟩)

private theorem verified133 : Certified chart398 6 133 rows398 :=
  extend (k := 132) verified132
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf133, acceptedf133⟩)

private theorem verified134 : Certified chart398 6 134 rows398 :=
  extend (k := 133) verified133
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf134, acceptedf134⟩)

private theorem verified135 : Certified chart398 6 135 rows398 :=
  extend (k := 134) verified134
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf135, acceptedf135⟩)

private theorem verified136 : Certified chart398 6 136 rows398 :=
  extend (k := 135) verified135
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf136, acceptedf136⟩)

private theorem verified137 : Certified chart398 6 137 rows398 :=
  extend (k := 136) verified136
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf137, acceptedf137⟩)

private theorem verified138 : Certified chart398 6 138 rows398 :=
  extend (k := 137) verified137
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf138, acceptedf138⟩)

private theorem verified139 : Certified chart398 6 139 rows398 :=
  extend (k := 138) verified138
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf139, acceptedf139⟩)

private theorem verified140 : Certified chart398 6 140 rows398 :=
  extend (k := 139) verified139
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf140, acceptedf140⟩)

private theorem verified141 : Certified chart398 6 141 rows398 :=
  extend (k := 140) verified140
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf141, acceptedf141⟩)

private theorem verified142 : Certified chart398 6 142 rows398 :=
  extend (k := 141) verified141
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf142, acceptedf142⟩)

private theorem verified143 : Certified chart398 6 143 rows398 :=
  extend (k := 142) verified142
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf143, acceptedf143⟩)

private theorem verified144 : Certified chart398 6 144 rows398 :=
  extend (k := 143) verified143
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf144, acceptedf144⟩)

private theorem verified145 : Certified chart398 6 145 rows398 :=
  extend (k := 144) verified144
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf145, acceptedf145⟩)

private theorem verified146 : Certified chart398 6 146 rows398 :=
  extend (k := 145) verified145
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf146, acceptedf146⟩)

private theorem verified147 : Certified chart398 6 147 rows398 :=
  extend (k := 146) verified146
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf147, acceptedf147⟩)

private theorem verified148 : Certified chart398 6 148 rows398 :=
  extend (k := 147) verified147
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf148, acceptedf148⟩)

private theorem verified149 : Certified chart398 6 149 rows398 :=
  extend (k := 148) verified148
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf149, acceptedf149⟩)

private theorem verified150 : Certified chart398 6 150 rows398 :=
  extend (k := 149) verified149
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf150, acceptedf150⟩)

private theorem verified151 : Certified chart398 6 151 rows398 :=
  extend (k := 150) verified150
    (.inl rfl)
    (.inl rfl)

private theorem verified152 : Certified chart398 6 152 rows398 :=
  extend (k := 151) verified151
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf152, acceptedf152⟩)

private theorem verified153 : Certified chart398 6 153 rows398 :=
  extend (k := 152) verified152
    (.inl rfl)
    (.inl rfl)

private theorem verified154 : Certified chart398 6 154 rows398 :=
  extend (k := 153) verified153
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf154, acceptedf154⟩)

private theorem verified155 : Certified chart398 6 155 rows398 :=
  extend (k := 154) verified154
    (.inl rfl)
    (.inl rfl)

private theorem verified156 : Certified chart398 6 156 rows398 :=
  extend (k := 155) verified155
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf156, acceptedf156⟩)

private theorem verified157 : Certified chart398 6 157 rows398 :=
  extend (k := 156) verified156
    (.inl rfl)
    (.inl rfl)

private theorem verified158 : Certified chart398 6 158 rows398 :=
  extend (k := 157) verified157
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf158, acceptedf158⟩)

private theorem verified159 : Certified chart398 6 159 rows398 :=
  extend (k := 158) verified158
    (.inl rfl)
    (.inl rfl)

private theorem verified160 : Certified chart398 6 160 rows398 :=
  extend (k := 159) verified159
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf160, acceptedf160⟩)

private theorem verified161 : Certified chart398 6 161 rows398 :=
  extend (k := 160) verified160
    (.inl rfl)
    (.inl rfl)

private theorem verified162 : Certified chart398 6 162 rows398 :=
  extend (k := 161) verified161
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf162, acceptedf162⟩)

private theorem verified163 : Certified chart398 6 163 rows398 :=
  extend (k := 162) verified162
    (.inl rfl)
    (.inl rfl)

private theorem verified164 : Certified chart398 6 164 rows398 :=
  extend (k := 163) verified163
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf164, acceptedf164⟩)

private theorem verified165 : Certified chart398 6 165 rows398 :=
  extend (k := 164) verified164
    (.inl rfl)
    (.inl rfl)

private theorem verified166 : Certified chart398 6 166 rows398 :=
  extend (k := 165) verified165
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf166, acceptedf166⟩)

private theorem verified167 : Certified chart398 6 167 rows398 :=
  extend (k := 166) verified166
    (.inl rfl)
    (.inl rfl)

private theorem verified168 : Certified chart398 6 168 rows398 :=
  extend (k := 167) verified167
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf168, acceptedf168⟩)

private theorem verified169 : Certified chart398 6 169 rows398 :=
  extend (k := 168) verified168
    (.inl rfl)
    (.inl rfl)

private theorem verified170 : Certified chart398 6 170 rows398 :=
  extend (k := 169) verified169
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf170, acceptedf170⟩)

private theorem verified171 : Certified chart398 6 171 rows398 :=
  extend (k := 170) verified170
    (.inl rfl)
    (.inl rfl)

private theorem verified172 : Certified chart398 6 172 rows398 :=
  extend (k := 171) verified171
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf172, acceptedf172⟩)

private theorem verified173 : Certified chart398 6 173 rows398 :=
  extend (k := 172) verified172
    (.inl rfl)
    (.inl rfl)

private theorem verified174 : Certified chart398 6 174 rows398 :=
  extend (k := 173) verified173
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf174, acceptedf174⟩)

private theorem verified175 : Certified chart398 6 175 rows398 :=
  extend (k := 174) verified174
    (.inl rfl)
    (.inl rfl)

private theorem verified176 : Certified chart398 6 176 rows398 :=
  extend (k := 175) verified175
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf176, acceptedf176⟩)

private theorem verified177 : Certified chart398 6 177 rows398 :=
  extend (k := 176) verified176
    (.inl rfl)
    (.inl rfl)

private theorem verified178 : Certified chart398 6 178 rows398 :=
  extend (k := 177) verified177
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf178, acceptedf178⟩)

private theorem verified179 : Certified chart398 6 179 rows398 :=
  extend (k := 178) verified178
    (.inl rfl)
    (.inl rfl)

private theorem verified180 : Certified chart398 6 180 rows398 :=
  extend (k := 179) verified179
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf180, acceptedf180⟩)

private theorem verified181 : Certified chart398 6 181 rows398 :=
  extend (k := 180) verified180
    (.inl rfl)
    (.inl rfl)

private theorem verified182 : Certified chart398 6 182 rows398 :=
  extend (k := 181) verified181
    (.inl rfl)
    (.inr ⟨by decide, by decide, movesf182, acceptedf182⟩)

theorem audit398 : Audited chart398 6 182 2610 26083328 :=
  ⟨rows398, verified182, 0, by decide +kernel, by decide +kernel⟩

variable {G F : Finset ℕ}

/-- The arithmetic endpoint, using the initial density, the conditional
failure bound and the local expansion estimates. -/
theorem joint398_early (h0 : Deficit G 600 114 1122 90)
    (loss : LiftLoss G F 600 1800 512)
    (hc : Laws chart398 G 600) (hf : Laws chart398 F 2400) :
    Deficit F 2400 2402 313304 26083328 :=
  audit398.endpoint h0 (by decide) (by decide) loss hc hf

theorem joint398 (h0 : Deficit G 600 114 1122 90)
    (loss : LiftLoss G F 600 1800 512)
    (hc : Laws chart398 G 600) (hf : Laws chart398 F 2400) :
    Deficit F 2400 2402 313304 26083328 :=
  (joint398_early h0 loss hc hf).mono (by decide) (by decide) le_rfl

end CollatzLocal.Narrow.LiftReplay.Optimized
end
