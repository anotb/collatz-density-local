module

public import D37Layout


/-! The native entrance uses one rank-ten mask and three extensions.
The last extension retains the individual positions of its four blocks. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Header

open Finset CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 3000

def Sized (t r : ℕ) (w : BWord) : Prop :=
  w.length = t ∧ ones w = r

def Pair (F G : BWord → Prop) (w : BWord) : Prop :=
  ∃ u v, w = u ++ v ∧ F u ∧ G v

def Tail (w : BWord) : Prop :=
  ∃ e f g h : BWord, w = e ++ f ++ g ++ h ∧
    Sized 200 4 e ∧ Sized 227 4 f ∧ Sized 141 3 g ∧ Sized 175 4 h

def Shape (w : BWord) : Prop :=
  Pair (Pair (Pair (Sized 191 10) (Sized 302 12)) (Sized 471 13)) Tail w

theorem Tail.size {w : BWord} (hw : Tail w) : Sized 743 15 w := by
  obtain ⟨e,f,g,h,rfl,⟨el,eo⟩,⟨fl,fo⟩,⟨gl,go⟩,hl,ho⟩ := hw
  simp only [Sized, List.length_append, ones_append, el,eo,fl,fo,gl,go,hl,ho]
  decide

theorem Shape.prepend {w a : BWord} (hw : Shape w) (ha : a.length = 16050)
    (ho : ones a = 481) : LayoutBlocks (a ++ w) := by
  obtain ⟨v,t,rfl,⟨u,d,rfl,⟨b,c,rfl,⟨bl,bo⟩,cl,co⟩,dl,do'⟩,
    e,f,g,h,rfl,⟨el,eo⟩,⟨fl,fo⟩,⟨gl,go⟩,hl,hon⟩ := hw
  exact ⟨a,b,c,d,e,f,g,h,by simp only [List.append_assoc],
    ha,ho,bl,bo,cl,co,dl,do',el,eo,fl,fo,gl,go,hl,hon⟩

theorem Shape.size {w : BWord} (hw : Shape w) : Sized 1707 50 w := by
  obtain ⟨v,t,rfl,⟨u,d,rfl,⟨b,c,rfl,⟨bl,bo⟩,cl,co⟩,dl,do'⟩,tail⟩ := hw
  obtain ⟨tl,to'⟩ := tail.size
  simp only [Sized, List.length_append, ones_append, bl, bo, cl, co, dl, do', tl, to']
  decide

#print axioms Shape.prepend
#print axioms Shape.size

end CollatzLocal.Narrow.DensityRoute.Port.Header
end
