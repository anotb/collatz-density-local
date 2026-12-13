module

public import Level.Header.Book
public import Level.Header.Low1
public import Level.Header.Low2
public import Level.Header.Low3
public import Level.Header.Top1
public import Level.Header.Top2
public import Level.Header.Top3
public import Level.Header.Top4
public import Level.Header.Top5
public import Level.Header.Top6
public import Level.Header.Top7
public import Level.Header.Top8
public import Level.Header.Top9
public import Level.Header.Top10
public import Level.Header.Top11
public import Level.Header.Top12
public import Level.Header.Top13
public import Level.Header.Top14
public import Level.Header.Top15

/-!
# Complete coverage of the units modulo 3^11

Combining intervals records their endpoints in the type. The two
unions each begin at zero and end at the order of 2 modulo 3^11.
-/

@[expose] public section
namespace FourRoute.Wide

theorem verified : Book :=
  ⟨(Span.join certLow1
    (Span.join certLow2
    certLow3)).header,
   (Span.join (Span.join (Span.join certTop1
    (Span.join certTop2
    certTop3))
    (Span.join (Span.join certTop4
    certTop5)
    (Span.join certTop6
    certTop7)))
    (Span.join (Span.join (Span.join certTop8
    certTop9)
    (Span.join certTop10
    certTop11))
    (Span.join (Span.join certTop12
    certTop13)
    (Span.join certTop14
    certTop15)))).header⟩

#print axioms verified

end FourRoute.Wide
end
