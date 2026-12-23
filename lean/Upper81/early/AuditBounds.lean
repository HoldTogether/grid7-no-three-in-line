import Local84
import Local85
import Local86
import Local87
import Local88

/- A single inspection point for the original theorems. Each example
   requires a closed proof of the indicated proposition. -/
open Grid7
#print Grid7.Collinear
#print Grid7.Free
#print Grid7.Legal
#print Grid7.Upper
#print Grid7.Lower

example : Upper 98 := Grid7.upper98
#check Grid7.upper98
#print axioms Grid7.upper98
example : Upper 91 := Grid7.Ortho.upper91
#check Grid7.Ortho.upper91
#print axioms Grid7.Ortho.upper91
example : Lower 74 := Grid7.lower74
#check Grid7.lower74
#print axioms Grid7.lower74
example : Lower 74 ∧ Upper 91 := Grid7.range_74_91
#check Grid7.range_74_91
#print axioms Grid7.range_74_91
example : Upper 89 := Grid7.Thirteen.Compiled.upper89
#check Grid7.Thirteen.Compiled.upper89
#print axioms Grid7.Thirteen.Compiled.upper89

example : Upper 88 := Grid7.Sieve.Compiled.upper88
#check Grid7.Sieve.Compiled.upper88
#print axioms Grid7.Sieve.Compiled.upper88
example : Lower 74 ∧ Upper 88 := Grid7.Local.range_74_88
#check Grid7.Local.range_74_88
#print axioms Grid7.Local.range_74_88

example : Upper 87 := Grid7.Local.upper87
#check Grid7.Local.upper87
#print axioms Grid7.Local.upper87
example : Lower 74 ∧ Upper 87 := Grid7.Local.range_74_87
#check Grid7.Local.range_74_87
#print axioms Grid7.Local.range_74_87

example : Upper 86 := Grid7.Local.upper86
#check Grid7.Local.upper86
#print axioms Grid7.Local.upper86
example : Lower 74 ∧ Upper 86 := Grid7.Local.range_74_86
#check Grid7.Local.range_74_86
#print axioms Grid7.Local.range_74_86

example : Upper 85 := Grid7.Local.upper85
#check Grid7.Local.upper85
#print axioms Grid7.Local.upper85
example : Lower 74 ∧ Upper 85 := Grid7.Local.range_74_85
#check Grid7.Local.range_74_85
#print axioms Grid7.Local.range_74_85

example : Upper 84 := Grid7.Local.upper84
#check Grid7.Local.upper84
#print axioms Grid7.Local.upper84
example : Lower 74 ∧ Upper 84 := Grid7.Local.range_74_84
#check Grid7.Local.range_74_84
#print axioms Grid7.Local.range_74_84
