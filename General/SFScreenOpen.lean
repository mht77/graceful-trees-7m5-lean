import SFScreen
import SFScW
import SFScScreens

/-!
# The two finite screens with the weakened terminal score `scrW`
-/

open PairedSurplus

namespace SevenFifths

theorem screen_bigO {τ : Tup} (hv : Valid τ) (hs : 0 < τ.s) (hr : InRegion τ) (hc : clsOf τ = none) :
    8 ≤ (Scr.scr τ.zt).1 + 2 * τ.t ∨ 8 ≤ (Scr.scr τ).2.1 ∨ 8 ≤ (Scr.scrW τ).2.2.2 := by
  exact screen_bigW hv hs hr hc

theorem screen_termO {τ : Tup} (hv : Valid τ) (hs : 0 < τ.s) (hr : InRegion τ) (ht : termOf τ = none) :
    8 ≤ (Scr.scr τ.zt).1 + 2 * τ.t ∨
      4 ≤ (Scr.scrW τ).2.2.1 + (if τ.h + τ.l = 0 ∧ τ.s = 1 ∧ τ.t ≤ 1 ∧ τ.P ≤ τ.e then 2 else 0) := by
  exact screen_termW hv hs hr ht

end SevenFifths
