import SFDsHB
import SFDsHC3
import SFDsHC4
import SFDsHC5
import SFDsHC6
import SFDsHC7
import SFDsHC8
import SFDsHC9
import SFDsHC10

/-! The certificate tables as `HL.Tabs` for the shapes S3..S10. -/

namespace SevenFifths.HL

theorem tabs3 : Tabs 0 1 1 := ⟨HC3.core0, HC3.core1⟩
theorem tabs4 : Tabs 1 1 1 := ⟨HC4.core0, HC4.core1⟩
theorem tabs5 : Tabs 0 2 1 := ⟨HC5.core0, HC5.core1⟩
theorem tabs6 : Tabs 0 1 2 := ⟨HC6.core0, HC6.core1⟩
theorem tabs7 : Tabs 1 0 2 := ⟨HC7.core0, HC7.core1⟩
theorem tabs8 : Tabs 1 1 2 := ⟨HC8.core0, HC8.core1⟩
theorem tabs9 : Tabs 0 2 2 := ⟨HC9.core0, HC9.core1⟩
theorem tabs10 : Tabs 2 0 2 := ⟨HC10.core0, HC10.core1⟩

end SevenFifths.HL
