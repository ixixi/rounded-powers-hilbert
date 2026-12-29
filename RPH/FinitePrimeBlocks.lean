import RPH.FinitePrimeBlock00
import RPH.FinitePrimeBlock01
import RPH.FinitePrimeBlock02
import RPH.FinitePrimeBlock03
import RPH.FinitePrimeBlock04
import RPH.FinitePrimeBlock05
import RPH.FinitePrimeBlock06
import RPH.FinitePrimeBlock07
import RPH.FinitePrimeBlock08
import RPH.FinitePrimeBlock09
import RPH.FinitePrimeBlock10
import RPH.FinitePrimeBlock11
import RPH.FinitePrimeBlock12
import RPH.FinitePrimeBlock13
import RPH.FinitePrimeBlock14
import RPH.FinitePrimeBlock15
import RPH.FinitePrimeBlock16
import RPH.FinitePrimeBlock17
import RPH.FinitePrimeBlock18
import RPH.FinitePrimeBlock19
import RPH.FinitePrimeBlock20
import RPH.FinitePrimeBlock21
import RPH.FinitePrimeBlock22
import RPH.FinitePrimeBlock23
import RPH.FinitePrimeBlock24
import RPH.FinitePrimeBlock25
import RPH.FinitePrimeBlock26
import RPH.FinitePrimeBlock27
import RPH.FinitePrimeBlock28
import RPH.FinitePrimeBlock29
import RPH.FinitePrimeBlock30
import RPH.FinitePrimeBlock31
import RPH.FinitePrimeBlock32
import RPH.FinitePrimeBlock33
import RPH.FinitePrimeBlock34
import RPH.FinitePrimeBlock35
import RPH.FinitePrimeBlock36
import RPH.FinitePrimeBlock37
import RPH.FinitePrimeBlock38
import RPH.FinitePrimeBlock39
import RPH.FinitePrimeBlock40
import RPH.FinitePrimeBlock41
import RPH.FinitePrimeBlock42
import RPH.FinitePrimeBlock43
import RPH.FinitePrimeBlock44
import RPH.FinitePrimeBlock45
import RPH.FinitePrimeBlock46
import RPH.FinitePrimeBlock47
import RPH.FinitePrimeBlock48
import RPH.FinitePrimeBlock49
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-! All fifty intervals, indexed by the quotient of m-1 by 200. -/
open RPH.FinitePrimeKernel
namespace RPH.FinitePrimeBlocks

set_option maxHeartbeats 1400000 in
theorem received (i : Fin 50) : ∃ rows, block i.val rows = true := by
  fin_cases i
  · exact ⟨FinitePrimeBlock00.data,FinitePrimeBlock00.accepted⟩
  · exact ⟨FinitePrimeBlock01.data,FinitePrimeBlock01.accepted⟩
  · exact ⟨FinitePrimeBlock02.data,FinitePrimeBlock02.accepted⟩
  · exact ⟨FinitePrimeBlock03.data,FinitePrimeBlock03.accepted⟩
  · exact ⟨FinitePrimeBlock04.data,FinitePrimeBlock04.accepted⟩
  · exact ⟨FinitePrimeBlock05.data,FinitePrimeBlock05.accepted⟩
  · exact ⟨FinitePrimeBlock06.data,FinitePrimeBlock06.accepted⟩
  · exact ⟨FinitePrimeBlock07.data,FinitePrimeBlock07.accepted⟩
  · exact ⟨FinitePrimeBlock08.data,FinitePrimeBlock08.accepted⟩
  · exact ⟨FinitePrimeBlock09.data,FinitePrimeBlock09.accepted⟩
  · exact ⟨FinitePrimeBlock10.data,FinitePrimeBlock10.accepted⟩
  · exact ⟨FinitePrimeBlock11.data,FinitePrimeBlock11.accepted⟩
  · exact ⟨FinitePrimeBlock12.data,FinitePrimeBlock12.accepted⟩
  · exact ⟨FinitePrimeBlock13.data,FinitePrimeBlock13.accepted⟩
  · exact ⟨FinitePrimeBlock14.data,FinitePrimeBlock14.accepted⟩
  · exact ⟨FinitePrimeBlock15.data,FinitePrimeBlock15.accepted⟩
  · exact ⟨FinitePrimeBlock16.data,FinitePrimeBlock16.accepted⟩
  · exact ⟨FinitePrimeBlock17.data,FinitePrimeBlock17.accepted⟩
  · exact ⟨FinitePrimeBlock18.data,FinitePrimeBlock18.accepted⟩
  · exact ⟨FinitePrimeBlock19.data,FinitePrimeBlock19.accepted⟩
  · exact ⟨FinitePrimeBlock20.data,FinitePrimeBlock20.accepted⟩
  · exact ⟨FinitePrimeBlock21.data,FinitePrimeBlock21.accepted⟩
  · exact ⟨FinitePrimeBlock22.data,FinitePrimeBlock22.accepted⟩
  · exact ⟨FinitePrimeBlock23.data,FinitePrimeBlock23.accepted⟩
  · exact ⟨FinitePrimeBlock24.data,FinitePrimeBlock24.accepted⟩
  · exact ⟨FinitePrimeBlock25.data,FinitePrimeBlock25.accepted⟩
  · exact ⟨FinitePrimeBlock26.data,FinitePrimeBlock26.accepted⟩
  · exact ⟨FinitePrimeBlock27.data,FinitePrimeBlock27.accepted⟩
  · exact ⟨FinitePrimeBlock28.data,FinitePrimeBlock28.accepted⟩
  · exact ⟨FinitePrimeBlock29.data,FinitePrimeBlock29.accepted⟩
  · exact ⟨FinitePrimeBlock30.data,FinitePrimeBlock30.accepted⟩
  · exact ⟨FinitePrimeBlock31.data,FinitePrimeBlock31.accepted⟩
  · exact ⟨FinitePrimeBlock32.data,FinitePrimeBlock32.accepted⟩
  · exact ⟨FinitePrimeBlock33.data,FinitePrimeBlock33.accepted⟩
  · exact ⟨FinitePrimeBlock34.data,FinitePrimeBlock34.accepted⟩
  · exact ⟨FinitePrimeBlock35.data,FinitePrimeBlock35.accepted⟩
  · exact ⟨FinitePrimeBlock36.data,FinitePrimeBlock36.accepted⟩
  · exact ⟨FinitePrimeBlock37.data,FinitePrimeBlock37.accepted⟩
  · exact ⟨FinitePrimeBlock38.data,FinitePrimeBlock38.accepted⟩
  · exact ⟨FinitePrimeBlock39.data,FinitePrimeBlock39.accepted⟩
  · exact ⟨FinitePrimeBlock40.data,FinitePrimeBlock40.accepted⟩
  · exact ⟨FinitePrimeBlock41.data,FinitePrimeBlock41.accepted⟩
  · exact ⟨FinitePrimeBlock42.data,FinitePrimeBlock42.accepted⟩
  · exact ⟨FinitePrimeBlock43.data,FinitePrimeBlock43.accepted⟩
  · exact ⟨FinitePrimeBlock44.data,FinitePrimeBlock44.accepted⟩
  · exact ⟨FinitePrimeBlock45.data,FinitePrimeBlock45.accepted⟩
  · exact ⟨FinitePrimeBlock46.data,FinitePrimeBlock46.accepted⟩
  · exact ⟨FinitePrimeBlock47.data,FinitePrimeBlock47.accepted⟩
  · exact ⟨FinitePrimeBlock48.data,FinitePrimeBlock48.accepted⟩
  · exact ⟨FinitePrimeBlock49.data,FinitePrimeBlock49.accepted⟩

end RPH.FinitePrimeBlocks
