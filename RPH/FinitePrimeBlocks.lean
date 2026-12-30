module

public import RPH.FinitePrimeBlock00
public import RPH.FinitePrimeBlock01
public import RPH.FinitePrimeBlock02
public import RPH.FinitePrimeBlock03
public import RPH.FinitePrimeBlock04
public import RPH.FinitePrimeBlock05
public import RPH.FinitePrimeBlock06
public import RPH.FinitePrimeBlock07
public import RPH.FinitePrimeBlock08
public import RPH.FinitePrimeBlock09
public import RPH.FinitePrimeBlock10
public import RPH.FinitePrimeBlock11
public import RPH.FinitePrimeBlock12
public import RPH.FinitePrimeBlock13
public import RPH.FinitePrimeBlock14
public import RPH.FinitePrimeBlock15
public import RPH.FinitePrimeBlock16
public import RPH.FinitePrimeBlock17
public import RPH.FinitePrimeBlock18
public import RPH.FinitePrimeBlock19
public import RPH.FinitePrimeBlock20
public import RPH.FinitePrimeBlock21
public import RPH.FinitePrimeBlock22
public import RPH.FinitePrimeBlock23
public import RPH.FinitePrimeBlock24
public import RPH.FinitePrimeBlock25
public import RPH.FinitePrimeBlock26
public import RPH.FinitePrimeBlock27
public import RPH.FinitePrimeBlock28
public import RPH.FinitePrimeBlock29
public import RPH.FinitePrimeBlock30
public import RPH.FinitePrimeBlock31
public import RPH.FinitePrimeBlock32
public import RPH.FinitePrimeBlock33
public import RPH.FinitePrimeBlock34
public import RPH.FinitePrimeBlock35
public import RPH.FinitePrimeBlock36
public import RPH.FinitePrimeBlock37
public import RPH.FinitePrimeBlock38
public import RPH.FinitePrimeBlock39
public import RPH.FinitePrimeBlock40
public import RPH.FinitePrimeBlock41
public import RPH.FinitePrimeBlock42
public import RPH.FinitePrimeBlock43
public import RPH.FinitePrimeBlock44
public import RPH.FinitePrimeBlock45
public import RPH.FinitePrimeBlock46
public import RPH.FinitePrimeBlock47
public import RPH.FinitePrimeBlock48
public import RPH.FinitePrimeBlock49
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

@[expose] public section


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
