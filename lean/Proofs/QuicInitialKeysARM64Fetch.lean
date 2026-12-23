import Proofs.QuicTlsHashARM64Registered
import Expected.QuicInitialKeysARM64Program
namespace Quic.InitialKeys.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

variable {win : Bool}
theorem length (win : Bool) : (words win).length = 24 := by
  cases win <;> rfl

theorem HasImage.fetched (h : HasImage win base m) (fit : k < 24)
    (d : Arm64.decode (words win)[k]! = some i) :
    (wrapper win a).fetchMem m (offset base (4*k)) = some i := by
  have hk : k < (words win).length := by rwa [length]
  obtain ⟨al,ex,data⟩ := h ⟨k,hk⟩
  rw [getElem!_pos (words win) k hk] at d
  dsimp only at al ex data
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true,if_false,al,ex,Bool.not_true,data,d]
  rfl

theorem dec0 (win : Bool) : Arm64.decode (words win)[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) := by
  rw [show (words win)[0]! = 0xa9ba7bfd by cases win <;> decide +kernel]
  rfl

theorem dec1 (win : Bool) : Arm64.decode (words win)[1]! = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := by
  rw [show (words win)[1]! = 0x910003fd by cases win <;> decide +kernel]
  rfl

theorem dec2 (win : Bool) : Arm64.decode (words win)[2]! = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[2]! = 0xa90153f3 by cases win <;> decide +kernel]
  rfl

theorem dec3 (win : Bool) : Arm64.decode (words win)[3]! = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[3]! = 0xa9025bf5 by cases win <;> decide +kernel]
  rfl

theorem dec4 (win : Bool) : Arm64.decode (words win)[4]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[4]! = 0xa90363f7 by cases win <;> decide +kernel]
  rfl

theorem dec5 (win : Bool) : Arm64.decode (words win)[5]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[5]! = 0xa9046bf9 by cases win <;> decide +kernel]
  rfl

theorem dec6 (win : Bool) : Arm64.decode (words win)[6]! = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[6]! = 0xa90573fb by cases win <;> decide +kernel]
  rfl

theorem dec7 (win : Bool) : Arm64.decode (words win)[7]! = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := by
  rw [show (words win)[7]! = 0xaa0003f3 by cases win <;> decide +kernel]
  rfl

theorem dec8 (win : Bool) : Arm64.decode (words win)[8]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) := by
  rw [show (words win)[8]! = 0xaa0103f4 by cases win <;> decide +kernel]
  rfl

theorem dec9 (win : Bool) : Arm64.decode (words win)[9]! = some (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 0)) := by
  rw [show (words win)[9]! = 0xf9400275 by cases win <;> decide +kernel]
  rfl

theorem dec10 (win : Bool) : Arm64.decode (words win)[10]! = some (.moveWide .W64 .MOVZ (.gpr 0) 2 0) := by
  rw [show (words win)[10]! = 0xd2800040 by cases win <;> decide +kernel]
  rfl

theorem dec11 (win : Bool) : Arm64.decode (words win)[11]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 21) 20 false) := by
  rw [show (words win)[11]! = 0xf10052bf by cases win <;> decide +kernel]
  rfl

theorem dec12 (win : Bool) : Arm64.decode (words win)[12]! = some (.bCond .HI 20) := by
  rw [show (words win)[12]! = 0x540000a8 by cases win <;> decide +kernel]
  rfl

theorem dec13 (win : Bool) : Arm64.decode (words win)[13]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := by
  rw [show (words win)[13]! = 0xaa1403e0 by cases win <;> decide +kernel]
  rfl

theorem dec14 (win : Bool) : Arm64.decode (words win)[14]! = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 19) .LSL 0) := by
  rw [show (words win)[14]! = 0xaa1303e1 by cases win <;> decide +kernel]
  rfl

theorem dec15 (win : Bool) : Arm64.decode (words win)[15]! = some (.bl 36) := by
  rw [show (words win)[15]! = 0x94000009 by cases win <;> decide +kernel]
  rfl

theorem dec16 (win : Bool) : Arm64.decode (words win)[16]! = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := by
  rw [show (words win)[16]! = 0xd2800000 by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : Arm64.decode (words win)[17]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[17]! = 0xa94573fb by cases win <;> decide +kernel]
  rfl

theorem dec18 (win : Bool) : Arm64.decode (words win)[18]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[18]! = 0xa9446bf9 by cases win <;> decide +kernel]
  rfl

theorem dec19 (win : Bool) : Arm64.decode (words win)[19]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[19]! = 0xa94363f7 by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : Arm64.decode (words win)[20]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[20]! = 0xa9425bf5 by cases win <;> decide +kernel]
  rfl

theorem dec21 (win : Bool) : Arm64.decode (words win)[21]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[21]! = 0xa94153f3 by cases win <;> decide +kernel]
  rfl

theorem dec22 (win : Bool) : Arm64.decode (words win)[22]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := by
  rw [show (words win)[22]! = 0xa8c67bfd by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : Arm64.decode (words win)[23]! = some (.ret (.gpr 30)) := by
  rw [show (words win)[23]! = 0xd65f03c0 by cases win <;> decide +kernel]
  rfl

end Quic.InitialKeys.ARM64
