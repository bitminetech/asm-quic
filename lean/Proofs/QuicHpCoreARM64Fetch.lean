import Proofs.QuicTlsHashARM64Registered
import Expected.QuicHpCoreARM64Program
namespace Quic.HpCore.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

variable {win : Bool}
theorem length (win : Bool) : (words win).length = 39 := by
  cases win <;> rfl

theorem HasImage.fetched (h : HasImage win base m) (fit : k < 39)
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

theorem dec0 (win : Bool) : Arm64.decode (words win)[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp 18446744073709551520)) := by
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

theorem dec7 (win : Bool) : Arm64.decode (words win)[7]! = some (.addSubImm .W64 .SUB .sp .sp 96 false) := by
  rw [show (words win)[7]! = 0xd10183ff by cases win <;> decide +kernel]
  rfl

theorem dec8 (win : Bool) : Arm64.decode (words win)[8]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 2) .LSL 0) := by
  rw [show (words win)[8]! = 0xaa0203f4 by cases win <;> decide +kernel]
  rfl

theorem dec9 (win : Bool) : Arm64.decode (words win)[9]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 0)) := by
  rw [show (words win)[9]! = 0xf9400029 by cases win <;> decide +kernel]
  rfl

theorem dec10 (win : Bool) : Arm64.decode (words win)[10]! = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 8)) := by
  rw [show (words win)[10]! = 0xf940042a by cases win <;> decide +kernel]
  rfl

theorem dec11 (win : Bool) : Arm64.decode (words win)[11]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 80)) := by
  rw [show (words win)[11]! = 0xa9052be9 by cases win <;> decide +kernel]
  rfl

theorem dec12 (win : Bool) : Arm64.decode (words win)[12]! = some (.moveWide .W64 .MOVZ (.gpr 10) 16 0) := by
  rw [show (words win)[12]! = 0xd280020a by cases win <;> decide +kernel]
  rfl

theorem dec13 (win : Bool) : Arm64.decode (words win)[13]! = some (.str .X64 (.gpr 10) (.Offset .sp 16)) := by
  rw [show (words win)[13]! = 0xf9000bea by cases win <;> decide +kernel]
  rfl

theorem dec14 (win : Bool) : Arm64.decode (words win)[14]! = some (.moveWide .W64 .MOVZ (.gpr 17) 40 0) := by
  rw [show (words win)[14]! = 0xd2800511 by cases win <;> decide +kernel]
  rfl

theorem dec15 (win : Bool) : Arm64.decode (words win)[15]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 16) := by
  rw [show (words win)[15]! = 0xf2a00011 by cases win <;> decide +kernel]
  rfl

theorem dec16 (win : Bool) : Arm64.decode (words win)[16]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 32) := by
  rw [show (words win)[16]! = 0xf2c00011 by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : Arm64.decode (words win)[17]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 48) := by
  rw [show (words win)[17]! = 0xf2e00011 by cases win <;> decide +kernel]
  rfl

theorem dec18 (win : Bool) : Arm64.decode (words win)[18]! = some (.str .X64 (.gpr 17) (.Offset .sp 0)) := by
  rw [show (words win)[18]! = 0xf90003f1 by cases win <;> decide +kernel]
  rfl

theorem dec19 (win : Bool) : Arm64.decode (words win)[19]! = some (.moveWide .W64 .MOVZ (.gpr 17) 24 0) := by
  rw [show (words win)[19]! = 0xd2800311 by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : Arm64.decode (words win)[20]! = some (.str .X64 (.gpr 17) (.Offset .sp 8)) := by
  rw [show (words win)[20]! = 0xf90007f1 by cases win <;> decide +kernel]
  rfl

theorem dec21 (win : Bool) : Arm64.decode (words win)[21]! = some (.stp .W64 .xzr .xzr (.Offset .sp 24)) := by
  rw [show (words win)[21]! = 0xa901ffff by cases win <;> decide +kernel]
  rfl

theorem dec22 (win : Bool) : Arm64.decode (words win)[22]! = some (.moveWide .W64 .MOVZ (.gpr 9) 40 0) := by
  rw [show (words win)[22]! = 0xd2800509 by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : Arm64.decode (words win)[23]! = some (.str .X64 (.gpr 9) (.Offset .sp 40)) := by
  rw [show (words win)[23]! = 0xf90017e9 by cases win <;> decide +kernel]
  rfl

theorem dec24 (win : Bool) : Arm64.decode (words win)[24]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 80 false) := by
  rw [show (words win)[24]! = 0x910143e1 by cases win <;> decide +kernel]
  rfl

theorem dec25 (win : Bool) : Arm64.decode (words win)[25]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 0 false) := by
  rw [show (words win)[25]! = 0x910003e2 by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : Arm64.decode (words win)[26]! = some (.addSubImm .W64 .ADD (.gpr 3) .sp 40 false) := by
  rw [show (words win)[26]! = 0x9100a3e3 by cases win <;> decide +kernel]
  rfl

theorem dec27 (win : Bool) : Arm64.decode (words win)[27]! = some (if win then .bl (-34332) else .bl 74020) := by
  cases win <;> decide +kernel

theorem dec28 (win : Bool) : Arm64.decode (words win)[28]! = some (.cbz .W64 true (.gpr 0) 12) := by
  rw [show (words win)[28]! = 0xb5000060 by cases win <;> decide +kernel]
  rfl

theorem dec29 (win : Bool) : Arm64.decode (words win)[29]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 64)) := by
  rw [show (words win)[29]! = 0xa9442be9 by cases win <;> decide +kernel]
  rfl

theorem dec30 (win : Bool) : Arm64.decode (words win)[30]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 20) 0)) := by
  rw [show (words win)[30]! = 0xa9002a89 by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : Arm64.decode (words win)[31]! = some (.addSubImm .W64 .ADD .sp .sp 96 false) := by
  rw [show (words win)[31]! = 0x910183ff by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : Arm64.decode (words win)[32]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[32]! = 0xa94573fb by cases win <;> decide +kernel]
  rfl

theorem dec33 (win : Bool) : Arm64.decode (words win)[33]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[33]! = 0xa9446bf9 by cases win <;> decide +kernel]
  rfl

theorem dec34 (win : Bool) : Arm64.decode (words win)[34]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[34]! = 0xa94363f7 by cases win <;> decide +kernel]
  rfl

theorem dec35 (win : Bool) : Arm64.decode (words win)[35]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[35]! = 0xa9425bf5 by cases win <;> decide +kernel]
  rfl

theorem dec36 (win : Bool) : Arm64.decode (words win)[36]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[36]! = 0xa94153f3 by cases win <;> decide +kernel]
  rfl

theorem dec37 (win : Bool) : Arm64.decode (words win)[37]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := by
  rw [show (words win)[37]! = 0xa8c67bfd by cases win <;> decide +kernel]
  rfl

theorem dec38 (win : Bool) : Arm64.decode (words win)[38]! = some (.ret (.gpr 30)) := by
  rw [show (words win)[38]! = 0xd65f03c0 by cases win <;> decide +kernel]
  rfl

end Quic.HpCore.ARM64
