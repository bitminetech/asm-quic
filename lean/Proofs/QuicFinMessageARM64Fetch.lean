import Proofs.QuicTlsHashARM64Registered
import Expected.QuicFinMessageARM64Path
namespace Quic.FinMessage.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

theorem length : (words).length = 25 := by
  rfl

theorem HasImage.fetched (h : HasImage base m) (fit : k < 25)
    (d : Arm64.decode (words)[k]! = some i) :
    (program a).fetchMem m (offset base (4*k)) = some i := by
  have hk : k < (words).length := by rwa [length]
  obtain ⟨al,ex,data⟩ := h ⟨k,hk⟩
  rw [getElem!_pos (words) k hk] at d
  dsimp only at al ex data
  unfold offset
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true,if_false,al,ex,Bool.not_true,data,d]
  rfl

theorem dec0 : Arm64.decode words[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) := by
  rw [show words[0]! = 0xa9ba7bfd by decide +kernel]
  rfl

theorem dec1 : Arm64.decode words[1]! = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := by
  rw [show words[1]! = 0x910003fd by decide +kernel]
  rfl

theorem dec2 : Arm64.decode words[2]! = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[2]! = 0xa90153f3 by decide +kernel]
  rfl

theorem dec3 : Arm64.decode words[3]! = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[3]! = 0xa9025bf5 by decide +kernel]
  rfl

theorem dec4 : Arm64.decode words[4]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[4]! = 0xa90363f7 by decide +kernel]
  rfl

theorem dec5 : Arm64.decode words[5]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[5]! = 0xa9046bf9 by decide +kernel]
  rfl

theorem dec6 : Arm64.decode words[6]! = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[6]! = 0xa90573fb by decide +kernel]
  rfl

theorem dec7 : Arm64.decode words[7]! = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0) := by
  rw [show words[7]! = 0xaa0003f5 by decide +kernel]
  rfl

theorem dec8 : Arm64.decode words[8]! = some (.moveWide .W32 .MOVZ (.gpr 9) 20 0) := by
  rw [show words[8]! = 0x52800289 by decide +kernel]
  rfl

theorem dec9 : Arm64.decode words[9]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 21) 0)) := by
  rw [show words[9]! = 0x390002a9 by decide +kernel]
  rfl

theorem dec10 : Arm64.decode words[10]! = some (.str .B8 .xzr (.Offset (.gpr 21) 1)) := by
  rw [show words[10]! = 0x390006bf by decide +kernel]
  rfl

theorem dec11 : Arm64.decode words[11]! = some (.str .B8 .xzr (.Offset (.gpr 21) 2)) := by
  rw [show words[11]! = 0x39000abf by decide +kernel]
  rfl

theorem dec12 : Arm64.decode words[12]! = some (.moveWide .W32 .MOVZ (.gpr 9) 32 0) := by
  rw [show words[12]! = 0x52800409 by decide +kernel]
  rfl

theorem dec13 : Arm64.decode words[13]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 21) 3)) := by
  rw [show words[13]! = 0x39000ea9 by decide +kernel]
  rfl

theorem dec14 : Arm64.decode words[14]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 1) .LSL 0) := by
  rw [show words[14]! = 0xaa0103e0 by decide +kernel]
  rfl

theorem dec15 : Arm64.decode words[15]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 4 false) := by
  rw [show words[15]! = 0x910012a1 by decide +kernel]
  rfl

theorem dec16 : Arm64.decode words[16]! = some (.bl (-3104)) := by
  rw [show words[16]! = 0x97fffcf8 by decide +kernel]
  rfl

theorem dec17 : Arm64.decode words[17]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 21) 36 false) := by
  rw [show words[17]! = 0x910092a0 by decide +kernel]
  rfl

theorem dec18 : Arm64.decode words[18]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[18]! = 0xa94573fb by decide +kernel]
  rfl

theorem dec19 : Arm64.decode words[19]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[19]! = 0xa9446bf9 by decide +kernel]
  rfl

theorem dec20 : Arm64.decode words[20]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[20]! = 0xa94363f7 by decide +kernel]
  rfl

theorem dec21 : Arm64.decode words[21]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[21]! = 0xa9425bf5 by decide +kernel]
  rfl

theorem dec22 : Arm64.decode words[22]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[22]! = 0xa94153f3 by decide +kernel]
  rfl

theorem dec23 : Arm64.decode words[23]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := by
  rw [show words[23]! = 0xa8c67bfd by decide +kernel]
  rfl

theorem dec24 : Arm64.decode words[24]! = some (.ret (.gpr 30)) := by
  rw [show words[24]! = 0xd65f03c0 by decide +kernel]
  rfl


end Quic.FinMessage.ARM64
