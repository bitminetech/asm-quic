import Proofs.QuicTlsHashARM64Registered
import Expected.QuicOnFinARM64Path
namespace Quic.OnFin.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

theorem length : (words).length = 53 := by
  rfl

theorem HasImage.fetched (h : HasImage base m) (fit : k < 53)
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

theorem dec7 : Arm64.decode words[7]! = some (.addSubImm .W64 .SUB .sp .sp 80 false) := by
  rw [show words[7]! = 0xd10143ff by decide +kernel]
  rfl

theorem dec8 : Arm64.decode words[8]! = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 0) .LSL 0) := by
  rw [show words[8]! = 0xaa0003f5 by decide +kernel]
  rfl

theorem dec9 : Arm64.decode words[9]! = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 1) (.gpr 0) .LSL 0) := by
  rw [show words[9]! = 0xcb000029 by decide +kernel]
  rfl

theorem dec10 : Arm64.decode words[10]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 32 false) := by
  rw [show words[10]! = 0xf100813f by decide +kernel]
  rfl

theorem dec11 : Arm64.decode words[11]! = some (.bCond .NE 132) := by
  rw [show words[11]! = 0x54000421 by decide +kernel]
  rfl

theorem dec12 : Arm64.decode words[12]! = some (.addSubImm .W64 .ADD (.gpr 22) (.gpr 20) 616 false) := by
  rw [show words[12]! = 0x9109a296 by decide +kernel]
  rfl

theorem dec13 : Arm64.decode words[13]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset (.gpr 22) 0)) := by
  rw [show words[13]! = 0xa94062d7 by decide +kernel]
  rfl

theorem dec14 : Arm64.decode words[14]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset (.gpr 22) 16)) := by
  rw [show words[14]! = 0xa9416ad9 by decide +kernel]
  rfl

theorem dec15 : Arm64.decode words[15]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 2) .LSL 0) := by
  rw [show words[15]! = 0xaa0203e0 by decide +kernel]
  rfl

theorem dec16 : Arm64.decode words[16]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) := by
  rw [show words[16]! = 0x910003e1 by decide +kernel]
  rfl

theorem dec17 : Arm64.decode words[17]! = some (.bl (-11668)) := by
  rw [show words[17]! = 0x97fff49b by decide +kernel]
  rfl

theorem dec18 : Arm64.decode words[18]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset (.gpr 22) 0)) := by
  rw [show words[18]! = 0xa90062d7 by decide +kernel]
  rfl

theorem dec19 : Arm64.decode words[19]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset (.gpr 22) 16)) := by
  rw [show words[19]! = 0xa9016ad9 by decide +kernel]
  rfl

theorem dec20 : Arm64.decode words[20]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0) := by
  rw [show words[20]! = 0xaa1503e0 by decide +kernel]
  rfl

theorem dec21 : Arm64.decode words[21]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false) := by
  rw [show words[21]! = 0x910003e1 by decide +kernel]
  rfl

theorem dec22 : Arm64.decode words[22]! = some (.addSubImm .W64 .ADD (.gpr 9) .sp 32 false) := by
  rw [show words[22]! = 0x910083e9 by decide +kernel]
  rfl

theorem dec23 : Arm64.decode words[23]! = some (.moveWide .W64 .MOVZ (.gpr 10) 32 0) := by
  rw [show words[23]! = 0xd280040a by decide +kernel]
  rfl

theorem dec24 : Arm64.decode words[24]! = some (.ldr .W32 .B8 false (.gpr 11) (.PostIndex (.gpr 0) 1)) := by
  rw [show words[24]! = 0x3840140b by decide +kernel]
  rfl

theorem dec25 : Arm64.decode words[25]! = some (.str .B8 (.gpr 11) (.PostIndex (.gpr 9) 1)) := by
  rw [show words[25]! = 0x3800152b by decide +kernel]
  rfl

theorem dec26 : Arm64.decode words[26]! = some (.addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false) := by
  rw [show words[26]! = 0xf100054a by decide +kernel]
  rfl

theorem dec27 : Arm64.decode words[27]! = some (.bCond .NE (-12)) := by
  rw [show words[27]! = 0x54ffffa1 by decide +kernel]
  rfl

theorem dec28 : Arm64.decode words[28]! = some (.logicalShift .W32 .ORR (.gpr 11) .xzr .xzr .LSL 0) := by
  rw [show words[28]! = 0x2a1f03eb by decide +kernel]
  rfl

theorem dec29 : Arm64.decode words[29]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 32 false) := by
  rw [show words[29]! = 0x910083e0 by decide +kernel]
  rfl

theorem dec30 : Arm64.decode words[30]! = some (.moveWide .W64 .MOVZ (.gpr 2) 32 0) := by
  rw [show words[30]! = 0xd2800402 by decide +kernel]
  rfl

theorem dec31 : Arm64.decode words[31]! = some (.str .X64 (.gpr 2) (.Offset .sp 64)) := by
  rw [show words[31]! = 0xf90023e2 by decide +kernel]
  rfl

theorem dec32 : Arm64.decode words[32]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false) := by
  rw [show words[32]! = 0x910103e2 by decide +kernel]
  rfl

theorem dec33 : Arm64.decode words[33]! = some (.addSubImm .W64 .ADD (.gpr 3) .sp 72 false) := by
  rw [show words[33]! = 0x910123e3 by decide +kernel]
  rfl

theorem dec34 : Arm64.decode words[34]! = some (.bl (-31912)) := by
  rw [show words[34]! = 0x97ffe0d6 by decide +kernel]
  rfl

theorem dec35 : Arm64.decode words[35]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 72)) := by
  rw [show words[35]! = 0xf94027e0 by decide +kernel]
  rfl

theorem dec36 : Arm64.decode words[36]! = some (.addSubImm .W64 .SUB (.gpr 0) (.gpr 0) 1 false) := by
  rw [show words[36]! = 0xd1000400 by decide +kernel]
  rfl

theorem dec37 : Arm64.decode words[37]! = some (.stp .W64 .xzr .xzr (.Offset .sp 0)) := by
  rw [show words[37]! = 0xa9007fff by decide +kernel]
  rfl

theorem dec38 : Arm64.decode words[38]! = some (.stp .W64 .xzr .xzr (.Offset .sp 16)) := by
  rw [show words[38]! = 0xa9017fff by decide +kernel]
  rfl

theorem dec39 : Arm64.decode words[39]! = some (.stp .W64 .xzr .xzr (.Offset .sp 32)) := by
  rw [show words[39]! = 0xa9027fff by decide +kernel]
  rfl

theorem dec40 : Arm64.decode words[40]! = some (.stp .W64 .xzr .xzr (.Offset .sp 48)) := by
  rw [show words[40]! = 0xa9037fff by decide +kernel]
  rfl

theorem dec41 : Arm64.decode words[41]! = some (.moveWide .W64 .MOVZ (.gpr 9) 307 0) := by
  rw [show words[41]! = 0xd2802669 by decide +kernel]
  rfl

theorem dec42 : Arm64.decode words[42]! = some (.logicalShift .W64 .AND (.gpr 0) (.gpr 0) (.gpr 9) .LSL 0) := by
  rw [show words[42]! = 0x8a090000 by decide +kernel]
  rfl

theorem dec43 : Arm64.decode words[43]! = some (.b 8) := by
  rw [show words[43]! = 0x14000002 by decide +kernel]
  rfl

theorem dec44 : Arm64.decode words[44]! = some (.moveWide .W64 .MOVZ (.gpr 0) 306 0) := by
  rw [show words[44]! = 0xd2802640 by decide +kernel]
  rfl

theorem dec45 : Arm64.decode words[45]! = some (.addSubImm .W64 .ADD .sp .sp 80 false) := by
  rw [show words[45]! = 0x910143ff by decide +kernel]
  rfl

theorem dec46 : Arm64.decode words[46]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[46]! = 0xa94573fb by decide +kernel]
  rfl

theorem dec47 : Arm64.decode words[47]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[47]! = 0xa9446bf9 by decide +kernel]
  rfl

theorem dec48 : Arm64.decode words[48]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[48]! = 0xa94363f7 by decide +kernel]
  rfl

theorem dec49 : Arm64.decode words[49]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[49]! = 0xa9425bf5 by decide +kernel]
  rfl

theorem dec50 : Arm64.decode words[50]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[50]! = 0xa94153f3 by decide +kernel]
  rfl

theorem dec51 : Arm64.decode words[51]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := by
  rw [show words[51]! = 0xa8c67bfd by decide +kernel]
  rfl

theorem dec52 : Arm64.decode words[52]! = some (.ret (.gpr 30)) := by
  rw [show words[52]! = 0xd65f03c0 by decide +kernel]
  rfl


end Quic.OnFin.ARM64
