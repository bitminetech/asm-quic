import Proofs.QuicTlsHashARM64Registered
import Expected.QuicSendVNARM64Program
namespace Quic.SendVN.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

theorem length : words.length = 125 := by
  rfl

theorem HasImage.fetched (h : HasImage base m) (fit : k < 125)
    (d : Arm64.decode words[k]! = some i) :
    (wrapper a).fetchMem m (offset base (4*k)) = some i := by
  have hk : k < words.length := by rwa [length]
  obtain ⟨al,ex,data⟩ := h ⟨k,hk⟩
  rw [getElem!_pos words k hk] at d
  dsimp only at al ex data
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true,if_false,al,ex,Bool.not_true,data,d]
  rfl

theorem dec0 : Arm64.decode words[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) := by
  rw [show words[0]! = 0xa9b77bfd by decide +kernel]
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

theorem dec7 : Arm64.decode words[7]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0) := by
  rw [show words[7]! = 0xaa0003f4 by decide +kernel]
  rfl

theorem dec8 : Arm64.decode words[8]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)) := by
  rw [show words[8]! = 0xf9400689 by decide +kernel]
  rfl

theorem dec9 : Arm64.decode words[9]! = some (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 24)) := by
  rw [show words[9]! = 0xf9400e8a by decide +kernel]
  rfl

theorem dec10 : Arm64.decode words[10]! = some (.addSubShift .W64 .ADD (.gpr 21) (.gpr 9) (.gpr 10) .LSL 0) := by
  rw [show words[10]! = 0x8b0a0135 by decide +kernel]
  rfl

theorem dec11 : Arm64.decode words[11]! = some (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 11 false) := by
  rw [show words[11]! = 0x91002eb5 by decide +kernel]
  rfl

theorem dec12 : Arm64.decode words[12]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 21) 71 false) := by
  rw [show words[12]! = 0x91011ea1 by decide +kernel]
  rfl

theorem dec13 : Arm64.decode words[13]! = some (.logicalImm .W64 .AND (.gpr 1) (.gpr 1) (-8)) := by
  rw [show words[13]! = 0x927df021 by decide +kernel]
  rfl

theorem dec14 : Arm64.decode words[14]! = some (.moveWide .W64 .MOVZ (.gpr 0) 1 0) := by
  rw [show words[14]! = 0xd2800020 by decide +kernel]
  rfl

theorem dec15 : Arm64.decode words[15]! = some (.addSubImm .W64 .ADD (.gpr 9) .sp 112 false) := by
  rw [show words[15]! = 0x9101c3e9 by decide +kernel]
  rfl

theorem dec16 : Arm64.decode words[16]! = some (.stp .W64 (.gpr 0) (.gpr 1) (.Offset (.gpr 9) 0)) := by
  rw [show words[16]! = 0xa9000520 by decide +kernel]
  rfl

theorem dec17 : Arm64.decode words[17]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 28) 8)) := by
  rw [show words[17]! = 0xf9400780 by decide +kernel]
  rfl

theorem dec18 : Arm64.decode words[18]! = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 9) .LSL 0) := by
  rw [show words[18]! = 0xaa0903e1 by decide +kernel]
  rfl

theorem dec19 : Arm64.decode words[19]! = some (.addSubImm .W64 .ADD (.gpr 2) (.gpr 9) 16 false) := by
  rw [show words[19]! = 0x91004122 by decide +kernel]
  rfl

theorem dec20 : Arm64.decode words[20]! = some (.bl (-53648)) := by
  rw [show words[20]! = 0x97ffcb9c by decide +kernel]
  rfl

theorem dec21 : Arm64.decode words[21]! = some (.cbz .W64 true (.gpr 0) 388) := by
  rw [show words[21]! = 0xb5000c20 by decide +kernel]
  rfl

theorem dec22 : Arm64.decode words[22]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 128)) := by
  rw [show words[22]! = 0xf94043e0 by decide +kernel]
  rfl

theorem dec23 : Arm64.decode words[23]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 8)) := by
  rw [show words[23]! = 0xf9400789 by decide +kernel]
  rfl

theorem dec24 : Arm64.decode words[24]! = some (.addSubShift .W64 .ADD (.gpr 0) (.gpr 9) (.gpr 0) .LSL 0) := by
  rw [show words[24]! = 0x8b000120 by decide +kernel]
  rfl

theorem dec25 : Arm64.decode words[25]! = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) := by
  rw [show words[25]! = 0xaa0003f6 by decide +kernel]
  rfl

theorem dec26 : Arm64.decode words[26]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 16)) := by
  rw [show words[26]! = 0xf9400ae9 by decide +kernel]
  rfl

theorem dec27 : Arm64.decode words[27]! = some (.str .X64 (.gpr 9) (.Offset (.gpr 22) 16)) := by
  rw [show words[27]! = 0xf9000ac9 by decide +kernel]
  rfl

theorem dec28 : Arm64.decode words[28]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) := by
  rw [show words[28]! = 0x910062c0 by decide +kernel]
  rfl

theorem dec29 : Arm64.decode words[29]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) := by
  rw [show words[29]! = 0x910062e1 by decide +kernel]
  rfl

theorem dec30 : Arm64.decode words[30]! = some (.moveWide .W64 .MOVZ (.gpr 2) 32 0) := by
  rw [show words[30]! = 0xd2800402 by decide +kernel]
  rfl

theorem dec31 : Arm64.decode words[31]! = some (.str .X64 (.gpr 2) (.Offset .sp 96)) := by
  rw [show words[31]! = 0xf90033e2 by decide +kernel]
  rfl

theorem dec32 : Arm64.decode words[32]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show words[32]! = 0x8b020002 by decide +kernel]
  rfl

theorem dec33 : Arm64.decode words[33]! = some (.str .X64 (.gpr 2) (.Offset .sp 104)) := by
  rw [show words[33]! = 0xf90037e2 by decide +kernel]
  rfl

theorem dec34 : Arm64.decode words[34]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show words[34]! = 0xaa010002 by decide +kernel]
  rfl

theorem dec35 : Arm64.decode words[35]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show words[35]! = 0xf240085f by decide +kernel]
  rfl

theorem dec36 : Arm64.decode words[36]! = some (.bCond .NE 20) := by
  rw [show words[36]! = 0x540000a1 by decide +kernel]
  rfl

theorem dec37 : Arm64.decode words[37]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) := by
  rw [show words[37]! = 0x910183e2 by decide +kernel]
  rfl

theorem dec38 : Arm64.decode words[38]! = some (.bl (-54840)) := by
  rw [show words[38]! = 0x97ffca72 by decide +kernel]
  rfl

theorem dec39 : Arm64.decode words[39]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := by
  rw [show words[39]! = 0xf94037e0 by decide +kernel]
  rfl

theorem dec40 : Arm64.decode words[40]! = some (.b 52) := by
  rw [show words[40]! = 0x1400000d by decide +kernel]
  rfl

theorem dec41 : Arm64.decode words[41]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) := by
  rw [show words[41]! = 0xf94033e2 by decide +kernel]
  rfl

theorem dec42 : Arm64.decode words[42]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show words[42]! = 0xf100205f by decide +kernel]
  rfl

theorem dec43 : Arm64.decode words[43]! = some (.bCond .CC 20) := by
  rw [show words[43]! = 0x540000a3 by decide +kernel]
  rfl

theorem dec44 : Arm64.decode words[44]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show words[44]! = 0xf8408423 by decide +kernel]
  rfl

theorem dec45 : Arm64.decode words[45]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show words[45]! = 0xf8008403 by decide +kernel]
  rfl

theorem dec46 : Arm64.decode words[46]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show words[46]! = 0xd1002042 by decide +kernel]
  rfl

theorem dec47 : Arm64.decode words[47]! = some (.b (-20)) := by
  rw [show words[47]! = 0x17fffffb by decide +kernel]
  rfl

theorem dec48 : Arm64.decode words[48]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show words[48]! = 0xb40000a2 by decide +kernel]
  rfl

theorem dec49 : Arm64.decode words[49]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show words[49]! = 0x38401423 by decide +kernel]
  rfl

theorem dec50 : Arm64.decode words[50]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show words[50]! = 0x38001403 by decide +kernel]
  rfl

theorem dec51 : Arm64.decode words[51]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show words[51]! = 0xd1000442 by decide +kernel]
  rfl

theorem dec52 : Arm64.decode words[52]! = some (.b (-16)) := by
  rw [show words[52]! = 0x17fffffc by decide +kernel]
  rfl

theorem dec53 : Arm64.decode words[53]! = some (.str .X64 (.gpr 21) (.Offset (.gpr 22) 56)) := by
  rw [show words[53]! = 0xf9001ed5 by decide +kernel]
  rfl

theorem dec54 : Arm64.decode words[54]! = some (.addSubImm .W64 .ADD (.gpr 24) (.gpr 22) 64 false) := by
  rw [show words[54]! = 0x910102d8 by decide +kernel]
  rfl

theorem dec55 : Arm64.decode words[55]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0) := by
  rw [show words[55]! = 0xaa1803e0 by decide +kernel]
  rfl

theorem dec56 : Arm64.decode words[56]! = some (.moveWide .W64 .MOVZ (.gpr 1) 1 0) := by
  rw [show words[56]! = 0xd2800021 by decide +kernel]
  rfl

theorem dec57 : Arm64.decode words[57]! = some (.bl (-54212)) := by
  rw [show words[57]! = 0x97ffcb0f by decide +kernel]
  rfl

theorem dec58 : Arm64.decode words[58]! = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 24) 0)) := by
  rw [show words[58]! = 0x39400309 by decide +kernel]
  rfl

theorem dec59 : Arm64.decode words[59]! = some (.logicalImm .W32 .ORR (.gpr 9) (.gpr 9) 549755814016) := by
  rw [show words[59]! = 0x32190129 by decide +kernel]
  rfl

theorem dec60 : Arm64.decode words[60]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 24) 0)) := by
  rw [show words[60]! = 0x39000309 by decide +kernel]
  rfl

theorem dec61 : Arm64.decode words[61]! = some (.str .W32 .xzr (.UnscaledOffset (.gpr 24) 1)) := by
  rw [show words[61]! = 0xb800131f by decide +kernel]
  rfl

theorem dec62 : Arm64.decode words[62]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 24)) := by
  rw [show words[62]! = 0xf9400e82 by decide +kernel]
  rfl

theorem dec63 : Arm64.decode words[63]! = some (.str .B8 (.gpr 2) (.Offset (.gpr 24) 5)) := by
  rw [show words[63]! = 0x39001702 by decide +kernel]
  rfl

theorem dec64 : Arm64.decode words[64]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 24) 6 false) := by
  rw [show words[64]! = 0x91001b00 by decide +kernel]
  rfl

theorem dec65 : Arm64.decode words[65]! = some (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 20) 16)) := by
  rw [show words[65]! = 0xf9400a81 by decide +kernel]
  rfl

theorem dec66 : Arm64.decode words[66]! = some (.str .X64 (.gpr 2) (.Offset .sp 96)) := by
  rw [show words[66]! = 0xf90033e2 by decide +kernel]
  rfl

theorem dec67 : Arm64.decode words[67]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show words[67]! = 0x8b020002 by decide +kernel]
  rfl

theorem dec68 : Arm64.decode words[68]! = some (.str .X64 (.gpr 2) (.Offset .sp 104)) := by
  rw [show words[68]! = 0xf90037e2 by decide +kernel]
  rfl

theorem dec69 : Arm64.decode words[69]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show words[69]! = 0xaa010002 by decide +kernel]
  rfl

theorem dec70 : Arm64.decode words[70]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show words[70]! = 0xf240085f by decide +kernel]
  rfl

theorem dec71 : Arm64.decode words[71]! = some (.bCond .NE 20) := by
  rw [show words[71]! = 0x540000a1 by decide +kernel]
  rfl

theorem dec72 : Arm64.decode words[72]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) := by
  rw [show words[72]! = 0x910183e2 by decide +kernel]
  rfl

theorem dec73 : Arm64.decode words[73]! = some (.bl (-54980)) := by
  rw [show words[73]! = 0x97ffca4f by decide +kernel]
  rfl

theorem dec74 : Arm64.decode words[74]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := by
  rw [show words[74]! = 0xf94037e0 by decide +kernel]
  rfl

theorem dec75 : Arm64.decode words[75]! = some (.b 52) := by
  rw [show words[75]! = 0x1400000d by decide +kernel]
  rfl

theorem dec76 : Arm64.decode words[76]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) := by
  rw [show words[76]! = 0xf94033e2 by decide +kernel]
  rfl

theorem dec77 : Arm64.decode words[77]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show words[77]! = 0xf100205f by decide +kernel]
  rfl

theorem dec78 : Arm64.decode words[78]! = some (.bCond .CC 20) := by
  rw [show words[78]! = 0x540000a3 by decide +kernel]
  rfl

theorem dec79 : Arm64.decode words[79]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show words[79]! = 0xf8408423 by decide +kernel]
  rfl

theorem dec80 : Arm64.decode words[80]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show words[80]! = 0xf8008403 by decide +kernel]
  rfl

theorem dec81 : Arm64.decode words[81]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show words[81]! = 0xd1002042 by decide +kernel]
  rfl

theorem dec82 : Arm64.decode words[82]! = some (.b (-20)) := by
  rw [show words[82]! = 0x17fffffb by decide +kernel]
  rfl

theorem dec83 : Arm64.decode words[83]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show words[83]! = 0xb40000a2 by decide +kernel]
  rfl

theorem dec84 : Arm64.decode words[84]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show words[84]! = 0x38401423 by decide +kernel]
  rfl

theorem dec85 : Arm64.decode words[85]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show words[85]! = 0x38001403 by decide +kernel]
  rfl

theorem dec86 : Arm64.decode words[86]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show words[86]! = 0xd1000442 by decide +kernel]
  rfl

theorem dec87 : Arm64.decode words[87]! = some (.b (-16)) := by
  rw [show words[87]! = 0x17fffffc by decide +kernel]
  rfl

theorem dec88 : Arm64.decode words[88]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 8)) := by
  rw [show words[88]! = 0xf9400682 by decide +kernel]
  rfl

theorem dec89 : Arm64.decode words[89]! = some (.str .B8 (.gpr 2) (.PostIndex (.gpr 0) 1)) := by
  rw [show words[89]! = 0x38001402 by decide +kernel]
  rfl

theorem dec90 : Arm64.decode words[90]! = some (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 20) 0)) := by
  rw [show words[90]! = 0xf9400281 by decide +kernel]
  rfl

theorem dec91 : Arm64.decode words[91]! = some (.str .X64 (.gpr 2) (.Offset .sp 96)) := by
  rw [show words[91]! = 0xf90033e2 by decide +kernel]
  rfl

theorem dec92 : Arm64.decode words[92]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show words[92]! = 0x8b020002 by decide +kernel]
  rfl

theorem dec93 : Arm64.decode words[93]! = some (.str .X64 (.gpr 2) (.Offset .sp 104)) := by
  rw [show words[93]! = 0xf90037e2 by decide +kernel]
  rfl

theorem dec94 : Arm64.decode words[94]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show words[94]! = 0xaa010002 by decide +kernel]
  rfl

theorem dec95 : Arm64.decode words[95]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show words[95]! = 0xf240085f by decide +kernel]
  rfl

theorem dec96 : Arm64.decode words[96]! = some (.bCond .NE 20) := by
  rw [show words[96]! = 0x540000a1 by decide +kernel]
  rfl

theorem dec97 : Arm64.decode words[97]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) := by
  rw [show words[97]! = 0x910183e2 by decide +kernel]
  rfl

theorem dec98 : Arm64.decode words[98]! = some (.bl (-55080)) := by
  rw [show words[98]! = 0x97ffca36 by decide +kernel]
  rfl

theorem dec99 : Arm64.decode words[99]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := by
  rw [show words[99]! = 0xf94037e0 by decide +kernel]
  rfl

theorem dec100 : Arm64.decode words[100]! = some (.b 52) := by
  rw [show words[100]! = 0x1400000d by decide +kernel]
  rfl

theorem dec101 : Arm64.decode words[101]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) := by
  rw [show words[101]! = 0xf94033e2 by decide +kernel]
  rfl

theorem dec102 : Arm64.decode words[102]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show words[102]! = 0xf100205f by decide +kernel]
  rfl

theorem dec103 : Arm64.decode words[103]! = some (.bCond .CC 20) := by
  rw [show words[103]! = 0x540000a3 by decide +kernel]
  rfl

theorem dec104 : Arm64.decode words[104]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show words[104]! = 0xf8408423 by decide +kernel]
  rfl

theorem dec105 : Arm64.decode words[105]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show words[105]! = 0xf8008403 by decide +kernel]
  rfl

theorem dec106 : Arm64.decode words[106]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show words[106]! = 0xd1002042 by decide +kernel]
  rfl

theorem dec107 : Arm64.decode words[107]! = some (.b (-20)) := by
  rw [show words[107]! = 0x17fffffb by decide +kernel]
  rfl

theorem dec108 : Arm64.decode words[108]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show words[108]! = 0xb40000a2 by decide +kernel]
  rfl

theorem dec109 : Arm64.decode words[109]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show words[109]! = 0x38401423 by decide +kernel]
  rfl

theorem dec110 : Arm64.decode words[110]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show words[110]! = 0x38001403 by decide +kernel]
  rfl

theorem dec111 : Arm64.decode words[111]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show words[111]! = 0xd1000442 by decide +kernel]
  rfl

theorem dec112 : Arm64.decode words[112]! = some (.b (-16)) := by
  rw [show words[112]! = 0x17fffffc by decide +kernel]
  rfl

theorem dec113 : Arm64.decode words[113]! = some (.str .B8 .xzr (.Offset (.gpr 0) 0)) := by
  rw [show words[113]! = 0x3900001f by decide +kernel]
  rfl

theorem dec114 : Arm64.decode words[114]! = some (.str .B8 .xzr (.Offset (.gpr 0) 1)) := by
  rw [show words[114]! = 0x3900041f by decide +kernel]
  rfl

theorem dec115 : Arm64.decode words[115]! = some (.str .B8 .xzr (.Offset (.gpr 0) 2)) := by
  rw [show words[115]! = 0x3900081f by decide +kernel]
  rfl

theorem dec116 : Arm64.decode words[116]! = some (.moveWide .W32 .MOVZ (.gpr 9) 1 0) := by
  rw [show words[116]! = 0x52800029 by decide +kernel]
  rfl

theorem dec117 : Arm64.decode words[117]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 0) 3)) := by
  rw [show words[117]! = 0x39000c09 by decide +kernel]
  rfl

theorem dec118 : Arm64.decode words[118]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show words[118]! = 0xa94573fb by decide +kernel]
  rfl

theorem dec119 : Arm64.decode words[119]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show words[119]! = 0xa9446bf9 by decide +kernel]
  rfl

theorem dec120 : Arm64.decode words[120]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show words[120]! = 0xa94363f7 by decide +kernel]
  rfl

theorem dec121 : Arm64.decode words[121]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show words[121]! = 0xa9425bf5 by decide +kernel]
  rfl

theorem dec122 : Arm64.decode words[122]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show words[122]! = 0xa94153f3 by decide +kernel]
  rfl

theorem dec123 : Arm64.decode words[123]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) := by
  rw [show words[123]! = 0xa8c97bfd by decide +kernel]
  rfl

theorem dec124 : Arm64.decode words[124]! = some (.ret (.gpr 30)) := by
  rw [show words[124]! = 0xd65f03c0 by decide +kernel]
  rfl

end Quic.SendVN.ARM64
