import Proofs.QuicTlsHashARM64Registered
import Expected.QuicHkdfExtractARM64Program
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

variable {win : Bool}
theorem length (win : Bool) : (words win).length = 105 := by
  cases win <;> rfl

theorem HasImage.fetched (h : HasImage win base m) (fit : k < 105)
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

theorem dec0 (win : Bool) : Arm64.decode (words win)[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) := by
  rw [show (words win)[0]! = 0xa9b97bfd by cases win <;> decide +kernel]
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

theorem dec7 (win : Bool) : Arm64.decode (words win)[7]! = some (.addSubImm .W64 .SUB .sp .sp 272 false) := by
  rw [show (words win)[7]! = 0xd10443ff by cases win <;> decide +kernel]
  rfl

theorem dec8 (win : Bool) : Arm64.decode (words win)[8]! = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := by
  rw [show (words win)[8]! = 0xaa0003f3 by cases win <;> decide +kernel]
  rfl

theorem dec9 (win : Bool) : Arm64.decode (words win)[9]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) := by
  rw [show (words win)[9]! = 0xaa0103f4 by cases win <;> decide +kernel]
  rfl

theorem dec10 (win : Bool) : Arm64.decode (words win)[10]! = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) := by
  rw [show (words win)[10]! = 0xaa0203f5 by cases win <;> decide +kernel]
  rfl

theorem dec11 (win : Bool) : Arm64.decode (words win)[11]! = some (.moveWide .W64 .MOVZ (.gpr 10) 32 0) := by
  rw [show (words win)[11]! = 0xd280040a by cases win <;> decide +kernel]
  rfl

theorem dec12 (win : Bool) : Arm64.decode (words win)[12]! = some (.str .X64 (.gpr 10) (.Offset .sp 16)) := by
  rw [show (words win)[12]! = 0xf9000bea by cases win <;> decide +kernel]
  rfl

theorem dec13 (win : Bool) : Arm64.decode (words win)[13]! = some (.moveWide .W64 .MOVZ (.gpr 17) 56 0) := by
  rw [show (words win)[13]! = 0xd2800711 by cases win <;> decide +kernel]
  rfl

theorem dec14 (win : Bool) : Arm64.decode (words win)[14]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 16) := by
  rw [show (words win)[14]! = 0xf2a00011 by cases win <;> decide +kernel]
  rfl

theorem dec15 (win : Bool) : Arm64.decode (words win)[15]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 32) := by
  rw [show (words win)[15]! = 0xf2c00011 by cases win <;> decide +kernel]
  rfl

theorem dec16 (win : Bool) : Arm64.decode (words win)[16]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 48) := by
  rw [show (words win)[16]! = 0xf2e00011 by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : Arm64.decode (words win)[17]! = some (.str .X64 (.gpr 17) (.Offset .sp 0)) := by
  rw [show (words win)[17]! = 0xf90003f1 by cases win <;> decide +kernel]
  rfl

theorem dec18 (win : Bool) : Arm64.decode (words win)[18]! = some (.moveWide .W64 .MOVZ (.gpr 17) 24 0) := by
  rw [show (words win)[18]! = 0xd2800311 by cases win <;> decide +kernel]
  rfl

theorem dec19 (win : Bool) : Arm64.decode (words win)[19]! = some (.str .X64 (.gpr 17) (.Offset .sp 8)) := by
  rw [show (words win)[19]! = 0xf90007f1 by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : Arm64.decode (words win)[20]! = some (.str .X64 (.gpr 10) (.Offset .sp 72)) := by
  rw [show (words win)[20]! = 0xf90027ea by cases win <;> decide +kernel]
  rfl

theorem dec21 (win : Bool) : Arm64.decode (words win)[21]! = some (.moveWide .W64 .MOVZ (.gpr 17) 56 0) := by
  rw [show (words win)[21]! = 0xd2800711 by cases win <;> decide +kernel]
  rfl

theorem dec22 (win : Bool) : Arm64.decode (words win)[22]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 16) := by
  rw [show (words win)[22]! = 0xf2a00011 by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : Arm64.decode (words win)[23]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 32) := by
  rw [show (words win)[23]! = 0xf2c00011 by cases win <;> decide +kernel]
  rfl

theorem dec24 (win : Bool) : Arm64.decode (words win)[24]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 48) := by
  rw [show (words win)[24]! = 0xf2e00011 by cases win <;> decide +kernel]
  rfl

theorem dec25 (win : Bool) : Arm64.decode (words win)[25]! = some (.str .X64 (.gpr 17) (.Offset .sp 56)) := by
  rw [show (words win)[25]! = 0xf9001ff1 by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : Arm64.decode (words win)[26]! = some (.moveWide .W64 .MOVZ (.gpr 17) 24 0) := by
  rw [show (words win)[26]! = 0xd2800311 by cases win <;> decide +kernel]
  rfl

theorem dec27 (win : Bool) : Arm64.decode (words win)[27]! = some (.str .X64 (.gpr 17) (.Offset .sp 64)) := by
  rw [show (words win)[27]! = 0xf90023f1 by cases win <;> decide +kernel]
  rfl

theorem dec28 (win : Bool) : Arm64.decode (words win)[28]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 24 false) := by
  rw [show (words win)[28]! = 0x910063e0 by cases win <;> decide +kernel]
  rfl

theorem dec29 (win : Bool) : Arm64.decode (words win)[29]! = some (.moveWide .W64 .MOVZ (.gpr 1) 32 0) := by
  rw [show (words win)[29]! = 0xd2800401 by cases win <;> decide +kernel]
  rfl

theorem dec30 (win : Bool) : Arm64.decode (words win)[30]! = some (.str .X64 (.gpr 1) (.Offset .sp 368)) := by
  rw [show (words win)[30]! = 0xf900bbe1 by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : Arm64.decode (words win)[31]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 368 false) := by
  rw [show (words win)[31]! = 0x9105c3e1 by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : Arm64.decode (words win)[32]! = some (.bl (-19808)) := by
  rw [show (words win)[32]! = 0x97ffeca8 by cases win <;> decide +kernel]
  rfl

theorem dec33 (win : Bool) : Arm64.decode (words win)[33]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 80 false) := by
  rw [show (words win)[33]! = 0x910143e0 by cases win <;> decide +kernel]
  rfl

theorem dec34 (win : Bool) : Arm64.decode (words win)[34]! = some (.moveWide .W64 .MOVZ (.gpr 1) 32 0) := by
  rw [show (words win)[34]! = 0xd2800401 by cases win <;> decide +kernel]
  rfl

theorem dec35 (win : Bool) : Arm64.decode (words win)[35]! = some (.str .X64 (.gpr 1) (.Offset .sp 368)) := by
  rw [show (words win)[35]! = 0xf900bbe1 by cases win <;> decide +kernel]
  rfl

theorem dec36 (win : Bool) : Arm64.decode (words win)[36]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 368 false) := by
  rw [show (words win)[36]! = 0x9105c3e1 by cases win <;> decide +kernel]
  rfl

theorem dec37 (win : Bool) : Arm64.decode (words win)[37]! = some (.bl (-19828)) := by
  rw [show (words win)[37]! = 0x97ffeca3 by cases win <;> decide +kernel]
  rfl

theorem dec38 (win : Bool) : Arm64.decode (words win)[38]! = some (.cbz .W64 false (.gpr 19) 104) := by
  rw [show (words win)[38]! = 0xb4000353 by cases win <;> decide +kernel]
  rfl

theorem dec39 (win : Bool) : Arm64.decode (words win)[39]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 24 false) := by
  rw [show (words win)[39]! = 0x910063e0 by cases win <;> decide +kernel]
  rfl

theorem dec40 (win : Bool) : Arm64.decode (words win)[40]! = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 19) .LSL 0) := by
  rw [show (words win)[40]! = 0xaa1303e1 by cases win <;> decide +kernel]
  rfl

theorem dec41 (win : Bool) : Arm64.decode (words win)[41]! = some (.moveWide .W64 .MOVZ (.gpr 2) 32 0) := by
  rw [show (words win)[41]! = 0xd2800402 by cases win <;> decide +kernel]
  rfl

theorem dec42 (win : Bool) : Arm64.decode (words win)[42]! = some (.str .X64 (.gpr 2) (.Offset .sp 368)) := by
  rw [show (words win)[42]! = 0xf900bbe2 by cases win <;> decide +kernel]
  rfl

theorem dec43 (win : Bool) : Arm64.decode (words win)[43]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[43]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec44 (win : Bool) : Arm64.decode (words win)[44]! = some (.str .X64 (.gpr 2) (.Offset .sp 376)) := by
  rw [show (words win)[44]! = 0xf900bfe2 by cases win <;> decide +kernel]
  rfl

theorem dec45 (win : Bool) : Arm64.decode (words win)[45]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[45]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec46 (win : Bool) : Arm64.decode (words win)[46]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[46]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec47 (win : Bool) : Arm64.decode (words win)[47]! = some (.bCond .NE 20) := by
  rw [show (words win)[47]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec48 (win : Bool) : Arm64.decode (words win)[48]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 368 false) := by
  rw [show (words win)[48]! = 0x9105c3e2 by cases win <;> decide +kernel]
  rfl

theorem dec49 (win : Bool) : Arm64.decode (words win)[49]! = some (.bl (-19940)) := by
  rw [show (words win)[49]! = 0x97ffec87 by cases win <;> decide +kernel]
  rfl

theorem dec50 (win : Bool) : Arm64.decode (words win)[50]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 376)) := by
  rw [show (words win)[50]! = 0xf940bfe0 by cases win <;> decide +kernel]
  rfl

theorem dec51 (win : Bool) : Arm64.decode (words win)[51]! = some (.b 52) := by
  rw [show (words win)[51]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec52 (win : Bool) : Arm64.decode (words win)[52]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 368)) := by
  rw [show (words win)[52]! = 0xf940bbe2 by cases win <;> decide +kernel]
  rfl

theorem dec53 (win : Bool) : Arm64.decode (words win)[53]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words win)[53]! = 0xf100205f by cases win <;> decide +kernel]
  rfl

theorem dec54 (win : Bool) : Arm64.decode (words win)[54]! = some (.bCond .CC 20) := by
  rw [show (words win)[54]! = 0x540000a3 by cases win <;> decide +kernel]
  rfl

theorem dec55 (win : Bool) : Arm64.decode (words win)[55]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words win)[55]! = 0xf8408423 by cases win <;> decide +kernel]
  rfl

theorem dec56 (win : Bool) : Arm64.decode (words win)[56]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words win)[56]! = 0xf8008403 by cases win <;> decide +kernel]
  rfl

theorem dec57 (win : Bool) : Arm64.decode (words win)[57]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words win)[57]! = 0xd1002042 by cases win <;> decide +kernel]
  rfl

theorem dec58 (win : Bool) : Arm64.decode (words win)[58]! = some (.b (-20)) := by
  rw [show (words win)[58]! = 0x17fffffb by cases win <;> decide +kernel]
  rfl

theorem dec59 (win : Bool) : Arm64.decode (words win)[59]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words win)[59]! = 0xb40000a2 by cases win <;> decide +kernel]
  rfl

theorem dec60 (win : Bool) : Arm64.decode (words win)[60]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show (words win)[60]! = 0x38401423 by cases win <;> decide +kernel]
  rfl

theorem dec61 (win : Bool) : Arm64.decode (words win)[61]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show (words win)[61]! = 0x38001403 by cases win <;> decide +kernel]
  rfl

theorem dec62 (win : Bool) : Arm64.decode (words win)[62]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show (words win)[62]! = 0xd1000442 by cases win <;> decide +kernel]
  rfl

theorem dec63 (win : Bool) : Arm64.decode (words win)[63]! = some (.b (-16)) := by
  rw [show (words win)[63]! = 0x17fffffc by cases win <;> decide +kernel]
  rfl

theorem dec64 (win : Bool) : Arm64.decode (words win)[64]! = some (.cbz .W64 false (.gpr 20) 104) := by
  rw [show (words win)[64]! = 0xb4000354 by cases win <;> decide +kernel]
  rfl

theorem dec65 (win : Bool) : Arm64.decode (words win)[65]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 80 false) := by
  rw [show (words win)[65]! = 0x910143e0 by cases win <;> decide +kernel]
  rfl

theorem dec66 (win : Bool) : Arm64.decode (words win)[66]! = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) := by
  rw [show (words win)[66]! = 0xaa1403e1 by cases win <;> decide +kernel]
  rfl

theorem dec67 (win : Bool) : Arm64.decode (words win)[67]! = some (.moveWide .W64 .MOVZ (.gpr 2) 32 0) := by
  rw [show (words win)[67]! = 0xd2800402 by cases win <;> decide +kernel]
  rfl

theorem dec68 (win : Bool) : Arm64.decode (words win)[68]! = some (.str .X64 (.gpr 2) (.Offset .sp 368)) := by
  rw [show (words win)[68]! = 0xf900bbe2 by cases win <;> decide +kernel]
  rfl

theorem dec69 (win : Bool) : Arm64.decode (words win)[69]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[69]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec70 (win : Bool) : Arm64.decode (words win)[70]! = some (.str .X64 (.gpr 2) (.Offset .sp 376)) := by
  rw [show (words win)[70]! = 0xf900bfe2 by cases win <;> decide +kernel]
  rfl

theorem dec71 (win : Bool) : Arm64.decode (words win)[71]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[71]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec72 (win : Bool) : Arm64.decode (words win)[72]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[72]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec73 (win : Bool) : Arm64.decode (words win)[73]! = some (.bCond .NE 20) := by
  rw [show (words win)[73]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec74 (win : Bool) : Arm64.decode (words win)[74]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 368 false) := by
  rw [show (words win)[74]! = 0x9105c3e2 by cases win <;> decide +kernel]
  rfl

theorem dec75 (win : Bool) : Arm64.decode (words win)[75]! = some (.bl (-20044)) := by
  rw [show (words win)[75]! = 0x97ffec6d by cases win <;> decide +kernel]
  rfl

theorem dec76 (win : Bool) : Arm64.decode (words win)[76]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 376)) := by
  rw [show (words win)[76]! = 0xf940bfe0 by cases win <;> decide +kernel]
  rfl

theorem dec77 (win : Bool) : Arm64.decode (words win)[77]! = some (.b 52) := by
  rw [show (words win)[77]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec78 (win : Bool) : Arm64.decode (words win)[78]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 368)) := by
  rw [show (words win)[78]! = 0xf940bbe2 by cases win <;> decide +kernel]
  rfl

theorem dec79 (win : Bool) : Arm64.decode (words win)[79]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words win)[79]! = 0xf100205f by cases win <;> decide +kernel]
  rfl

theorem dec80 (win : Bool) : Arm64.decode (words win)[80]! = some (.bCond .CC 20) := by
  rw [show (words win)[80]! = 0x540000a3 by cases win <;> decide +kernel]
  rfl

theorem dec81 (win : Bool) : Arm64.decode (words win)[81]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words win)[81]! = 0xf8408423 by cases win <;> decide +kernel]
  rfl

theorem dec82 (win : Bool) : Arm64.decode (words win)[82]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words win)[82]! = 0xf8008403 by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : Arm64.decode (words win)[83]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words win)[83]! = 0xd1002042 by cases win <;> decide +kernel]
  rfl

theorem dec84 (win : Bool) : Arm64.decode (words win)[84]! = some (.b (-20)) := by
  rw [show (words win)[84]! = 0x17fffffb by cases win <;> decide +kernel]
  rfl

theorem dec85 (win : Bool) : Arm64.decode (words win)[85]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words win)[85]! = 0xb40000a2 by cases win <;> decide +kernel]
  rfl

theorem dec86 (win : Bool) : Arm64.decode (words win)[86]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show (words win)[86]! = 0x38401423 by cases win <;> decide +kernel]
  rfl

theorem dec87 (win : Bool) : Arm64.decode (words win)[87]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show (words win)[87]! = 0x38001403 by cases win <;> decide +kernel]
  rfl

theorem dec88 (win : Bool) : Arm64.decode (words win)[88]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show (words win)[88]! = 0xd1000442 by cases win <;> decide +kernel]
  rfl

theorem dec89 (win : Bool) : Arm64.decode (words win)[89]! = some (.b (-16)) := by
  rw [show (words win)[89]! = 0x17fffffc by cases win <;> decide +kernel]
  rfl

theorem dec90 (win : Bool) : Arm64.decode (words win)[90]! = some (.moveWide .W64 .MOVZ (.gpr 9) 160 0) := by
  rw [show (words win)[90]! = 0xd2801409 by cases win <;> decide +kernel]
  rfl

theorem dec91 (win : Bool) : Arm64.decode (words win)[91]! = some (.str .X64 (.gpr 9) (.Offset .sp 112)) := by
  rw [show (words win)[91]! = 0xf9003be9 by cases win <;> decide +kernel]
  rfl

theorem dec92 (win : Bool) : Arm64.decode (words win)[92]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) := by
  rw [show (words win)[92]! = 0x910003e0 by cases win <;> decide +kernel]
  rfl

theorem dec93 (win : Bool) : Arm64.decode (words win)[93]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 56 false) := by
  rw [show (words win)[93]! = 0x9100e3e1 by cases win <;> decide +kernel]
  rfl

theorem dec94 (win : Bool) : Arm64.decode (words win)[94]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 112 false) := by
  rw [show (words win)[94]! = 0x9101c3e2 by cases win <;> decide +kernel]
  rfl

theorem dec95 (win : Bool) : Arm64.decode (words win)[95]! = some (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 21) .LSL 0) := by
  rw [show (words win)[95]! = 0xaa1503e3 by cases win <;> decide +kernel]
  rfl

theorem dec96 (win : Bool) : Arm64.decode (words win)[96]! = some (.bl (if win then (-51344) else 57008)) := by
  cases win
  · rw [show (words false)[96]! = 0x940037ac by decide +kernel]
    rfl
  · rw [show (words true)[96]! = 0x97ffcddc by decide +kernel]
    rfl

theorem dec97 (win : Bool) : Arm64.decode (words win)[97]! = some (.addSubImm .W64 .ADD .sp .sp 272 false) := by
  rw [show (words win)[97]! = 0x910443ff by cases win <;> decide +kernel]
  rfl

theorem dec98 (win : Bool) : Arm64.decode (words win)[98]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[98]! = 0xa94573fb by cases win <;> decide +kernel]
  rfl

theorem dec99 (win : Bool) : Arm64.decode (words win)[99]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[99]! = 0xa9446bf9 by cases win <;> decide +kernel]
  rfl

theorem dec100 (win : Bool) : Arm64.decode (words win)[100]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[100]! = 0xa94363f7 by cases win <;> decide +kernel]
  rfl

theorem dec101 (win : Bool) : Arm64.decode (words win)[101]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[101]! = 0xa9425bf5 by cases win <;> decide +kernel]
  rfl

theorem dec102 (win : Bool) : Arm64.decode (words win)[102]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[102]! = 0xa94153f3 by cases win <;> decide +kernel]
  rfl

theorem dec103 (win : Bool) : Arm64.decode (words win)[103]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := by
  rw [show (words win)[103]! = 0xa8c77bfd by cases win <;> decide +kernel]
  rfl

theorem dec104 (win : Bool) : Arm64.decode (words win)[104]! = some (.ret (.gpr 30)) := by
  rw [show (words win)[104]! = 0xd65f03c0 by cases win <;> decide +kernel]
  rfl

end Quic.HkdfExtract.ARM64
