import Proofs.QuicTlsHashARM64Registered
import Expected.QuicExpandLabelARM64Program
namespace Quic.ExpandLabel.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

variable {win : Bool}
theorem length (win : Bool) : (words win).length = 142 := by
  cases win <;> rfl

theorem HasImage.fetched (h : HasImage win base m) (fit : k < 142)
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

theorem dec7 (win : Bool) : Arm64.decode (words win)[7]! = some (.addSubImm .W64 .SUB .sp .sp 464 false) := by
  rw [show (words win)[7]! = 0xd10743ff by cases win <;> decide +kernel]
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

theorem dec11 (win : Bool) : Arm64.decode (words win)[11]! = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0) := by
  rw [show (words win)[11]! = 0xaa0303f6 by cases win <;> decide +kernel]
  rfl

theorem dec12 (win : Bool) : Arm64.decode (words win)[12]! = some (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 4) .LSL 0) := by
  rw [show (words win)[12]! = 0xaa0403f7 by cases win <;> decide +kernel]
  rfl

theorem dec13 (win : Bool) : Arm64.decode (words win)[13]! = some (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 5) .LSL 0) := by
  rw [show (words win)[13]! = 0xaa0503f8 by cases win <;> decide +kernel]
  rfl

theorem dec14 (win : Bool) : Arm64.decode (words win)[14]! = some (.logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 6) .LSL 0) := by
  rw [show (words win)[14]! = 0xaa0603f9 by cases win <;> decide +kernel]
  rfl

theorem dec15 (win : Bool) : Arm64.decode (words win)[15]! = some (.moveWide .W64 .MOVZ (.gpr 10) 32 0) := by
  rw [show (words win)[15]! = 0xd280040a by cases win <;> decide +kernel]
  rfl

theorem dec16 (win : Bool) : Arm64.decode (words win)[16]! = some (.str .X64 (.gpr 10) (.Offset .sp 16)) := by
  rw [show (words win)[16]! = 0xf9000bea by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : Arm64.decode (words win)[17]! = some (.moveWide .W64 .MOVZ (.gpr 17) 56 0) := by
  rw [show (words win)[17]! = 0xd2800711 by cases win <;> decide +kernel]
  rfl

theorem dec18 (win : Bool) : Arm64.decode (words win)[18]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 16) := by
  rw [show (words win)[18]! = 0xf2a00011 by cases win <;> decide +kernel]
  rfl

theorem dec19 (win : Bool) : Arm64.decode (words win)[19]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 32) := by
  rw [show (words win)[19]! = 0xf2c00011 by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : Arm64.decode (words win)[20]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 48) := by
  rw [show (words win)[20]! = 0xf2e00011 by cases win <;> decide +kernel]
  rfl

theorem dec21 (win : Bool) : Arm64.decode (words win)[21]! = some (.str .X64 (.gpr 17) (.Offset .sp 0)) := by
  rw [show (words win)[21]! = 0xf90003f1 by cases win <;> decide +kernel]
  rfl

theorem dec22 (win : Bool) : Arm64.decode (words win)[22]! = some (.moveWide .W64 .MOVZ (.gpr 17) 24 0) := by
  rw [show (words win)[22]! = 0xd2800311 by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : Arm64.decode (words win)[23]! = some (.str .X64 (.gpr 17) (.Offset .sp 8)) := by
  rw [show (words win)[23]! = 0xf90007f1 by cases win <;> decide +kernel]
  rfl

theorem dec24 (win : Bool) : Arm64.decode (words win)[24]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 19) 0)) := by
  rw [show (words win)[24]! = 0xa9402a69 by cases win <;> decide +kernel]
  rfl

theorem dec25 (win : Bool) : Arm64.decode (words win)[25]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 24)) := by
  rw [show (words win)[25]! = 0xa901abe9 by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : Arm64.decode (words win)[26]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 19) 16)) := by
  rw [show (words win)[26]! = 0xa9412a69 by cases win <;> decide +kernel]
  rfl

theorem dec27 (win : Bool) : Arm64.decode (words win)[27]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 40)) := by
  rw [show (words win)[27]! = 0xa902abe9 by cases win <;> decide +kernel]
  rfl

theorem dec28 (win : Bool) : Arm64.decode (words win)[28]! = some (.addSubImm .W64 .ADD (.gpr 26) .sp 80 false) := by
  rw [show (words win)[28]! = 0x910143fa by cases win <;> decide +kernel]
  rfl

theorem dec29 (win : Bool) : Arm64.decode (words win)[29]! = some (.bitfield .W64 .UBFM (.gpr 9) (.gpr 24) 8 63) := by
  rw [show (words win)[29]! = 0xd348ff09 by cases win <;> decide +kernel]
  rfl

theorem dec30 (win : Bool) : Arm64.decode (words win)[30]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 26) 0)) := by
  rw [show (words win)[30]! = 0x39000349 by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : Arm64.decode (words win)[31]! = some (.str .B8 (.gpr 24) (.Offset (.gpr 26) 1)) := by
  rw [show (words win)[31]! = 0x39000758 by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : Arm64.decode (words win)[32]! = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 21) 6 false) := by
  rw [show (words win)[32]! = 0x91001aa9 by cases win <;> decide +kernel]
  rfl

theorem dec33 (win : Bool) : Arm64.decode (words win)[33]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 26) 2)) := by
  rw [show (words win)[33]! = 0x39000b49 by cases win <;> decide +kernel]
  rfl

theorem dec34 (win : Bool) : Arm64.decode (words win)[34]! = some (.moveWide .W64 .MOVZ (.gpr 9) 27764 0) := by
  rw [show (words win)[34]! = 0xd28d8e89 by cases win <;> decide +kernel]
  rfl

theorem dec35 (win : Bool) : Arm64.decode (words win)[35]! = some (.moveWide .W64 .MOVK (.gpr 9) 12659 16) := by
  rw [show (words win)[35]! = 0xf2a62e69 by cases win <;> decide +kernel]
  rfl

theorem dec36 (win : Bool) : Arm64.decode (words win)[36]! = some (.moveWide .W64 .MOVK (.gpr 9) 8243 32) := by
  rw [show (words win)[36]! = 0xf2c40669 by cases win <;> decide +kernel]
  rfl

theorem dec37 (win : Bool) : Arm64.decode (words win)[37]! = some (.moveWide .W64 .MOVK (.gpr 9) 0 48) := by
  rw [show (words win)[37]! = 0xf2e00009 by cases win <;> decide +kernel]
  rfl

theorem dec38 (win : Bool) : Arm64.decode (words win)[38]! = some (.str .X64 (.gpr 9) (.UnscaledOffset (.gpr 26) 3)) := by
  rw [show (words win)[38]! = 0xf8003349 by cases win <;> decide +kernel]
  rfl

theorem dec39 (win : Bool) : Arm64.decode (words win)[39]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 26) 9 false) := by
  rw [show (words win)[39]! = 0x91002740 by cases win <;> decide +kernel]
  rfl

theorem dec40 (win : Bool) : Arm64.decode (words win)[40]! = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0) := by
  rw [show (words win)[40]! = 0xaa1403e1 by cases win <;> decide +kernel]
  rfl

theorem dec41 (win : Bool) : Arm64.decode (words win)[41]! = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0) := by
  rw [show (words win)[41]! = 0xaa1503e2 by cases win <;> decide +kernel]
  rfl

theorem dec42 (win : Bool) : Arm64.decode (words win)[42]! = some (.str .X64 (.gpr 2) (.Offset .sp 560)) := by
  rw [show (words win)[42]! = 0xf9011be2 by cases win <;> decide +kernel]
  rfl

theorem dec43 (win : Bool) : Arm64.decode (words win)[43]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[43]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec44 (win : Bool) : Arm64.decode (words win)[44]! = some (.str .X64 (.gpr 2) (.Offset .sp 568)) := by
  rw [show (words win)[44]! = 0xf9011fe2 by cases win <;> decide +kernel]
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

theorem dec48 (win : Bool) : Arm64.decode (words win)[48]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 560 false) := by
  rw [show (words win)[48]! = 0x9108c3e2 by cases win <;> decide +kernel]
  rfl

theorem dec49 (win : Bool) : Arm64.decode (words win)[49]! = some (.bl (-2724)) := by
  rw [show (words win)[49]! = 0x97fffd57 by cases win <;> decide +kernel]
  rfl

theorem dec50 (win : Bool) : Arm64.decode (words win)[50]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 568)) := by
  rw [show (words win)[50]! = 0xf9411fe0 by cases win <;> decide +kernel]
  rfl

theorem dec51 (win : Bool) : Arm64.decode (words win)[51]! = some (.b 52) := by
  rw [show (words win)[51]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec52 (win : Bool) : Arm64.decode (words win)[52]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 560)) := by
  rw [show (words win)[52]! = 0xf9411be2 by cases win <;> decide +kernel]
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

theorem dec64 (win : Bool) : Arm64.decode (words win)[64]! = some (.str .B8 (.gpr 23) (.PostIndex (.gpr 0) 1)) := by
  rw [show (words win)[64]! = 0x38001417 by cases win <;> decide +kernel]
  rfl

theorem dec65 (win : Bool) : Arm64.decode (words win)[65]! = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0) := by
  rw [show (words win)[65]! = 0xaa1603e1 by cases win <;> decide +kernel]
  rfl

theorem dec66 (win : Bool) : Arm64.decode (words win)[66]! = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0) := by
  rw [show (words win)[66]! = 0xaa1703e2 by cases win <;> decide +kernel]
  rfl

theorem dec67 (win : Bool) : Arm64.decode (words win)[67]! = some (.str .X64 (.gpr 2) (.Offset .sp 560)) := by
  rw [show (words win)[67]! = 0xf9011be2 by cases win <;> decide +kernel]
  rfl

theorem dec68 (win : Bool) : Arm64.decode (words win)[68]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[68]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec69 (win : Bool) : Arm64.decode (words win)[69]! = some (.str .X64 (.gpr 2) (.Offset .sp 568)) := by
  rw [show (words win)[69]! = 0xf9011fe2 by cases win <;> decide +kernel]
  rfl

theorem dec70 (win : Bool) : Arm64.decode (words win)[70]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[70]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec71 (win : Bool) : Arm64.decode (words win)[71]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[71]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec72 (win : Bool) : Arm64.decode (words win)[72]! = some (.bCond .NE 20) := by
  rw [show (words win)[72]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec73 (win : Bool) : Arm64.decode (words win)[73]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 560 false) := by
  rw [show (words win)[73]! = 0x9108c3e2 by cases win <;> decide +kernel]
  rfl

theorem dec74 (win : Bool) : Arm64.decode (words win)[74]! = some (.bl (-2824)) := by
  rw [show (words win)[74]! = 0x97fffd3e by cases win <;> decide +kernel]
  rfl

theorem dec75 (win : Bool) : Arm64.decode (words win)[75]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 568)) := by
  rw [show (words win)[75]! = 0xf9411fe0 by cases win <;> decide +kernel]
  rfl

theorem dec76 (win : Bool) : Arm64.decode (words win)[76]! = some (.b 52) := by
  rw [show (words win)[76]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec77 (win : Bool) : Arm64.decode (words win)[77]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 560)) := by
  rw [show (words win)[77]! = 0xf9411be2 by cases win <;> decide +kernel]
  rfl

theorem dec78 (win : Bool) : Arm64.decode (words win)[78]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words win)[78]! = 0xf100205f by cases win <;> decide +kernel]
  rfl

theorem dec79 (win : Bool) : Arm64.decode (words win)[79]! = some (.bCond .CC 20) := by
  rw [show (words win)[79]! = 0x540000a3 by cases win <;> decide +kernel]
  rfl

theorem dec80 (win : Bool) : Arm64.decode (words win)[80]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words win)[80]! = 0xf8408423 by cases win <;> decide +kernel]
  rfl

theorem dec81 (win : Bool) : Arm64.decode (words win)[81]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words win)[81]! = 0xf8008403 by cases win <;> decide +kernel]
  rfl

theorem dec82 (win : Bool) : Arm64.decode (words win)[82]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words win)[82]! = 0xd1002042 by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : Arm64.decode (words win)[83]! = some (.b (-20)) := by
  rw [show (words win)[83]! = 0x17fffffb by cases win <;> decide +kernel]
  rfl

theorem dec84 (win : Bool) : Arm64.decode (words win)[84]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words win)[84]! = 0xb40000a2 by cases win <;> decide +kernel]
  rfl

theorem dec85 (win : Bool) : Arm64.decode (words win)[85]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show (words win)[85]! = 0x38401423 by cases win <;> decide +kernel]
  rfl

theorem dec86 (win : Bool) : Arm64.decode (words win)[86]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show (words win)[86]! = 0x38001403 by cases win <;> decide +kernel]
  rfl

theorem dec87 (win : Bool) : Arm64.decode (words win)[87]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show (words win)[87]! = 0xd1000442 by cases win <;> decide +kernel]
  rfl

theorem dec88 (win : Bool) : Arm64.decode (words win)[88]! = some (.b (-16)) := by
  rw [show (words win)[88]! = 0x17fffffc by cases win <;> decide +kernel]
  rfl

theorem dec89 (win : Bool) : Arm64.decode (words win)[89]! = some (.addSubShift .W64 .SUB (.gpr 9) (.gpr 0) (.gpr 26) .LSL 0) := by
  rw [show (words win)[89]! = 0xcb1a0009 by cases win <;> decide +kernel]
  rfl

theorem dec90 (win : Bool) : Arm64.decode (words win)[90]! = some (.str .X64 (.gpr 9) (.Offset .sp 72)) := by
  rw [show (words win)[90]! = 0xf90027e9 by cases win <;> decide +kernel]
  rfl

theorem dec91 (win : Bool) : Arm64.decode (words win)[91]! = some (.moveWide .W64 .MOVZ (.gpr 17) 104 0) := by
  rw [show (words win)[91]! = 0xd2800d11 by cases win <;> decide +kernel]
  rfl

theorem dec92 (win : Bool) : Arm64.decode (words win)[92]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 16) := by
  rw [show (words win)[92]! = 0xf2a00011 by cases win <;> decide +kernel]
  rfl

theorem dec93 (win : Bool) : Arm64.decode (words win)[93]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 32) := by
  rw [show (words win)[93]! = 0xf2c00011 by cases win <;> decide +kernel]
  rfl

theorem dec94 (win : Bool) : Arm64.decode (words win)[94]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 48) := by
  rw [show (words win)[94]! = 0xf2e00011 by cases win <;> decide +kernel]
  rfl

theorem dec95 (win : Bool) : Arm64.decode (words win)[95]! = some (.str .X64 (.gpr 17) (.Offset .sp 56)) := by
  rw [show (words win)[95]! = 0xf9001ff1 by cases win <;> decide +kernel]
  rfl

theorem dec96 (win : Bool) : Arm64.decode (words win)[96]! = some (.moveWide .W64 .MOVZ (.gpr 17) 24 0) := by
  rw [show (words win)[96]! = 0xd2800311 by cases win <;> decide +kernel]
  rfl

theorem dec97 (win : Bool) : Arm64.decode (words win)[97]! = some (.str .X64 (.gpr 17) (.Offset .sp 64)) := by
  rw [show (words win)[97]! = 0xf90023f1 by cases win <;> decide +kernel]
  rfl

theorem dec98 (win : Bool) : Arm64.decode (words win)[98]! = some (.str .X64 (.gpr 24) (.Offset .sp 160)) := by
  rw [show (words win)[98]! = 0xf90053f8 by cases win <;> decide +kernel]
  rfl

theorem dec99 (win : Bool) : Arm64.decode (words win)[99]! = some (.moveWide .W64 .MOVZ (.gpr 9) 208 0) := by
  rw [show (words win)[99]! = 0xd2801a09 by cases win <;> decide +kernel]
  rfl

theorem dec100 (win : Bool) : Arm64.decode (words win)[100]! = some (.str .X64 (.gpr 9) (.Offset .sp 168)) := by
  rw [show (words win)[100]! = 0xf90057e9 by cases win <;> decide +kernel]
  rfl

theorem dec101 (win : Bool) : Arm64.decode (words win)[101]! = some (.moveWide .W64 .MOVZ (.gpr 9) 88 0) := by
  rw [show (words win)[101]! = 0xd2800b09 by cases win <;> decide +kernel]
  rfl

theorem dec102 (win : Bool) : Arm64.decode (words win)[102]! = some (.str .X64 (.gpr 9) (.Offset .sp 376)) := by
  rw [show (words win)[102]! = 0xf900bfe9 by cases win <;> decide +kernel]
  rfl

theorem dec103 (win : Bool) : Arm64.decode (words win)[103]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) := by
  rw [show (words win)[103]! = 0x910003e0 by cases win <;> decide +kernel]
  rfl

theorem dec104 (win : Bool) : Arm64.decode (words win)[104]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 56 false) := by
  rw [show (words win)[104]! = 0x9100e3e1 by cases win <;> decide +kernel]
  rfl

theorem dec105 (win : Bool) : Arm64.decode (words win)[105]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 160 false) := by
  rw [show (words win)[105]! = 0x910283e2 by cases win <;> decide +kernel]
  rfl

theorem dec106 (win : Bool) : Arm64.decode (words win)[106]! = some (.addSubImm .W64 .ADD (.gpr 3) .sp 168 false) := by
  rw [show (words win)[106]! = 0x9102a3e3 by cases win <;> decide +kernel]
  rfl

theorem dec107 (win : Bool) : Arm64.decode (words win)[107]! = some (.addSubImm .W64 .ADD (.gpr 4) .sp 376 false) := by
  rw [show (words win)[107]! = 0x9105e3e4 by cases win <;> decide +kernel]
  rfl

theorem dec108 (win : Bool) : Arm64.decode (words win)[108]! = some (.bl (if win then -34144 else 74208)) := by
  cases win
  · rw [show (words false)[108]! = 0x94004878 by decide +kernel]
    rfl
  · rw [show (words true)[108]! = 0x97ffdea8 by decide +kernel]
    rfl

theorem dec109 (win : Bool) : Arm64.decode (words win)[109]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 25) .LSL 0) := by
  rw [show (words win)[109]! = 0xaa1903e0 by cases win <;> decide +kernel]
  rfl

theorem dec110 (win : Bool) : Arm64.decode (words win)[110]! = some (.addSubImm .W64 .ADD (.gpr 1) .sp 400 false) := by
  rw [show (words win)[110]! = 0x910643e1 by cases win <;> decide +kernel]
  rfl

theorem dec111 (win : Bool) : Arm64.decode (words win)[111]! = some (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 24) .LSL 0) := by
  rw [show (words win)[111]! = 0xaa1803e2 by cases win <;> decide +kernel]
  rfl

theorem dec112 (win : Bool) : Arm64.decode (words win)[112]! = some (.str .X64 (.gpr 2) (.Offset .sp 560)) := by
  rw [show (words win)[112]! = 0xf9011be2 by cases win <;> decide +kernel]
  rfl

theorem dec113 (win : Bool) : Arm64.decode (words win)[113]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[113]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec114 (win : Bool) : Arm64.decode (words win)[114]! = some (.str .X64 (.gpr 2) (.Offset .sp 568)) := by
  rw [show (words win)[114]! = 0xf9011fe2 by cases win <;> decide +kernel]
  rfl

theorem dec115 (win : Bool) : Arm64.decode (words win)[115]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[115]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec116 (win : Bool) : Arm64.decode (words win)[116]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[116]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec117 (win : Bool) : Arm64.decode (words win)[117]! = some (.bCond .NE 20) := by
  rw [show (words win)[117]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec118 (win : Bool) : Arm64.decode (words win)[118]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 560 false) := by
  rw [show (words win)[118]! = 0x9108c3e2 by cases win <;> decide +kernel]
  rfl

theorem dec119 (win : Bool) : Arm64.decode (words win)[119]! = some (.bl (-3004)) := by
  rw [show (words win)[119]! = 0x97fffd11 by cases win <;> decide +kernel]
  rfl

theorem dec120 (win : Bool) : Arm64.decode (words win)[120]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 568)) := by
  rw [show (words win)[120]! = 0xf9411fe0 by cases win <;> decide +kernel]
  rfl

theorem dec121 (win : Bool) : Arm64.decode (words win)[121]! = some (.b 52) := by
  rw [show (words win)[121]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec122 (win : Bool) : Arm64.decode (words win)[122]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 560)) := by
  rw [show (words win)[122]! = 0xf9411be2 by cases win <;> decide +kernel]
  rfl

theorem dec123 (win : Bool) : Arm64.decode (words win)[123]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words win)[123]! = 0xf100205f by cases win <;> decide +kernel]
  rfl

theorem dec124 (win : Bool) : Arm64.decode (words win)[124]! = some (.bCond .CC 20) := by
  rw [show (words win)[124]! = 0x540000a3 by cases win <;> decide +kernel]
  rfl

theorem dec125 (win : Bool) : Arm64.decode (words win)[125]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words win)[125]! = 0xf8408423 by cases win <;> decide +kernel]
  rfl

theorem dec126 (win : Bool) : Arm64.decode (words win)[126]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words win)[126]! = 0xf8008403 by cases win <;> decide +kernel]
  rfl

theorem dec127 (win : Bool) : Arm64.decode (words win)[127]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words win)[127]! = 0xd1002042 by cases win <;> decide +kernel]
  rfl

theorem dec128 (win : Bool) : Arm64.decode (words win)[128]! = some (.b (-20)) := by
  rw [show (words win)[128]! = 0x17fffffb by cases win <;> decide +kernel]
  rfl

theorem dec129 (win : Bool) : Arm64.decode (words win)[129]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words win)[129]! = 0xb40000a2 by cases win <;> decide +kernel]
  rfl

theorem dec130 (win : Bool) : Arm64.decode (words win)[130]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show (words win)[130]! = 0x38401423 by cases win <;> decide +kernel]
  rfl

theorem dec131 (win : Bool) : Arm64.decode (words win)[131]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show (words win)[131]! = 0x38001403 by cases win <;> decide +kernel]
  rfl

theorem dec132 (win : Bool) : Arm64.decode (words win)[132]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show (words win)[132]! = 0xd1000442 by cases win <;> decide +kernel]
  rfl

theorem dec133 (win : Bool) : Arm64.decode (words win)[133]! = some (.b (-16)) := by
  rw [show (words win)[133]! = 0x17fffffc by cases win <;> decide +kernel]
  rfl

theorem dec134 (win : Bool) : Arm64.decode (words win)[134]! = some (.addSubImm .W64 .ADD .sp .sp 464 false) := by
  rw [show (words win)[134]! = 0x910743ff by cases win <;> decide +kernel]
  rfl

theorem dec135 (win : Bool) : Arm64.decode (words win)[135]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[135]! = 0xa94573fb by cases win <;> decide +kernel]
  rfl

theorem dec136 (win : Bool) : Arm64.decode (words win)[136]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[136]! = 0xa9446bf9 by cases win <;> decide +kernel]
  rfl

theorem dec137 (win : Bool) : Arm64.decode (words win)[137]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[137]! = 0xa94363f7 by cases win <;> decide +kernel]
  rfl

theorem dec138 (win : Bool) : Arm64.decode (words win)[138]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[138]! = 0xa9425bf5 by cases win <;> decide +kernel]
  rfl

theorem dec139 (win : Bool) : Arm64.decode (words win)[139]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[139]! = 0xa94153f3 by cases win <;> decide +kernel]
  rfl

theorem dec140 (win : Bool) : Arm64.decode (words win)[140]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := by
  rw [show (words win)[140]! = 0xa8c77bfd by cases win <;> decide +kernel]
  rfl

theorem dec141 (win : Bool) : Arm64.decode (words win)[141]! = some (.ret (.gpr 30)) := by
  rw [show (words win)[141]! = 0xd65f03c0 by cases win <;> decide +kernel]
  rfl

end Quic.ExpandLabel.ARM64
