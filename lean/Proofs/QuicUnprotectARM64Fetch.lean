import Proofs.QuicTlsHashARM64Registered
import Expected.QuicUnprotectARM64Program
namespace Quic.Unprotect.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

variable {win : Bool}
theorem length (win : Bool) : (words win).length = 89 := by
  cases win <;> rfl

theorem HasImage.fetched (h : HasImage win base m) (fit : k < 89)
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

theorem dec0 (win : Bool) : Arm64.decode (words win)[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp 18446744073709551504)) := by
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

theorem dec7 (win : Bool) : Arm64.decode (words win)[7]! = some (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) := by
  rw [show (words win)[7]! = 0xaa0003f3 by cases win <;> decide +kernel]
  rfl

theorem dec8 (win : Bool) : Arm64.decode (words win)[8]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) := by
  rw [show (words win)[8]! = 0xaa0103f4 by cases win <;> decide +kernel]
  rfl

theorem dec9 (win : Bool) : Arm64.decode (words win)[9]! = some (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) := by
  rw [show (words win)[9]! = 0xaa0203f5 by cases win <;> decide +kernel]
  rfl

theorem dec10 (win : Bool) : Arm64.decode (words win)[10]! = some (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0) := by
  rw [show (words win)[10]! = 0xaa0303f6 by cases win <;> decide +kernel]
  rfl

theorem dec11 (win : Bool) : Arm64.decode (words win)[11]! = some (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 4) .LSL 0) := by
  rw [show (words win)[11]! = 0xaa0403f8 by cases win <;> decide +kernel]
  rfl

theorem dec12 (win : Bool) : Arm64.decode (words win)[12]! = some (.moveWide .W64 .MOVZ (.gpr 0) 3 0) := by
  rw [show (words win)[12]! = 0xd2800060 by cases win <;> decide +kernel]
  rfl

theorem dec13 (win : Bool) : Arm64.decode (words win)[13]! = some (.addSubImm .W64 .SUBS (.gpr 9) (.gpr 22) 20 false) := by
  rw [show (words win)[13]! = 0xf10052c9 by cases win <;> decide +kernel]
  rfl

theorem dec14 (win : Bool) : Arm64.decode (words win)[14]! = some (.bCond .CC 272) := by
  rw [show (words win)[14]! = 0x54000883 by cases win <;> decide +kernel]
  rfl

theorem dec15 (win : Bool) : Arm64.decode (words win)[15]! = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) := by
  rw [show (words win)[15]! = 0xeb0902bf by cases win <;> decide +kernel]
  rfl

theorem dec16 (win : Bool) : Arm64.decode (words win)[16]! = some (.bCond .HI 264) := by
  rw [show (words win)[16]! = 0x54000848 by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : Arm64.decode (words win)[17]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 24) 3368 false) := by
  rw [show (words win)[17]! = 0x9134a300 by cases win <;> decide +kernel]
  rfl

theorem dec18 (win : Bool) : Arm64.decode (words win)[18]! = some (.addSubShift .W64 .ADD (.gpr 1) (.gpr 20) (.gpr 21) .LSL 0) := by
  rw [show (words win)[18]! = 0x8b150281 by cases win <;> decide +kernel]
  rfl

theorem dec19 (win : Bool) : Arm64.decode (words win)[19]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 4 false) := by
  rw [show (words win)[19]! = 0x91001021 by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : Arm64.decode (words win)[20]! = some (.moveWide .W64 .MOVZ (.gpr 2) 16 0) := by
  rw [show (words win)[20]! = 0xd2800202 by cases win <;> decide +kernel]
  rfl

theorem dec21 (win : Bool) : Arm64.decode (words win)[21]! = some (.str .X64 (.gpr 2) (.Offset .sp 96)) := by
  rw [show (words win)[21]! = 0xf90033e2 by cases win <;> decide +kernel]
  rfl

theorem dec22 (win : Bool) : Arm64.decode (words win)[22]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[22]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : Arm64.decode (words win)[23]! = some (.str .X64 (.gpr 2) (.Offset .sp 104)) := by
  rw [show (words win)[23]! = 0xf90037e2 by cases win <;> decide +kernel]
  rfl

theorem dec24 (win : Bool) : Arm64.decode (words win)[24]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[24]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec25 (win : Bool) : Arm64.decode (words win)[25]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[25]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : Arm64.decode (words win)[26]! = some (.bCond .NE 20) := by
  rw [show (words win)[26]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec27 (win : Bool) : Arm64.decode (words win)[27]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false) := by
  rw [show (words win)[27]! = 0x910183e2 by cases win <;> decide +kernel]
  rfl

theorem dec28 (win : Bool) : Arm64.decode (words win)[28]! = some (.bl 18446744073709546432) := by
  rw [show (words win)[28]! = 0x97fffaf0 by cases win <;> decide +kernel]
  rfl

theorem dec29 (win : Bool) : Arm64.decode (words win)[29]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) := by
  rw [show (words win)[29]! = 0xf94037e0 by cases win <;> decide +kernel]
  rfl

theorem dec30 (win : Bool) : Arm64.decode (words win)[30]! = some (.b 52) := by
  rw [show (words win)[30]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : Arm64.decode (words win)[31]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 96)) := by
  rw [show (words win)[31]! = 0xf94033e2 by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : Arm64.decode (words win)[32]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words win)[32]! = 0xf100205f by cases win <;> decide +kernel]
  rfl

theorem dec33 (win : Bool) : Arm64.decode (words win)[33]! = some (.bCond .CC 20) := by
  rw [show (words win)[33]! = 0x540000a3 by cases win <;> decide +kernel]
  rfl

theorem dec34 (win : Bool) : Arm64.decode (words win)[34]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words win)[34]! = 0xf8408423 by cases win <;> decide +kernel]
  rfl

theorem dec35 (win : Bool) : Arm64.decode (words win)[35]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words win)[35]! = 0xf8008403 by cases win <;> decide +kernel]
  rfl

theorem dec36 (win : Bool) : Arm64.decode (words win)[36]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words win)[36]! = 0xd1002042 by cases win <;> decide +kernel]
  rfl

theorem dec37 (win : Bool) : Arm64.decode (words win)[37]! = some (.b 18446744073709551596) := by
  rw [show (words win)[37]! = 0x17fffffb by cases win <;> decide +kernel]
  rfl

theorem dec38 (win : Bool) : Arm64.decode (words win)[38]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words win)[38]! = 0xb40000a2 by cases win <;> decide +kernel]
  rfl

theorem dec39 (win : Bool) : Arm64.decode (words win)[39]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show (words win)[39]! = 0x38401423 by cases win <;> decide +kernel]
  rfl

theorem dec40 (win : Bool) : Arm64.decode (words win)[40]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show (words win)[40]! = 0x38001403 by cases win <;> decide +kernel]
  rfl

theorem dec41 (win : Bool) : Arm64.decode (words win)[41]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show (words win)[41]! = 0xd1000442 by cases win <;> decide +kernel]
  rfl

theorem dec42 (win : Bool) : Arm64.decode (words win)[42]! = some (.b 18446744073709551600) := by
  rw [show (words win)[42]! = 0x17fffffc by cases win <;> decide +kernel]
  rfl

theorem dec43 (win : Bool) : Arm64.decode (words win)[43]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 32 false) := by
  rw [show (words win)[43]! = 0x91008260 by cases win <;> decide +kernel]
  rfl

theorem dec44 (win : Bool) : Arm64.decode (words win)[44]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 24) 3368 false) := by
  rw [show (words win)[44]! = 0x9134a301 by cases win <;> decide +kernel]
  rfl

theorem dec45 (win : Bool) : Arm64.decode (words win)[45]! = some (.addSubImm .W64 .ADD (.gpr 2) (.gpr 24) 3384 false) := by
  rw [show (words win)[45]! = 0x9134e302 by cases win <;> decide +kernel]
  rfl

theorem dec46 (win : Bool) : Arm64.decode (words win)[46]! = some (.bl 18446744073709550248) := by
  rw [show (words win)[46]! = 0x97fffeaa by cases win <;> decide +kernel]
  rfl

theorem dec47 (win : Bool) : Arm64.decode (words win)[47]! = some (.cbz .W64 true (.gpr 0) 140) := by
  rw [show (words win)[47]! = 0xb5000460 by cases win <;> decide +kernel]
  rfl

theorem dec48 (win : Bool) : Arm64.decode (words win)[48]! = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 20) 0)) := by
  rw [show (words win)[48]! = 0x39400289 by cases win <;> decide +kernel]
  rfl

theorem dec49 (win : Bool) : Arm64.decode (words win)[49]! = some (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 24) 3384)) := by
  rw [show (words win)[49]! = 0x3974e30a by cases win <;> decide +kernel]
  rfl

theorem dec50 (win : Bool) : Arm64.decode (words win)[50]! = some (.logicalShift .W32 .EOR (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) := by
  rw [show (words win)[50]! = 0x4a0a0129 by cases win <;> decide +kernel]
  rfl

theorem dec51 (win : Bool) : Arm64.decode (words win)[51]! = some (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) 3) := by
  rw [show (words win)[51]! = 0x92400529 by cases win <;> decide +kernel]
  rfl

theorem dec52 (win : Bool) : Arm64.decode (words win)[52]! = some (.addSubImm .W64 .ADD (.gpr 26) (.gpr 9) 1 false) := by
  rw [show (words win)[52]! = 0x9100053a by cases win <;> decide +kernel]
  rfl

theorem dec53 (win : Bool) : Arm64.decode (words win)[53]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 24) 3368 false) := by
  rw [show (words win)[53]! = 0x9134a300 by cases win <;> decide +kernel]
  rfl

theorem dec54 (win : Bool) : Arm64.decode (words win)[54]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 8 false) := by
  rw [show (words win)[54]! = 0x91002001 by cases win <;> decide +kernel]
  rfl

theorem dec55 (win : Bool) : Arm64.decode (words win)[55]! = some (.addSubImm .W64 .ADD (.gpr 2) (.gpr 24) 3384 false) := by
  rw [show (words win)[55]! = 0x9134e302 by cases win <;> decide +kernel]
  rfl

theorem dec56 (win : Bool) : Arm64.decode (words win)[56]! = some (.str .X64 (.gpr 26) (.Offset (.gpr 1) 0)) := by
  rw [show (words win)[56]! = 0xf900003a by cases win <;> decide +kernel]
  rfl

theorem dec57 (win : Bool) : Arm64.decode (words win)[57]! = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 20) 0)) := by
  rw [show (words win)[57]! = 0x39400289 by cases win <;> decide +kernel]
  rfl

theorem dec58 (win : Bool) : Arm64.decode (words win)[58]! = some (.str .X64 (.gpr 9) (.Offset (.gpr 0) 0)) := by
  rw [show (words win)[58]! = 0xf9000009 by cases win <;> decide +kernel]
  rfl

theorem dec59 (win : Bool) : Arm64.decode (words win)[59]! = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 20) (.gpr 21) .LSL 0) := by
  rw [show (words win)[59]! = 0x8b15028a by cases win <;> decide +kernel]
  rfl

theorem dec60 (win : Bool) : Arm64.decode (words win)[60]! = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 0)) := by
  rw [show (words win)[60]! = 0x39400149 by cases win <;> decide +kernel]
  rfl

theorem dec61 (win : Bool) : Arm64.decode (words win)[61]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 0) 1)) := by
  rw [show (words win)[61]! = 0x39000409 by cases win <;> decide +kernel]
  rfl

theorem dec62 (win : Bool) : Arm64.decode (words win)[62]! = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 1)) := by
  rw [show (words win)[62]! = 0x39400549 by cases win <;> decide +kernel]
  rfl

theorem dec63 (win : Bool) : Arm64.decode (words win)[63]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 0) 2)) := by
  rw [show (words win)[63]! = 0x39000809 by cases win <;> decide +kernel]
  rfl

theorem dec64 (win : Bool) : Arm64.decode (words win)[64]! = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 2)) := by
  rw [show (words win)[64]! = 0x39400949 by cases win <;> decide +kernel]
  rfl

theorem dec65 (win : Bool) : Arm64.decode (words win)[65]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 0) 3)) := by
  rw [show (words win)[65]! = 0x39000c09 by cases win <;> decide +kernel]
  rfl

theorem dec66 (win : Bool) : Arm64.decode (words win)[66]! = some (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 3)) := by
  rw [show (words win)[66]! = 0x39400d49 by cases win <;> decide +kernel]
  rfl

theorem dec67 (win : Bool) : Arm64.decode (words win)[67]! = some (.str .B8 (.gpr 9) (.Offset (.gpr 0) 4)) := by
  rw [show (words win)[67]! = 0x39001009 by cases win <;> decide +kernel]
  rfl

theorem dec68 (win : Bool) : Arm64.decode (words win)[68]! = some (.bl 18446744073709550496) := by
  rw [show (words win)[68]! = 0x97fffee8 by cases win <;> decide +kernel]
  rfl

theorem dec69 (win : Bool) : Arm64.decode (words win)[69]! = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 24) 3368 false) := by
  rw [show (words win)[69]! = 0x9134a309 by cases win <;> decide +kernel]
  rfl

theorem dec70 (win : Bool) : Arm64.decode (words win)[70]! = some (.addSubShift .W64 .ADD (.gpr 10) (.gpr 20) (.gpr 21) .LSL 0) := by
  rw [show (words win)[70]! = 0x8b15028a by cases win <;> decide +kernel]
  rfl

theorem dec71 (win : Bool) : Arm64.decode (words win)[71]! = some (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 1)) := by
  rw [show (words win)[71]! = 0x3940052b by cases win <;> decide +kernel]
  rfl

theorem dec72 (win : Bool) : Arm64.decode (words win)[72]! = some (.str .B8 (.gpr 11) (.Offset (.gpr 10) 0)) := by
  rw [show (words win)[72]! = 0x3900014b by cases win <;> decide +kernel]
  rfl

theorem dec73 (win : Bool) : Arm64.decode (words win)[73]! = some (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 2)) := by
  rw [show (words win)[73]! = 0x3940092b by cases win <;> decide +kernel]
  rfl

theorem dec74 (win : Bool) : Arm64.decode (words win)[74]! = some (.str .B8 (.gpr 11) (.Offset (.gpr 10) 1)) := by
  rw [show (words win)[74]! = 0x3900054b by cases win <;> decide +kernel]
  rfl

theorem dec75 (win : Bool) : Arm64.decode (words win)[75]! = some (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 3)) := by
  rw [show (words win)[75]! = 0x39400d2b by cases win <;> decide +kernel]
  rfl

theorem dec76 (win : Bool) : Arm64.decode (words win)[76]! = some (.str .B8 (.gpr 11) (.Offset (.gpr 10) 2)) := by
  rw [show (words win)[76]! = 0x3900094b by cases win <;> decide +kernel]
  rfl

theorem dec77 (win : Bool) : Arm64.decode (words win)[77]! = some (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 4)) := by
  rw [show (words win)[77]! = 0x3940112b by cases win <;> decide +kernel]
  rfl

theorem dec78 (win : Bool) : Arm64.decode (words win)[78]! = some (.str .B8 (.gpr 11) (.Offset (.gpr 10) 3)) := by
  rw [show (words win)[78]! = 0x39000d4b by cases win <;> decide +kernel]
  rfl

theorem dec79 (win : Bool) : Arm64.decode (words win)[79]! = some (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 0)) := by
  rw [show (words win)[79]! = 0x3940012b by cases win <;> decide +kernel]
  rfl

theorem dec80 (win : Bool) : Arm64.decode (words win)[80]! = some (.str .B8 (.gpr 11) (.Offset (.gpr 20) 0)) := by
  rw [show (words win)[80]! = 0x3900028b by cases win <;> decide +kernel]
  rfl

theorem dec81 (win : Bool) : Arm64.decode (words win)[81]! = some (.moveWide .W64 .MOVZ (.gpr 0) 0 0) := by
  rw [show (words win)[81]! = 0xd2800000 by cases win <;> decide +kernel]
  rfl

theorem dec82 (win : Bool) : Arm64.decode (words win)[82]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[82]! = 0xa94573fb by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : Arm64.decode (words win)[83]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[83]! = 0xa9446bf9 by cases win <;> decide +kernel]
  rfl

theorem dec84 (win : Bool) : Arm64.decode (words win)[84]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[84]! = 0xa94363f7 by cases win <;> decide +kernel]
  rfl

theorem dec85 (win : Bool) : Arm64.decode (words win)[85]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[85]! = 0xa9425bf5 by cases win <;> decide +kernel]
  rfl

theorem dec86 (win : Bool) : Arm64.decode (words win)[86]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[86]! = 0xa94153f3 by cases win <;> decide +kernel]
  rfl

theorem dec87 (win : Bool) : Arm64.decode (words win)[87]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := by
  rw [show (words win)[87]! = 0xa8c77bfd by cases win <;> decide +kernel]
  rfl

theorem dec88 (win : Bool) : Arm64.decode (words win)[88]! = some (.ret (.gpr 30)) := by
  rw [show (words win)[88]! = 0xd65f03c0 by cases win <;> decide +kernel]
  rfl

end Quic.Unprotect.ARM64
