import Proofs.QuicTlsHashARM64Registered
import Expected.QuicInitialInstallARM64Program
namespace Quic.InitialInstall.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

variable {win : Bool}
theorem length (win : Bool) : (words win).length = 79 := by
  cases win <;> rfl

theorem HasImage.fetched (h : HasImage win base m) (fit : k < 79)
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

theorem dec7 (win : Bool) : Arm64.decode (words win)[7]! = some (.addSubImm .W64 .SUB .sp .sp 96 false) := by
  rw [show (words win)[7]! = 0xd10183ff by cases win <;> decide +kernel]
  rfl

theorem dec8 (win : Bool) : Arm64.decode (words win)[8]! = some (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 0) .LSL 0) := by
  rw [show (words win)[8]! = 0xaa0003e1 by cases win <;> decide +kernel]
  rfl

theorem dec9 (win : Bool) : Arm64.decode (words win)[9]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) := by
  rw [show (words win)[9]! = 0x910003e0 by cases win <;> decide +kernel]
  rfl

theorem dec10 (win : Bool) : Arm64.decode (words win)[10]! = some (.bl 18446744073709502744) := by
  rw [show (words win)[10]! = 0x97ffd046 by cases win <;> decide +kernel]
  rfl

theorem dec11 (win : Bool) : Arm64.decode (words win)[11]! = some (.addSubImm .W64 .ADD (.gpr 20) (.gpr 19) 344 false) := by
  rw [show (words win)[11]! = 0x91056274 by cases win <;> decide +kernel]
  rfl

theorem dec12 (win : Bool) : Arm64.decode (words win)[12]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) := by
  rw [show (words win)[12]! = 0xf9400a69 by cases win <;> decide +kernel]
  rfl

theorem dec13 (win : Bool) : Arm64.decode (words win)[13]! = some (.addSubImm .W64 .ADD (.gpr 21) .sp 0 false) := by
  rw [show (words win)[13]! = 0x910003f5 by cases win <;> decide +kernel]
  rfl

theorem dec14 (win : Bool) : Arm64.decode (words win)[14]! = some (.addSubImm .W64 .ADD (.gpr 22) .sp 48 false) := by
  rw [show (words win)[14]! = 0x9100c3f6 by cases win <;> decide +kernel]
  rfl

theorem dec15 (win : Bool) : Arm64.decode (words win)[15]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 0 false) := by
  rw [show (words win)[15]! = 0xf100013f by cases win <;> decide +kernel]
  rfl

theorem dec16 (win : Bool) : Arm64.decode (words win)[16]! = some (.condSelect .W64 .CSEL (.gpr 1) (.gpr 22) (.gpr 21) .EQ) := by
  rw [show (words win)[16]! = 0x9a9502c1 by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : Arm64.decode (words win)[17]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 272 false) := by
  rw [show (words win)[17]! = 0x91044280 by cases win <;> decide +kernel]
  rfl

theorem dec18 (win : Bool) : Arm64.decode (words win)[18]! = some (.moveWide .W64 .MOVZ (.gpr 2) 48 0) := by
  rw [show (words win)[18]! = 0xd2800602 by cases win <;> decide +kernel]
  rfl

theorem dec19 (win : Bool) : Arm64.decode (words win)[19]! = some (.str .X64 (.gpr 2) (.Offset .sp 192)) := by
  rw [show (words win)[19]! = 0xf90063e2 by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : Arm64.decode (words win)[20]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[20]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec21 (win : Bool) : Arm64.decode (words win)[21]! = some (.str .X64 (.gpr 2) (.Offset .sp 200)) := by
  rw [show (words win)[21]! = 0xf90067e2 by cases win <;> decide +kernel]
  rfl

theorem dec22 (win : Bool) : Arm64.decode (words win)[22]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[22]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : Arm64.decode (words win)[23]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[23]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec24 (win : Bool) : Arm64.decode (words win)[24]! = some (.bCond .NE 20) := by
  rw [show (words win)[24]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec25 (win : Bool) : Arm64.decode (words win)[25]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 192 false) := by
  rw [show (words win)[25]! = 0x910303e2 by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : Arm64.decode (words win)[26]! = some (.bl 18446744073709499304) := by
  rw [show (words win)[26]! = 0x97ffccea by cases win <;> decide +kernel]
  rfl

theorem dec27 (win : Bool) : Arm64.decode (words win)[27]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 200)) := by
  rw [show (words win)[27]! = 0xf94067e0 by cases win <;> decide +kernel]
  rfl

theorem dec28 (win : Bool) : Arm64.decode (words win)[28]! = some (.b 52) := by
  rw [show (words win)[28]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec29 (win : Bool) : Arm64.decode (words win)[29]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 192)) := by
  rw [show (words win)[29]! = 0xf94063e2 by cases win <;> decide +kernel]
  rfl

theorem dec30 (win : Bool) : Arm64.decode (words win)[30]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words win)[30]! = 0xf100205f by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : Arm64.decode (words win)[31]! = some (.bCond .CC 20) := by
  rw [show (words win)[31]! = 0x540000a3 by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : Arm64.decode (words win)[32]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words win)[32]! = 0xf8408423 by cases win <;> decide +kernel]
  rfl

theorem dec33 (win : Bool) : Arm64.decode (words win)[33]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words win)[33]! = 0xf8008403 by cases win <;> decide +kernel]
  rfl

theorem dec34 (win : Bool) : Arm64.decode (words win)[34]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words win)[34]! = 0xd1002042 by cases win <;> decide +kernel]
  rfl

theorem dec35 (win : Bool) : Arm64.decode (words win)[35]! = some (.b 18446744073709551596) := by
  rw [show (words win)[35]! = 0x17fffffb by cases win <;> decide +kernel]
  rfl

theorem dec36 (win : Bool) : Arm64.decode (words win)[36]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words win)[36]! = 0xb40000a2 by cases win <;> decide +kernel]
  rfl

theorem dec37 (win : Bool) : Arm64.decode (words win)[37]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show (words win)[37]! = 0x38401423 by cases win <;> decide +kernel]
  rfl

theorem dec38 (win : Bool) : Arm64.decode (words win)[38]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show (words win)[38]! = 0x38001403 by cases win <;> decide +kernel]
  rfl

theorem dec39 (win : Bool) : Arm64.decode (words win)[39]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show (words win)[39]! = 0xd1000442 by cases win <;> decide +kernel]
  rfl

theorem dec40 (win : Bool) : Arm64.decode (words win)[40]! = some (.b 18446744073709551600) := by
  rw [show (words win)[40]! = 0x17fffffc by cases win <;> decide +kernel]
  rfl

theorem dec41 (win : Bool) : Arm64.decode (words win)[41]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) := by
  rw [show (words win)[41]! = 0xf9400a69 by cases win <;> decide +kernel]
  rfl

theorem dec42 (win : Bool) : Arm64.decode (words win)[42]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 9) 0 false) := by
  rw [show (words win)[42]! = 0xf100013f by cases win <;> decide +kernel]
  rfl

theorem dec43 (win : Bool) : Arm64.decode (words win)[43]! = some (.condSelect .W64 .CSEL (.gpr 1) (.gpr 21) (.gpr 22) .EQ) := by
  rw [show (words win)[43]! = 0x9a9602a1 by cases win <;> decide +kernel]
  rfl

theorem dec44 (win : Bool) : Arm64.decode (words win)[44]! = some (.addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 320 false) := by
  rw [show (words win)[44]! = 0x91050280 by cases win <;> decide +kernel]
  rfl

theorem dec45 (win : Bool) : Arm64.decode (words win)[45]! = some (.moveWide .W64 .MOVZ (.gpr 2) 48 0) := by
  rw [show (words win)[45]! = 0xd2800602 by cases win <;> decide +kernel]
  rfl

theorem dec46 (win : Bool) : Arm64.decode (words win)[46]! = some (.str .X64 (.gpr 2) (.Offset .sp 192)) := by
  rw [show (words win)[46]! = 0xf90063e2 by cases win <;> decide +kernel]
  rfl

theorem dec47 (win : Bool) : Arm64.decode (words win)[47]! = some (.addSubShift .W64 .ADD (.gpr 2) (.gpr 0) (.gpr 2) .LSL 0) := by
  rw [show (words win)[47]! = 0x8b020002 by cases win <;> decide +kernel]
  rfl

theorem dec48 (win : Bool) : Arm64.decode (words win)[48]! = some (.str .X64 (.gpr 2) (.Offset .sp 200)) := by
  rw [show (words win)[48]! = 0xf90067e2 by cases win <;> decide +kernel]
  rfl

theorem dec49 (win : Bool) : Arm64.decode (words win)[49]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words win)[49]! = 0xaa010002 by cases win <;> decide +kernel]
  rfl

theorem dec50 (win : Bool) : Arm64.decode (words win)[50]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words win)[50]! = 0xf240085f by cases win <;> decide +kernel]
  rfl

theorem dec51 (win : Bool) : Arm64.decode (words win)[51]! = some (.bCond .NE 20) := by
  rw [show (words win)[51]! = 0x540000a1 by cases win <;> decide +kernel]
  rfl

theorem dec52 (win : Bool) : Arm64.decode (words win)[52]! = some (.addSubImm .W64 .ADD (.gpr 2) .sp 192 false) := by
  rw [show (words win)[52]! = 0x910303e2 by cases win <;> decide +kernel]
  rfl

theorem dec53 (win : Bool) : Arm64.decode (words win)[53]! = some (.bl 18446744073709499196) := by
  rw [show (words win)[53]! = 0x97ffcccf by cases win <;> decide +kernel]
  rfl

theorem dec54 (win : Bool) : Arm64.decode (words win)[54]! = some (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 200)) := by
  rw [show (words win)[54]! = 0xf94067e0 by cases win <;> decide +kernel]
  rfl

theorem dec55 (win : Bool) : Arm64.decode (words win)[55]! = some (.b 52) := by
  rw [show (words win)[55]! = 0x1400000d by cases win <;> decide +kernel]
  rfl

theorem dec56 (win : Bool) : Arm64.decode (words win)[56]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 192)) := by
  rw [show (words win)[56]! = 0xf94063e2 by cases win <;> decide +kernel]
  rfl

theorem dec57 (win : Bool) : Arm64.decode (words win)[57]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words win)[57]! = 0xf100205f by cases win <;> decide +kernel]
  rfl

theorem dec58 (win : Bool) : Arm64.decode (words win)[58]! = some (.bCond .CC 20) := by
  rw [show (words win)[58]! = 0x540000a3 by cases win <;> decide +kernel]
  rfl

theorem dec59 (win : Bool) : Arm64.decode (words win)[59]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words win)[59]! = 0xf8408423 by cases win <;> decide +kernel]
  rfl

theorem dec60 (win : Bool) : Arm64.decode (words win)[60]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words win)[60]! = 0xf8008403 by cases win <;> decide +kernel]
  rfl

theorem dec61 (win : Bool) : Arm64.decode (words win)[61]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words win)[61]! = 0xd1002042 by cases win <;> decide +kernel]
  rfl

theorem dec62 (win : Bool) : Arm64.decode (words win)[62]! = some (.b 18446744073709551596) := by
  rw [show (words win)[62]! = 0x17fffffb by cases win <;> decide +kernel]
  rfl

theorem dec63 (win : Bool) : Arm64.decode (words win)[63]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words win)[63]! = 0xb40000a2 by cases win <;> decide +kernel]
  rfl

theorem dec64 (win : Bool) : Arm64.decode (words win)[64]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rw [show (words win)[64]! = 0x38401423 by cases win <;> decide +kernel]
  rfl

theorem dec65 (win : Bool) : Arm64.decode (words win)[65]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rw [show (words win)[65]! = 0x38001403 by cases win <;> decide +kernel]
  rfl

theorem dec66 (win : Bool) : Arm64.decode (words win)[66]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rw [show (words win)[66]! = 0xd1000442 by cases win <;> decide +kernel]
  rfl

theorem dec67 (win : Bool) : Arm64.decode (words win)[67]! = some (.b 18446744073709551600) := by
  rw [show (words win)[67]! = 0x17fffffc by cases win <;> decide +kernel]
  rfl

theorem dec68 (win : Bool) : Arm64.decode (words win)[68]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) := by
  rw [show (words win)[68]! = 0xf9400289 by cases win <;> decide +kernel]
  rfl

theorem dec69 (win : Bool) : Arm64.decode (words win)[69]! = some (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 3) := by
  rw [show (words win)[69]! = 0xb2400529 by cases win <;> decide +kernel]
  rfl

theorem dec70 (win : Bool) : Arm64.decode (words win)[70]! = some (.str .X64 (.gpr 9) (.Offset (.gpr 20) 0)) := by
  rw [show (words win)[70]! = 0xf9000289 by cases win <;> decide +kernel]
  rfl

theorem dec71 (win : Bool) : Arm64.decode (words win)[71]! = some (.addSubImm .W64 .ADD .sp .sp 96 false) := by
  rw [show (words win)[71]! = 0x910183ff by cases win <;> decide +kernel]
  rfl

theorem dec72 (win : Bool) : Arm64.decode (words win)[72]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[72]! = 0xa94573fb by cases win <;> decide +kernel]
  rfl

theorem dec73 (win : Bool) : Arm64.decode (words win)[73]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[73]! = 0xa9446bf9 by cases win <;> decide +kernel]
  rfl

theorem dec74 (win : Bool) : Arm64.decode (words win)[74]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[74]! = 0xa94363f7 by cases win <;> decide +kernel]
  rfl

theorem dec75 (win : Bool) : Arm64.decode (words win)[75]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[75]! = 0xa9425bf5 by cases win <;> decide +kernel]
  rfl

theorem dec76 (win : Bool) : Arm64.decode (words win)[76]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[76]! = 0xa94153f3 by cases win <;> decide +kernel]
  rfl

theorem dec77 (win : Bool) : Arm64.decode (words win)[77]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := by
  rw [show (words win)[77]! = 0xa8c77bfd by cases win <;> decide +kernel]
  rfl

theorem dec78 (win : Bool) : Arm64.decode (words win)[78]! = some (.ret (.gpr 30)) := by
  rw [show (words win)[78]! = 0xd65f03c0 by cases win <;> decide +kernel]
  rfl

end Quic.InitialInstall.ARM64
