import Proofs.QuicRandomMemory
import Proofs.QuicTlsHashARM64Registered
import Expected.QuicRandomARM64Entry
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

theorem length (delta : Address) : (words delta).length = 66 := by
  rw [words,List.length_set];rfl

theorem HasImage.fetched (h : HasImage base delta m) (fit : k < 66)
    (d : Arm64.decode (words delta)[k]! = some i) :
    (wrapper a delta).fetchMem m (offset base (4*k)) = some i := by
  have hk : k < (words delta).length := by rwa [length]
  obtain ⟨al,ex,data⟩ := h ⟨k,hk⟩
  rw [getElem!_pos (words delta) k hk] at d
  dsimp only at al ex data
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true,if_false,al,ex,Bool.not_true,data,d]
  rfl

theorem dec0 (e : Entry base delta s) : Arm64.decode (words delta)[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) := by
  rw [show (words delta)[0]! = 0xa9b97bfd by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec1 (e : Entry base delta s) : Arm64.decode (words delta)[1]! = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := by
  rw [show (words delta)[1]! = 0x910003fd by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec2 (e : Entry base delta s) : Arm64.decode (words delta)[2]! = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words delta)[2]! = 0xa90153f3 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec3 (e : Entry base delta s) : Arm64.decode (words delta)[3]! = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words delta)[3]! = 0xa9025bf5 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec4 (e : Entry base delta s) : Arm64.decode (words delta)[4]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words delta)[4]! = 0xa90363f7 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec5 (e : Entry base delta s) : Arm64.decode (words delta)[5]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words delta)[5]! = 0xa9046bf9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec6 (e : Entry base delta s) : Arm64.decode (words delta)[6]! = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words delta)[6]! = 0xa90573fb by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec7 (e : Entry base delta s) : Arm64.decode (words delta)[7]! = some (.addSubImm .W64 .SUB .sp .sp 96 false) := by
  rw [show (words delta)[7]! = 0xd10183ff by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec8 (e : Entry base delta s) : Arm64.decode (words delta)[8]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr .x0 .LSL 0) := by
  rw [show (words delta)[8]! = 0xaa0003f4 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec9 (e : Entry base delta s) : Arm64.decode (words delta)[9]! = some (.logicalShift .W64 .ORR (.gpr 21) .xzr .x1 .LSL 0) := by
  rw [show (words delta)[9]! = 0xaa0103f5 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec10 (e : Entry base delta s) : Arm64.decode (words delta)[10]! = some (.cbz .W64 false (.gpr 21) 192) := by
  rw [show (words delta)[10]! = 0xb4000615 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec11 (e : Entry base delta s) : Arm64.decode (words delta)[11]! = some (.moveWide .W64 .MOVZ (.gpr 9) 64 0) := by
  rw [show (words delta)[11]! = 0xd2800809 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec12 (e : Entry base delta s) : Arm64.decode (words delta)[12]! = some (.str .X64 (.gpr 9) (.Offset .sp 0)) := by
  rw [show (words delta)[12]! = 0xf90003e9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec13 (e : Entry base delta s) : Arm64.decode (words delta)[13]! = some (.moveWide .W64 .MOVZ (.gpr 9) 24 0) := by
  rw [show (words delta)[13]! = 0xd2800309 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec14 (e : Entry base delta s) : Arm64.decode (words delta)[14]! = some (.str .X64 (.gpr 9) (.Offset .sp 8)) := by
  rw [show (words delta)[14]! = 0xf90007e9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec15 (e : Entry base delta s) : Arm64.decode (words delta)[15]! = some (.moveWide .W64 .MOVZ (.gpr 9) 40 0) := by
  rw [show (words delta)[15]! = 0xd2800509 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec16 (e : Entry base delta s) : Arm64.decode (words delta)[16]! = some (.str .X64 (.gpr 9) (.Offset .sp 16)) := by
  rw [show (words delta)[16]! = 0xf9000be9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec17 (e : Entry base delta s) : Arm64.decode (words delta)[17]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 27) 224)) := by
  rw [show (words delta)[17]! = 0xa94e2b69 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec18 (e : Entry base delta s) : Arm64.decode (words delta)[18]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 24)) := by
  rw [show (words delta)[18]! = 0xa901abe9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec19 (e : Entry base delta s) : Arm64.decode (words delta)[19]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 27) 240)) := by
  rw [show (words delta)[19]! = 0xa94f2b69 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec20 (e : Entry base delta s) : Arm64.decode (words delta)[20]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 40)) := by
  rw [show (words delta)[20]! = 0xa902abe9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec21 (e : Entry base delta s) : Arm64.decode (words delta)[21]! = some (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 256)) := by
  rw [show (words delta)[21]! = 0xf9408369 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec22 (e : Entry base delta s) : Arm64.decode (words delta)[22]! = some (.str .X64 (.gpr 9) (.Offset .sp 56)) := by
  rw [show (words delta)[22]! = 0xf9001fe9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec23 (e : Entry base delta s) : Arm64.decode (words delta)[23]! = some (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) := by
  rw [show (words delta)[23]! = 0x91000529 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec24 (e : Entry base delta s) : Arm64.decode (words delta)[24]! = some (.str .X64 (.gpr 9) (.Offset (.gpr 27) 256)) := by
  rw [show (words delta)[24]! = 0xf9008369 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec25 (e : Entry base delta s) : Arm64.decode (words delta)[25]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) := by
  rw [show (words delta)[25]! = 0x910003e0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec26 (e : Entry base delta s) : Arm64.decode (words delta)[26]! = some (.addSubImm .W64 .ADD .x1 .sp 64 false) := by
  rw [show (words delta)[26]! = 0x910103e1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec27 (e : Entry base delta s) : Arm64.decode (words delta)[27]! = some (.bl delta) := by
  rcases e.target with rfl|rfl <;> rfl

theorem dec28 (e : Entry base delta s) : Arm64.decode (words delta)[28]! = some (.moveWide .W64 .MOVZ .x2 32 0) := by
  rw [show (words delta)[28]! = 0xd2800402 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec29 (e : Entry base delta s) : Arm64.decode (words delta)[29]! = some (.addSubShift .W64 .SUBS .xzr (.gpr 21) .x2 .LSL 0) := by
  rw [show (words delta)[29]! = 0xeb0202bf by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec30 (e : Entry base delta s) : Arm64.decode (words delta)[30]! = some (.condSelect .W64 .CSEL .x2 (.gpr 21) .x2 .CC) := by
  rw [show (words delta)[30]! = 0x9a8232a2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec31 (e : Entry base delta s) : Arm64.decode (words delta)[31]! = some (.addSubShift .W64 .SUB (.gpr 21) (.gpr 21) .x2 .LSL 0) := by
  rw [show (words delta)[31]! = 0xcb0202b5 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec32 (e : Entry base delta s) : Arm64.decode (words delta)[32]! = some (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) := by
  rw [show (words delta)[32]! = 0xaa1403e0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec33 (e : Entry base delta s) : Arm64.decode (words delta)[33]! = some (.addSubImm .W64 .ADD .x1 .sp 64 false) := by
  rw [show (words delta)[33]! = 0x910103e1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec34 (e : Entry base delta s) : Arm64.decode (words delta)[34]! = some (.str .X64 .x2 (.Offset .sp 192)) := by
  rw [show (words delta)[34]! = 0xf90063e2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec35 (e : Entry base delta s) : Arm64.decode (words delta)[35]! = some (.addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0) := by
  rw [show (words delta)[35]! = 0x8b020002 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec36 (e : Entry base delta s) : Arm64.decode (words delta)[36]! = some (.str .X64 .x2 (.Offset .sp 200)) := by
  rw [show (words delta)[36]! = 0xf90067e2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec37 (e : Entry base delta s) : Arm64.decode (words delta)[37]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words delta)[37]! = 0xaa010002 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec38 (e : Entry base delta s) : Arm64.decode (words delta)[38]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words delta)[38]! = 0xf240085f by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec39 (e : Entry base delta s) : Arm64.decode (words delta)[39]! = some (.bCond .NE 20) := by
  rw [show (words delta)[39]! = 0x540000a1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec40 (e : Entry base delta s) : Arm64.decode (words delta)[40]! = some (.addSubImm .W64 .ADD .x2 .sp 192 false) := by
  rw [show (words delta)[40]! = 0x910303e2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec41 (e : Entry base delta s) : Arm64.decode (words delta)[41]! = some (.bl (-868)) := by
  rw [show (words delta)[41]! = 0x97ffff27 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec42 (e : Entry base delta s) : Arm64.decode (words delta)[42]! = some (.ldr .W64 .X64 false .x0 (.Offset .sp 200)) := by
  rw [show (words delta)[42]! = 0xf94067e0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec43 (e : Entry base delta s) : Arm64.decode (words delta)[43]! = some (.b 52) := by
  rw [show (words delta)[43]! = 0x1400000d by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec44 (e : Entry base delta s) : Arm64.decode (words delta)[44]! = some (.ldr .W64 .X64 false .x2 (.Offset .sp 192)) := by
  rw [show (words delta)[44]! = 0xf94063e2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec45 (e : Entry base delta s) : Arm64.decode (words delta)[45]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words delta)[45]! = 0xf100205f by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec46 (e : Entry base delta s) : Arm64.decode (words delta)[46]! = some (.bCond .CC 20) := by
  rw [show (words delta)[46]! = 0x540000a3 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec47 (e : Entry base delta s) : Arm64.decode (words delta)[47]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words delta)[47]! = 0xf8408423 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec48 (e : Entry base delta s) : Arm64.decode (words delta)[48]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words delta)[48]! = 0xf8008403 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec49 (e : Entry base delta s) : Arm64.decode (words delta)[49]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words delta)[49]! = 0xd1002042 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec50 (e : Entry base delta s) : Arm64.decode (words delta)[50]! = some (.b (-20)) := by
  rw [show (words delta)[50]! = 0x17fffffb by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec51 (e : Entry base delta s) : Arm64.decode (words delta)[51]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words delta)[51]! = 0xb40000a2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec52 (e : Entry base delta s) : Arm64.decode (words delta)[52]! = some (.ldr .W32 .B8 false .x3 (.PostIndex .x1 1)) := by
  rw [show (words delta)[52]! = 0x38401423 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec53 (e : Entry base delta s) : Arm64.decode (words delta)[53]! = some (.str .B8 .x3 (.PostIndex .x0 1)) := by
  rw [show (words delta)[53]! = 0x38001403 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec54 (e : Entry base delta s) : Arm64.decode (words delta)[54]! = some (.addSubImm .W64 .SUB .x2 .x2 1 false) := by
  rw [show (words delta)[54]! = 0xd1000442 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec55 (e : Entry base delta s) : Arm64.decode (words delta)[55]! = some (.b (-16)) := by
  rw [show (words delta)[55]! = 0x17fffffc by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec56 (e : Entry base delta s) : Arm64.decode (words delta)[56]! = some (.logicalShift .W64 .ORR (.gpr 20) .xzr .x0 .LSL 0) := by
  rw [show (words delta)[56]! = 0xaa0003f4 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec57 (e : Entry base delta s) : Arm64.decode (words delta)[57]! = some (.b (-188)) := by
  rw [show (words delta)[57]! = 0x17ffffd1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec58 (e : Entry base delta s) : Arm64.decode (words delta)[58]! = some (.addSubImm .W64 .ADD .sp .sp 96 false) := by
  rw [show (words delta)[58]! = 0x910183ff by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec59 (e : Entry base delta s) : Arm64.decode (words delta)[59]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words delta)[59]! = 0xa94573fb by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec60 (e : Entry base delta s) : Arm64.decode (words delta)[60]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words delta)[60]! = 0xa9446bf9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec61 (e : Entry base delta s) : Arm64.decode (words delta)[61]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words delta)[61]! = 0xa94363f7 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec62 (e : Entry base delta s) : Arm64.decode (words delta)[62]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words delta)[62]! = 0xa9425bf5 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec63 (e : Entry base delta s) : Arm64.decode (words delta)[63]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words delta)[63]! = 0xa94153f3 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec64 (e : Entry base delta s) : Arm64.decode (words delta)[64]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := by
  rw [show (words delta)[64]! = 0xa8c77bfd by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec65 (e : Entry base delta s) : Arm64.decode (words delta)[65]! = some (.ret (.gpr 30)) := by
  rw [show (words delta)[65]! = 0xd65f03c0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

end Quic.Random.ARM64
