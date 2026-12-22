import Proofs.QuicTlsHashARM64Registered
import Expected.QuicPeerIDOkARM64Entry
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

theorem length (delta : Address) : (words delta).length = 99 := by
  rw [words,List.length_set];rfl

theorem HasImage.fetched (h : HasImage base delta m) (fit : k < 99)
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

theorem dec0 (e : Entry base delta s) : Arm64.decode (words delta)[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) := by
  rw [show (words delta)[0]! = 0xa9b77bfd by rcases e.target with rfl|rfl <;> decide +kernel]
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

theorem dec7 (e : Entry base delta s) : Arm64.decode (words delta)[7]! = some (.addSubImm .W64 .SUB .sp .sp 208 false) := by
  rw [show (words delta)[7]! = 0xd10343ff by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec8 (e : Entry base delta s) : Arm64.decode (words delta)[8]! = some (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 20) 312)) := by
  rw [show (words delta)[8]! = 0xf9409e95 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec9 (e : Entry base delta s) : Arm64.decode (words delta)[9]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 21) 42 false) := by
  rw [show (words delta)[9]! = 0xf100aabf by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec10 (e : Entry base delta s) : Arm64.decode (words delta)[10]! = some (.bCond .HI 120) := by
  rw [show (words delta)[10]! = 0x540003c8 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec11 (e : Entry base delta s) : Arm64.decode (words delta)[11]! = some (.str .B8 .xzr (.Offset .sp 158)) := by
  rw [show (words delta)[11]! = 0x39027bff by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec12 (e : Entry base delta s) : Arm64.decode (words delta)[12]! = some (.str .B8 (.gpr 21) (.Offset .sp 159)) := by
  rw [show (words delta)[12]! = 0x39027ff5 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec13 (e : Entry base delta s) : Arm64.decode (words delta)[13]! = some (.addSubImm .W64 .ADD .x0 .sp 160 false) := by
  rw [show (words delta)[13]! = 0x910283e0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec14 (e : Entry base delta s) : Arm64.decode (words delta)[14]! = some (.addSubImm .W64 .ADD .x1 (.gpr 20) 320 false) := by
  rw [show (words delta)[14]! = 0x91050281 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec15 (e : Entry base delta s) : Arm64.decode (words delta)[15]! = some (.logicalShift .W64 .ORR .x2 .xzr (.gpr 21) .LSL 0) := by
  rw [show (words delta)[15]! = 0xaa1503e2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec16 (e : Entry base delta s) : Arm64.decode (words delta)[16]! = some (.str .X64 .x2 (.Offset .sp 304)) := by
  rw [show (words delta)[16]! = 0xf9009be2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec17 (e : Entry base delta s) : Arm64.decode (words delta)[17]! = some (.addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0) := by
  rw [show (words delta)[17]! = 0x8b020002 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec18 (e : Entry base delta s) : Arm64.decode (words delta)[18]! = some (.str .X64 .x2 (.Offset .sp 312)) := by
  rw [show (words delta)[18]! = 0xf9009fe2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec19 (e : Entry base delta s) : Arm64.decode (words delta)[19]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words delta)[19]! = 0xaa010002 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec20 (e : Entry base delta s) : Arm64.decode (words delta)[20]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words delta)[20]! = 0xf240085f by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec21 (e : Entry base delta s) : Arm64.decode (words delta)[21]! = some (.bCond .NE 20) := by
  rw [show (words delta)[21]! = 0x540000a1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec22 (e : Entry base delta s) : Arm64.decode (words delta)[22]! = some (.addSubImm .W64 .ADD .x2 .sp 304 false) := by
  rw [show (words delta)[22]! = 0x9104c3e2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec23 (e : Entry base delta s) : Arm64.decode (words delta)[23]! = some (.bl (-10588)) := by
  rw [show (words delta)[23]! = 0x97fff5a9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec24 (e : Entry base delta s) : Arm64.decode (words delta)[24]! = some (.ldr .W64 .X64 false .x0 (.Offset .sp 312)) := by
  rw [show (words delta)[24]! = 0xf9409fe0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec25 (e : Entry base delta s) : Arm64.decode (words delta)[25]! = some (.b 52) := by
  rw [show (words delta)[25]! = 0x1400000d by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec26 (e : Entry base delta s) : Arm64.decode (words delta)[26]! = some (.ldr .W64 .X64 false .x2 (.Offset .sp 304)) := by
  rw [show (words delta)[26]! = 0xf9409be2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec27 (e : Entry base delta s) : Arm64.decode (words delta)[27]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words delta)[27]! = 0xf100205f by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec28 (e : Entry base delta s) : Arm64.decode (words delta)[28]! = some (.bCond .CC 20) := by
  rw [show (words delta)[28]! = 0x540000a3 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec29 (e : Entry base delta s) : Arm64.decode (words delta)[29]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words delta)[29]! = 0xf8408423 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec30 (e : Entry base delta s) : Arm64.decode (words delta)[30]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words delta)[30]! = 0xf8008403 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec31 (e : Entry base delta s) : Arm64.decode (words delta)[31]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words delta)[31]! = 0xd1002042 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec32 (e : Entry base delta s) : Arm64.decode (words delta)[32]! = some (.b (-20)) := by
  rw [show (words delta)[32]! = 0x17fffffb by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec33 (e : Entry base delta s) : Arm64.decode (words delta)[33]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words delta)[33]! = 0xb40000a2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec34 (e : Entry base delta s) : Arm64.decode (words delta)[34]! = some (.ldr .W32 .B8 false .x3 (.PostIndex .x1 1)) := by
  rw [show (words delta)[34]! = 0x38401423 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec35 (e : Entry base delta s) : Arm64.decode (words delta)[35]! = some (.str .B8 .x3 (.PostIndex .x0 1)) := by
  rw [show (words delta)[35]! = 0x38001403 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec36 (e : Entry base delta s) : Arm64.decode (words delta)[36]! = some (.addSubImm .W64 .SUB .x2 .x2 1 false) := by
  rw [show (words delta)[36]! = 0xd1000442 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec37 (e : Entry base delta s) : Arm64.decode (words delta)[37]! = some (.b (-16)) := by
  rw [show (words delta)[37]! = 0x17fffffc by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec38 (e : Entry base delta s) : Arm64.decode (words delta)[38]! = some (.addSubImm .W64 .ADD (.gpr 22) (.gpr 21) 2 false) := by
  rw [show (words delta)[38]! = 0x91000ab6 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec39 (e : Entry base delta s) : Arm64.decode (words delta)[39]! = some (.b 168) := by
  rw [show (words delta)[39]! = 0x1400002a by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec40 (e : Entry base delta s) : Arm64.decode (words delta)[40]! = some (.str .X64 (.gpr 21) (.Offset .sp 16)) := by
  rw [show (words delta)[40]! = 0xf9000bf5 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec41 (e : Entry base delta s) : Arm64.decode (words delta)[41]! = some (.moveWide .W64 .MOVZ (.gpr 17) 152 0) := by
  rw [show (words delta)[41]! = 0xd2801311 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec42 (e : Entry base delta s) : Arm64.decode (words delta)[42]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 16) := by
  rw [show (words delta)[42]! = 0xf2a00011 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec43 (e : Entry base delta s) : Arm64.decode (words delta)[43]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 32) := by
  rw [show (words delta)[43]! = 0xf2c00011 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec44 (e : Entry base delta s) : Arm64.decode (words delta)[44]! = some (.moveWide .W64 .MOVK (.gpr 17) 0 48) := by
  rw [show (words delta)[44]! = 0xf2e00011 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec45 (e : Entry base delta s) : Arm64.decode (words delta)[45]! = some (.str .X64 (.gpr 17) (.Offset .sp 0)) := by
  rw [show (words delta)[45]! = 0xf90003f1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec46 (e : Entry base delta s) : Arm64.decode (words delta)[46]! = some (.moveWide .W64 .MOVZ (.gpr 17) 24 0) := by
  rw [show (words delta)[46]! = 0xd2800311 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec47 (e : Entry base delta s) : Arm64.decode (words delta)[47]! = some (.str .X64 (.gpr 17) (.Offset .sp 8)) := by
  rw [show (words delta)[47]! = 0xf90007f1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec48 (e : Entry base delta s) : Arm64.decode (words delta)[48]! = some (.addSubImm .W64 .ADD .x0 .sp 24 false) := by
  rw [show (words delta)[48]! = 0x910063e0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec49 (e : Entry base delta s) : Arm64.decode (words delta)[49]! = some (.addSubImm .W64 .ADD .x1 (.gpr 20) 320 false) := by
  rw [show (words delta)[49]! = 0x91050281 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec50 (e : Entry base delta s) : Arm64.decode (words delta)[50]! = some (.logicalShift .W64 .ORR .x2 .xzr (.gpr 21) .LSL 0) := by
  rw [show (words delta)[50]! = 0xaa1503e2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec51 (e : Entry base delta s) : Arm64.decode (words delta)[51]! = some (.str .X64 .x2 (.Offset .sp 304)) := by
  rw [show (words delta)[51]! = 0xf9009be2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec52 (e : Entry base delta s) : Arm64.decode (words delta)[52]! = some (.addSubShift .W64 .ADD .x2 .x0 .x2 .LSL 0) := by
  rw [show (words delta)[52]! = 0x8b020002 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec53 (e : Entry base delta s) : Arm64.decode (words delta)[53]! = some (.str .X64 .x2 (.Offset .sp 312)) := by
  rw [show (words delta)[53]! = 0xf9009fe2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec54 (e : Entry base delta s) : Arm64.decode (words delta)[54]! = some (.logicalShift .W64 .ORR (.gpr 2) (.gpr 0) (.gpr 1) .LSL 0) := by
  rw [show (words delta)[54]! = 0xaa010002 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec55 (e : Entry base delta s) : Arm64.decode (words delta)[55]! = some (.logicalImm .W64 .ANDS .xzr (.gpr 2) 7) := by
  rw [show (words delta)[55]! = 0xf240085f by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec56 (e : Entry base delta s) : Arm64.decode (words delta)[56]! = some (.bCond .NE 20) := by
  rw [show (words delta)[56]! = 0x540000a1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec57 (e : Entry base delta s) : Arm64.decode (words delta)[57]! = some (.addSubImm .W64 .ADD .x2 .sp 304 false) := by
  rw [show (words delta)[57]! = 0x9104c3e2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec58 (e : Entry base delta s) : Arm64.decode (words delta)[58]! = some (.bl (-10728)) := by
  rw [show (words delta)[58]! = 0x97fff586 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec59 (e : Entry base delta s) : Arm64.decode (words delta)[59]! = some (.ldr .W64 .X64 false .x0 (.Offset .sp 312)) := by
  rw [show (words delta)[59]! = 0xf9409fe0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec60 (e : Entry base delta s) : Arm64.decode (words delta)[60]! = some (.b 52) := by
  rw [show (words delta)[60]! = 0x1400000d by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec61 (e : Entry base delta s) : Arm64.decode (words delta)[61]! = some (.ldr .W64 .X64 false .x2 (.Offset .sp 304)) := by
  rw [show (words delta)[61]! = 0xf9409be2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec62 (e : Entry base delta s) : Arm64.decode (words delta)[62]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rw [show (words delta)[62]! = 0xf100205f by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec63 (e : Entry base delta s) : Arm64.decode (words delta)[63]! = some (.bCond .CC 20) := by
  rw [show (words delta)[63]! = 0x540000a3 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec64 (e : Entry base delta s) : Arm64.decode (words delta)[64]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rw [show (words delta)[64]! = 0xf8408423 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec65 (e : Entry base delta s) : Arm64.decode (words delta)[65]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rw [show (words delta)[65]! = 0xf8008403 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec66 (e : Entry base delta s) : Arm64.decode (words delta)[66]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rw [show (words delta)[66]! = 0xd1002042 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec67 (e : Entry base delta s) : Arm64.decode (words delta)[67]! = some (.b (-20)) := by
  rw [show (words delta)[67]! = 0x17fffffb by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec68 (e : Entry base delta s) : Arm64.decode (words delta)[68]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rw [show (words delta)[68]! = 0xb40000a2 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec69 (e : Entry base delta s) : Arm64.decode (words delta)[69]! = some (.ldr .W32 .B8 false .x3 (.PostIndex .x1 1)) := by
  rw [show (words delta)[69]! = 0x38401423 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec70 (e : Entry base delta s) : Arm64.decode (words delta)[70]! = some (.str .B8 .x3 (.PostIndex .x0 1)) := by
  rw [show (words delta)[70]! = 0x38001403 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec71 (e : Entry base delta s) : Arm64.decode (words delta)[71]! = some (.addSubImm .W64 .SUB .x2 .x2 1 false) := by
  rw [show (words delta)[71]! = 0xd1000442 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec72 (e : Entry base delta s) : Arm64.decode (words delta)[72]! = some (.b (-16)) := by
  rw [show (words delta)[72]! = 0x17fffffc by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec73 (e : Entry base delta s) : Arm64.decode (words delta)[73]! = some (.moveWide .W32 .MOVZ (.gpr 9) 18 0) := by
  rw [show (words delta)[73]! = 0x52800249 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec74 (e : Entry base delta s) : Arm64.decode (words delta)[74]! = some (.str .B8 (.gpr 9) (.Offset .sp 158)) := by
  rw [show (words delta)[74]! = 0x39027be9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec75 (e : Entry base delta s) : Arm64.decode (words delta)[75]! = some (.moveWide .W32 .MOVZ (.gpr 9) 32 0) := by
  rw [show (words delta)[75]! = 0x52800409 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec76 (e : Entry base delta s) : Arm64.decode (words delta)[76]! = some (.str .B8 (.gpr 9) (.Offset .sp 159)) := by
  rw [show (words delta)[76]! = 0x39027fe9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec77 (e : Entry base delta s) : Arm64.decode (words delta)[77]! = some (.addSubImm .W64 .ADD .x0 .sp 0 false) := by
  rw [show (words delta)[77]! = 0x910003e0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec78 (e : Entry base delta s) : Arm64.decode (words delta)[78]! = some (.addSubImm .W64 .ADD .x1 .sp 160 false) := by
  rw [show (words delta)[78]! = 0x910283e1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec79 (e : Entry base delta s) : Arm64.decode (words delta)[79]! = some (.bl delta) := by
  rcases e.target with rfl|rfl <;> rfl

theorem dec80 (e : Entry base delta s) : Arm64.decode (words delta)[80]! = some (.moveWide .W64 .MOVZ (.gpr 22) 34 0) := by
  rw [show (words delta)[80]! = 0xd2800456 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec81 (e : Entry base delta s) : Arm64.decode (words delta)[81]! = some (.addSubImm .W64 .ADD .x0 .sp 158 false) := by
  rw [show (words delta)[81]! = 0x91027be0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec82 (e : Entry base delta s) : Arm64.decode (words delta)[82]! = some (.logicalShift .W64 .ORR .x1 .xzr (.gpr 22) .LSL 0) := by
  rw [show (words delta)[82]! = 0xaa1603e1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec83 (e : Entry base delta s) : Arm64.decode (words delta)[83]! = some (.addSubImm .W64 .ADD .x2 (.gpr 20) 656 false) := by
  rw [show (words delta)[83]! = 0x910a4282 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec84 (e : Entry base delta s) : Arm64.decode (words delta)[84]! = some (.ldr .W64 .X64 false .x3 (.Offset (.gpr 20) 648)) := by
  rw [show (words delta)[84]! = 0xf9414683 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec85 (e : Entry base delta s) : Arm64.decode (words delta)[85]! = some (.stp .W64 .x1 .x3 (.Offset .sp 320)) := by
  rw [show (words delta)[85]! = 0xa9140fe1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec86 (e : Entry base delta s) : Arm64.decode (words delta)[86]! = some (.addSubImm .W64 .ADD .x1 .sp 320 false) := by
  rw [show (words delta)[86]! = 0x910503e1 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec87 (e : Entry base delta s) : Arm64.decode (words delta)[87]! = some (.addSubImm .W64 .ADD .x3 .sp 328 false) := by
  rw [show (words delta)[87]! = 0x910523e3 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec88 (e : Entry base delta s) : Arm64.decode (words delta)[88]! = some (.addSubImm .W64 .ADD .x4 .sp 336 false) := by
  rw [show (words delta)[88]! = 0x910543e4 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec89 (e : Entry base delta s) : Arm64.decode (words delta)[89]! = some (.bl (-2532)) := by
  rw [show (words delta)[89]! = 0x97fffd87 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec90 (e : Entry base delta s) : Arm64.decode (words delta)[90]! = some (.ldr .W64 .X64 false .x0 (.Offset .sp 336)) := by
  rw [show (words delta)[90]! = 0xf940abe0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec91 (e : Entry base delta s) : Arm64.decode (words delta)[91]! = some (.addSubImm .W64 .ADD .sp .sp 208 false) := by
  rw [show (words delta)[91]! = 0x910343ff by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec92 (e : Entry base delta s) : Arm64.decode (words delta)[92]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words delta)[92]! = 0xa94573fb by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec93 (e : Entry base delta s) : Arm64.decode (words delta)[93]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words delta)[93]! = 0xa9446bf9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec94 (e : Entry base delta s) : Arm64.decode (words delta)[94]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words delta)[94]! = 0xa94363f7 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec95 (e : Entry base delta s) : Arm64.decode (words delta)[95]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words delta)[95]! = 0xa9425bf5 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec96 (e : Entry base delta s) : Arm64.decode (words delta)[96]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words delta)[96]! = 0xa94153f3 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec97 (e : Entry base delta s) : Arm64.decode (words delta)[97]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)) := by
  rw [show (words delta)[97]! = 0xa8c97bfd by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec98 (e : Entry base delta s) : Arm64.decode (words delta)[98]! = some (.ret (.gpr 30)) := by
  rw [show (words delta)[98]! = 0xd65f03c0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

end Quic.PeerIDOk.ARM64
