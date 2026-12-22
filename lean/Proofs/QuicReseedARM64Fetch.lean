import Proofs.QuicReseedMemory
import Proofs.QuicTlsHashARM64Registered
import Expected.QuicReseedARM64Entry
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

theorem length (delta : Address) : (words delta).length = 33 := by
  rw [words,List.length_set];rfl

theorem HasImage.fetched (h : HasImage base delta m) (fit : k < 33)
    (d : Arm64.decode (words delta)[k]! = some i) :
    (program a).fetchMem m (offset base (4*k)) = some i := by
  have hk : k < (words delta).length := by rwa [length]
  obtain ⟨al,ex,data⟩ := h ⟨k,hk⟩
  rw [getElem!_pos (words delta) k hk] at d
  dsimp only at al ex data
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true,if_false,al,ex,Bool.not_true,data,d]
  rfl

theorem dec0 (e : Entry base delta s) : Arm64.decode (words delta)[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) := by
  rw [show (words delta)[0]! = 0xa9ba7bfd by rcases e.target with rfl|rfl <;> decide +kernel]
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

theorem dec8 (e : Entry base delta s) : Arm64.decode (words delta)[8]! = some (.moveWide .W64 .MOVZ (.gpr 9) 88 0) := by
  rw [show (words delta)[8]! = 0xd2800b09 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec9 (e : Entry base delta s) : Arm64.decode (words delta)[9]! = some (.str .X64 (.gpr 9) (.Offset .sp 0)) := by
  rw [show (words delta)[9]! = 0xf90003e9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec10 (e : Entry base delta s) : Arm64.decode (words delta)[10]! = some (.moveWide .W64 .MOVZ (.gpr 9) 24 0) := by
  rw [show (words delta)[10]! = 0xd2800309 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec11 (e : Entry base delta s) : Arm64.decode (words delta)[11]! = some (.str .X64 (.gpr 9) (.Offset .sp 8)) := by
  rw [show (words delta)[11]! = 0xf90007e9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec12 (e : Entry base delta s) : Arm64.decode (words delta)[12]! = some (.moveWide .W64 .MOVZ (.gpr 9) 64 0) := by
  rw [show (words delta)[12]! = 0xd2800809 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec13 (e : Entry base delta s) : Arm64.decode (words delta)[13]! = some (.str .X64 (.gpr 9) (.Offset .sp 16)) := by
  rw [show (words delta)[13]! = 0xf9000be9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec14 (e : Entry base delta s) : Arm64.decode (words delta)[14]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 27) 224)) := by
  rw [show (words delta)[14]! = 0xa94e2b69 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec15 (e : Entry base delta s) : Arm64.decode (words delta)[15]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 24)) := by
  rw [show (words delta)[15]! = 0xa901abe9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec16 (e : Entry base delta s) : Arm64.decode (words delta)[16]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 27) 240)) := by
  rw [show (words delta)[16]! = 0xa94f2b69 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec17 (e : Entry base delta s) : Arm64.decode (words delta)[17]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 40)) := by
  rw [show (words delta)[17]! = 0xa902abe9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec18 (e : Entry base delta s) : Arm64.decode (words delta)[18]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 0) 0)) := by
  rw [show (words delta)[18]! = 0xa9402809 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec19 (e : Entry base delta s) : Arm64.decode (words delta)[19]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 56)) := by
  rw [show (words delta)[19]! = 0xa903abe9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec20 (e : Entry base delta s) : Arm64.decode (words delta)[20]! = some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 0) 16)) := by
  rw [show (words delta)[20]! = 0xa9412809 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec21 (e : Entry base delta s) : Arm64.decode (words delta)[21]! = some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 72)) := by
  rw [show (words delta)[21]! = 0xa904abe9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec22 (e : Entry base delta s) : Arm64.decode (words delta)[22]! = some (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) := by
  rw [show (words delta)[22]! = 0x910003e0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec23 (e : Entry base delta s) : Arm64.decode (words delta)[23]! = some (.addSubImm .W64 .ADD (.gpr 1) (.gpr 27) 224 false) := by
  rw [show (words delta)[23]! = 0x91038361 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec24 (e : Entry base delta s) : Arm64.decode (words delta)[24]! = some (.bl delta) := by
  rcases e.target with rfl|rfl <;> rfl

theorem dec25 (e : Entry base delta s) : Arm64.decode (words delta)[25]! = some (.addSubImm .W64 .ADD .sp .sp 96 false) := by
  rw [show (words delta)[25]! = 0x910183ff by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec26 (e : Entry base delta s) : Arm64.decode (words delta)[26]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words delta)[26]! = 0xa94573fb by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec27 (e : Entry base delta s) : Arm64.decode (words delta)[27]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words delta)[27]! = 0xa9446bf9 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec28 (e : Entry base delta s) : Arm64.decode (words delta)[28]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words delta)[28]! = 0xa94363f7 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec29 (e : Entry base delta s) : Arm64.decode (words delta)[29]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words delta)[29]! = 0xa9425bf5 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec30 (e : Entry base delta s) : Arm64.decode (words delta)[30]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words delta)[30]! = 0xa94153f3 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec31 (e : Entry base delta s) : Arm64.decode (words delta)[31]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) := by
  rw [show (words delta)[31]! = 0xa8c67bfd by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem dec32 (e : Entry base delta s) : Arm64.decode (words delta)[32]! = some (.ret (.gpr 30)) := by
  rw [show (words delta)[32]! = 0xd65f03c0 by rcases e.target with rfl|rfl <;> decide +kernel]
  rfl

theorem saveImage (e : Entry base delta s) : SaveImage base s.mem := by
  have first := e.code.fetched (a:=base) (k:=0) (by decide) (dec0 e)
  rw [show offset base (4*0) = base by simp [offset]] at first
  exact ⟨first,e.code.fetched (a:=base) (k:=1) (by decide) (dec1 e),
    e.code.fetched (a:=base) (k:=2) (by decide) (dec2 e),
    e.code.fetched (a:=base) (k:=3) (by decide) (dec3 e),
    e.code.fetched (a:=base) (k:=4) (by decide) (dec4 e),
    e.code.fetched (a:=base) (k:=5) (by decide) (dec5 e),
    e.code.fetched (a:=base) (k:=6) (by decide) (dec6 e)⟩

theorem restoreImage (e : Entry base delta s) : RestoreImage (base+64) s.mem := by
  constructor
  · rw [BitVec.add_assoc];exact e.code.fetched (a:=base+64) (k:=26) (by decide) (dec26 e)
  · rw [BitVec.add_assoc];exact e.code.fetched (a:=base+64) (k:=27) (by decide) (dec27 e)
  · rw [BitVec.add_assoc];exact e.code.fetched (a:=base+64) (k:=28) (by decide) (dec28 e)
  · rw [BitVec.add_assoc];exact e.code.fetched (a:=base+64) (k:=29) (by decide) (dec29 e)
  · rw [BitVec.add_assoc];exact e.code.fetched (a:=base+64) (k:=30) (by decide) (dec30 e)
  · rw [BitVec.add_assoc];exact e.code.fetched (a:=base+64) (k:=31) (by decide) (dec31 e)
  · rw [BitVec.add_assoc];exact e.code.fetched (a:=base+64) (k:=32) (by decide) (dec32 e)

end Quic.Reseed.ARM64
