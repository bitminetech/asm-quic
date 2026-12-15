import Proofs.QuicStreamLostFields
import Proofs.QuicStreamLostARM64Body
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem loadPair (base : Address) (s : State) (b d e : BitVec 5) (o : Address)
    (fst : s.mem.canRead (reg s b + o) 8 = true)
    (snd : s.mem.canRead ((reg s b + o) + 8#64) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr d) (.gpr e) (.Offset (.gpr b) o)) s =
      (set (set s d (s.mem.read64 (reg s b + o))) e (s.mem.read64 ((reg s b + o) + 8#64))).advancePC := by
  simp only [reg,HeapAlloc.ARM64.reg,State.readReg64,beq_iff_eq] at fst snd
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,MemWidth.bytes,State.readReg64,
    fst,snd,State.writeReg,reg,HeapAlloc.ARM64.reg,set]

theorem loadWord (base : Address) (s : State) (b d : BitVec 5) (o : Address)
    (fst : s.mem.canRead (reg s b + o) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) o)) s =
      (set s d (s.mem.read64 (reg s b + o))).advancePC := by
  simp only [reg,HeapAlloc.ARM64.reg,State.readReg64,beq_iff_eq] at fst
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,MemWidth.bytes,State.readReg64,
    fst,State.writeReg,reg,HeapAlloc.ARM64.reg,set]

theorem storePair (base : Address) (s : State) (b d e : BitVec 5) (o : Address)
    (fst : s.mem.canWrite (reg s b + o) 8 = true)
    (snd : s.mem.canWrite ((reg s b + o) + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr d) (.gpr e) (.Offset (.gpr b) o)) s =
      (s.setMem ((s.mem.write64 (reg s b + o) (reg s d)).write64 ((reg s b + o) + 8#64) (reg s e))).advancePC := by
  simp only [reg,HeapAlloc.ARM64.reg,State.readReg64,beq_iff_eq] at fst snd
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,MemWidth.bytes,State.readReg64,
    fst,snd,State.writeReg,reg,HeapAlloc.ARM64.reg,set]

theorem storeWord (base : Address) (s : State) (b d : BitVec 5) (o : Address)
    (fst : s.mem.canWrite (reg s b + o) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) o)) s =
      (s.setMem (s.mem.write64 (reg s b + o) (reg s d))).advancePC := by
  simp only [reg,HeapAlloc.ARM64.reg,State.readReg64,beq_iff_eq] at fst
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,MemWidth.bytes,State.readReg64,
    fst,State.writeReg,reg,HeapAlloc.ARM64.reg,set]

variable {j i : Nat} {data : Bytes} {x : Address}

theorem moveAt (r q : BitVec 5) (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .logicalShift .W64 .ORR (.gpr r) .xzr (.gpr q) .LSL 0)
    (v : reg s q = x) (keep : reg (set s r x) 18 = reg s 18)
    (raw : (set s r x).regs.read 31 = s.regs.read 31 := by rfl) :
    Route c s [cpu c.d.key j none] (set s r x).advancePC ∧
    At c data (j+1) (set s r x).advancePC := by
  have effect := moveReg c.d.b.entry s r q
  rw [v] at effect
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial effect,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩,?_⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change s.pc+4 = _
    rw [h.2,nextAddress]

theorem WordAt.read {a x : Address} (h : WordAt c.d (bytes s.mem) a x) :
    s.mem.read64 a = x := by
  rw [read8View _ _ h.bound]
  exact h.value

theorem loadAt {a x : Address} (r q : BitVec 5) (o : Address)
    (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .ldr .W64 .X64 false (.gpr r) (.Offset (.gpr q) o))
    (eq : reg s q + o = a) (v : WordAt c.d (bytes s.mem) a x)
    (keep : reg (set s r x) 18 = reg s 18)
    (raw : (set s r x).regs.read 31 = s.regs.read 31 := by rfl) :
    Route c s [cpu c.d.key j (some (.read,a,8))] (set s r x).advancePC ∧
      At c data (j+1) (set s r x).advancePC := by
  have access := v.grant.elim (h.1.permission.ramRead _ _) (h.1.permission.input _ _)
  have step := loadWord c.d.b.entry s q r o (by rw [eq];exact access)
  rw [eq,WordAt.read v] at step
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_
    (v.grant.imp_right Or.inl) step,?_,?_⟩
  · change Event.caller s.pc (some (.read,reg s q + o,8)) = _
    rw [h.2,eq];rfl
  · exact ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,
      ⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩
  · change s.pc+4 = _;rw [h.2,nextAddress]

theorem endpoints (h : At c c.d.m 8 s) (req : reg s 1 = c.d.b.request) :
    let t := (set (set s 21 c.d.q.first) 22 c.d.q.stop).advancePC
    Route c s [cpu c.d.key 8 (some (.read,c.d.b.request,16))] t ∧ At c c.d.m 9 t := by
  have eq : reg s 1 + 0 = c.d.b.request := by rw [req];exact BitVec.add_zero _
  have ok (i : Nat) (hi : i+8 ≤ 24) := h.1.permission.input _ _
    (HeapAlloc.Registered.inside_offset c.d.valid.request hi (by decide : 0 < 8))
  have step := loadPair c.d.b.entry s 1 21 22 0
    (by rw [eq];simpa using ok 0 (by decide)) (by rw [eq];exact ok 8 (by decide))
  rw [eq,WordAt.read h.1.view.first,show s.mem.read64 (c.d.b.request+8#64) = c.d.q.stop from
    WordAt.read h.1.view.stop] at step
  have grant : inside c.d.b.input c.d.b.request 16 :=
    ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 16 ≤ 24) _⟩
  refine ⟨tick (i := 8) (op := .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset (.gpr 1) 0))
    (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_
    (.inr (.inl grant)) step,⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩
  · change Event.caller s.pc (some (.read,reg s 1+0,16)) = _
    rw [h.2,eq];rfl
  · change s.pc+4 = _;rw [h.2,nextAddress]

end Quic.StreamLoss.ARM64
