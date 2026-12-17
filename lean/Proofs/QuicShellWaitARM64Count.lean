import Proofs.QuicShellWaitARM64Convert



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (millis delay)

def Timed (os : OS) (p : Key) (us : Nat) (t : State) : Prop :=
  match os with
  | .linux => Timeout p us t.mem
  | .macos | .windows => reg t 23 = BitVec.ofNat 64 (millis us)

def Prefix (os : OS) (p : Key) (w : Resources) (i : Nat) (m : Memory) :=
  ∀ j (lt : j < i) (hj : j < w.sockets.length),
    Wait.Row os (m.read64) m.read32
      (plus (Wait.arrayBase (profile os) p) (Wait.stride os*j)) w.sockets[j]

structure Loop (os : OS) (p : Key) (s : State) (w : Resources) (us i pos : Nat)
    (t : State) : Prop extends Armed os p s w t where
  loc : t.pc = plus p.entry pos
  timed : Timed os p us t
  count : reg t 21 = BitVec.ofNat 64 w.sockets.length
  idx : reg t 22 = BitVec.ofNat 64 i
  rows : Prefix os p w i t.mem

theorem context (e : Loaded .wait os l p s) (h : Stable os p s u)
    (i : Nat) (bound : i+8 ≤ 176) :
    u.mem.read64 (plus p.arg i) = s.mem.read64 (plus p.arg i) ∧
    u.mem.canRead (plus p.arg i) 8 = true := by
  have g := e.geometry
  have valid := inside_offset g.buffer (d := i) (w := 8) bound (by decide)
  have same := MemoryFrame.read64 h.broad (plus p.arg i)
    (fun j hj => g.apart _ (offset_in g.buffer valid hj))
  exact ⟨same,h.broad.readable _ _ (e.contextRead _ _ valid)⟩

theorem count_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w)
    (h : Armed .linux p s w u) (initPC : u.pc = plus p.entry 124)
    (us : Nat) (time : Timed .linux p us u) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.countPlan p .linuxArm) t ∧
      Loop .linux p s w us 0 132 t := by
  obtain ⟨same,can⟩ := context e h.toStable 8 (by decide)
  have seen : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.arg]
    exact same.trans (Option.some.inj input.count)
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by rw [h.arg];exact can
  let t1 := opf9400675 u
  have pc0 : u.pc = plus p.entry 124 := initPC
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 124,4,Operand.data .wait .linuxArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,show u.regs.read 19#5 = p.arg from h.arg]
  let t2 := opd2800016 t1
  have pc1 : t1.pc = plus p.entry 128 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 22) 0 0) = ⟨plus p.entry 128,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 132 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 124 4 (.buffer .read 8 8),cpu .wait .linuxArm p 128 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨31,by decide⟩
      (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400675_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨32,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 22) 0 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800016_eq _ t1]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,time,seen,rfl,fun j lt => False.elim (Nat.not_lt_zero j lt)⟩⟩

theorem count_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w)
    (h : Armed .macos p s w u) (initPC : u.pc = plus p.entry 88)
    (us : Nat) (time : Timed .macos p us u) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.countPlan p .macosArm) t ∧
      Loop .macos p s w us 0 96 t := by
  obtain ⟨same,can⟩ := context e h.toStable 8 (by decide)
  have seen : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.arg]
    exact same.trans (Option.some.inj input.count)
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by rw [h.arg];exact can
  let t1 := opf9400675 u
  have pc0 : u.pc = plus p.entry 88 := initPC
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 88,4,Operand.data .wait .macosArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,show u.regs.read 19#5 = p.arg from h.arg]
  let t2 := opd2800016 t1
  have pc1 : t1.pc = plus p.entry 92 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 22) 0 0) = ⟨plus p.entry 92,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 96 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 88 4 (.buffer .read 8 8),cpu .wait .macosArm p 92 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨22,by decide⟩
      (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400675_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨23,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 22) 0 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800016_eq _ t1]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,time,seen,rfl,fun j lt => False.elim (Nat.not_lt_zero j lt)⟩⟩

theorem count_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w)
    (h : Armed .windows p s w u) (initPC : u.pc = plus p.entry 84)
    (us : Nat) (time : Timed .windows p us u) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.countPlan p .windowsArm) t ∧
      Loop .windows p s w us 0 92 t := by
  obtain ⟨same,can⟩ := context e h.toStable 8 (by decide)
  have seen : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.arg]
    exact same.trans (Option.some.inj input.count)
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by rw [h.arg];exact can
  let t1 := opf9400675 u
  have pc0 : u.pc = plus p.entry 84 := initPC
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 84,4,Operand.data .wait .windowsArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,show u.regs.read 19#5 = p.arg from h.arg]
  let t2 := opd2800016 t1
  have pc1 : t1.pc = plus p.entry 88 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 22) 0 0) = ⟨plus p.entry 88,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 92 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 84 4 (.buffer .read 8 8),cpu .wait .windowsArm p 88 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨21,by decide⟩
      (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400675_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨22,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 22) 0 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800016_eq _ t1]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,time,seen,rfl,fun j lt => False.elim (Nat.not_lt_zero j lt)⟩⟩

end Quic.ShellTime.ARM64.WaitProof
