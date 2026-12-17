import Proofs.QuicShellReceiveARM64Finish
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem partWord (g : Geometry .receive (profile os) p) (f : Before os p m z)
    {d : Nat} (fit : d+8 ≤ p.extent) :
    z.read64 (plus p.list d) = m.read64 (plus p.list d) := by
  apply MemoryFrame.read64 f
  intro j hj hit
  have here := offset_in g.part (inside_offset g.part (d := d) (w := 8) fit (by decide)) hj
  exact (g.listApart _ here).1 (.inl hit)

theorem contextWord (g : Geometry .receive (profile os) p) (f : Frame os p m z)
    {d : Nat} (fit : d+8 ≤ 176) :
    z.read64 (plus p.arg d) = m.read64 (plus p.arg d) := by
  apply MemoryFrame.read64 f
  intro j hj hit
  have mem := offset_in g.buffer (inside_offset g.buffer (d := d) (w := 8) fit (by decide)) hj
  exact hit.elim (g.apart _ mem) (fun x => (g.listApart _ x).2.2.2 mem)

theorem keptBefore (g : Geometry .receive (profile os) p) (f : Before os p s.mem t.mem)
    (fit : off ≤ p.extent) : Kept p off ((model os).reader s) ((model os).reader t) := by
  refine ⟨fun j _ hj _ => congrArg some (partWord g f (d := j) (by omega)),?_⟩
  intro j _ hj
  apply f.outside
  intro hit
  have mem := offset_in g.part (inside_offset g.part (d := 0) (w := p.extent) (by simp [Key.part]) (by omega)) (show j < p.extent by omega)
  exact (g.listApart _ (by simpa [plus] using mem)).1 (.inl hit)

structure LoopState (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off loc : Nat) (t : State) : Prop extends Stable os p s t where
  pc : t.pc = plus p.entry loc
  ctx : reg t 19 = p.arg
  list : reg t 20 = p.list
  index : reg t 21 = BitVec.ofNat 64 i
  log : Journal p w past off ((model os).reader s) ((model os).reader t)

structure Cursor (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off : Nat) (outer : Bool) (t : State) : Prop
    extends LoopState os p s w past i off (if outer then 40 else 64) t where
  selected : outer = false → ∀ fd, w.sockets[i]? = some fd → reg t 22 = fd

theorem start_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w) :
    ∃ t, Segment (engine .linux p env) p.ret s (beginPlan p .linuxArm) t ∧
      Cursor .linux p s w [] 0 (w.offset+w.used) true t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_linux (env := env) e
  have j := Journal.start input
  have kept := keptBefore e.geometry fr j.high
  have min := j.minimum
  have hi := j.high
  have same := j.keep kept (congrArg some (partWord e.geometry fr (d := 16) (by omega)))
  let t1 := opaa0103f4 u
  have pc0 : u.pc = plus p.entry 32 := pos
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) = ⟨plus p.entry 32,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd2800015 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 21) 0 0) = ⟨plus p.entry 36,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 32 4 .none,cpu .receive .linuxArm p 36 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa0103f4_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 21) 0 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800015_eq _ t1]
    exact .nil _
  exact ⟨t2,init.append run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,ptr,arg,rfl,same⟩,by simp⟩⟩

theorem start_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w) :
    ∃ t, Segment (engine .macos p env) p.ret s (beginPlan p .macosArm) t ∧
      Cursor .macos p s w [] 0 (w.offset+w.used) true t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_macos (env := env) e
  have j := Journal.start input
  have kept := keptBefore e.geometry fr j.high
  have min := j.minimum
  have hi := j.high
  have same := j.keep kept (congrArg some (partWord e.geometry fr (d := 16) (by omega)))
  let t1 := opaa0103f4 u
  have pc0 : u.pc = plus p.entry 32 := pos
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) = ⟨plus p.entry 32,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd2800015 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 21) 0 0) = ⟨plus p.entry 36,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 32 4 .none,cpu .receive .macosArm p 36 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa0103f4_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 21) 0 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800015_eq _ t1]
    exact .nil _
  exact ⟨t2,init.append run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,ptr,arg,rfl,same⟩,by simp⟩⟩

theorem start_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w) :
    ∃ t, Segment (engine .windows p env) p.ret s (beginPlan p .windowsArm) t ∧
      Cursor .windows p s w [] 0 (w.offset+w.used) true t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_windows (env := env) e
  have j := Journal.start input
  have kept := keptBefore e.geometry fr j.high
  have min := j.minimum
  have hi := j.high
  have same := j.keep kept (congrArg some (partWord e.geometry fr (d := 16) (by omega)))
  let t1 := opaa0103f4 u
  have pc0 : u.pc = plus p.entry 32 := pos
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) = ⟨plus p.entry 32,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd2800015 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 21) 0 0) = ⟨plus p.entry 36,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 32 4 .none,cpu .receive .windowsArm p 36 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa0103f4_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 21) 0 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800015_eq _ t1]
    exact .nil _
  exact ⟨t2,init.append run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,ptr,arg,rfl,same⟩,by simp⟩⟩

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
