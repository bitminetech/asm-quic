import Proofs.QuicShellReceiveX86Finish
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem partWord (g : Geometry .receive (profile os) p) (f : Before os p m z)
    {d : Nat} (fit : d+8 ≤ p.extent) :
    z.readSize .q (plus p.list d) = m.readSize .q (plus p.list d) := by
  apply MemoryFrame.read64 f
  intro j hj hit
  have here := offset_in g.part (inside_offset g.part (d := d) (w := 8) fit (by decide)) hj
  exact (g.listApart _ here).1 (.inl hit)

theorem contextWord (g : Geometry .receive (profile os) p) (f : Frame os p m z)
    {d : Nat} (fit : d+8 ≤ 176) :
    z.readSize .q (plus p.arg d) = m.readSize .q (plus p.arg d) := by
  apply MemoryFrame.read64 f
  intro j hj hit
  have mem := offset_in g.buffer (inside_offset g.buffer (d := d) (w := 8) fit (by decide)) hj
  exact hit.elim (g.apart _ mem) (fun x => (g.listApart _ x).2.2.2 mem)

theorem keptBefore (g : Geometry .receive (profile os) p) (f : Before os p s.mem t.mem)
    (fit : off ≤ p.extent) : Kept p off ((model os).reader s) ((model os).reader t) := by
  refine ⟨fun j _ hj _ => congrArg some (partWord g f (d := j) (by omega)),?_⟩
  intro j _ hj
  apply f
  intro hit
  have mem := offset_in g.part (inside_offset g.part (d := 0) (w := p.extent) (by simp [Key.part]) (by omega)) (show j < p.extent by omega)
  exact (g.listApart _ (by simpa [plus] using mem)).1 (.inl hit)

structure LoopState (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix)
    (i off loc : Nat) (t : Cpu) : Prop extends Stable os p s t where
  pc : t.rip = plus p.entry loc
  ctx : t.regs.rbx = p.arg
  list : t.regs.rbp = p.list
  index : t.regs.r12 = BitVec.ofNat 64 i
  log : Journal p w past off ((model os).reader s) ((model os).reader t)

structure Cursor (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix)
    (i off : Nat) (outer : Bool) (t : Cpu) : Prop
    extends LoopState os p s w past i off (if outer then 23 else 42) t where
  selected : outer = false → ∀ fd, w.sockets[i]? = some fd → t.regs.r13 = fd

theorem start_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w) :
    ∃ t, Segment (engine .linux p env) p.ret s (beginPlan p .linuxX86) t ∧
      Cursor .linux p s w [] 0 (w.offset+w.used) true t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_linux (env := env) e
  have j := Journal.start input
  have kept := keptBefore e.geometry fr j.high
  have min := j.minimum
  have hi := j.high
  have same := j.keep kept (congrArg some (partWord e.geometry fr (d := 16) (by omega)))
  let t1 := op4889f5 u
  have pc0 : u.rip = plus p.entry 17 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 17,3,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4531e4 t1
  have pc1 : t1.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ = ⟨plus p.entry 20,3,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 23 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 17 3 .none,cpu .receive .linuxX86 p 20 3 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889f5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 20 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4531e4_eq t1 h.live]
    exact .nil _
  exact ⟨t2,init.append run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,ptr,arg,rfl,same⟩,by simp⟩⟩

theorem start_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w) :
    ∃ t, Segment (engine .macos p env) p.ret s (beginPlan p .macosX86) t ∧
      Cursor .macos p s w [] 0 (w.offset+w.used) true t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_macos (env := env) e
  have j := Journal.start input
  have kept := keptBefore e.geometry fr j.high
  have min := j.minimum
  have hi := j.high
  have same := j.keep kept (congrArg some (partWord e.geometry fr (d := 16) (by omega)))
  let t1 := op4889f5 u
  have pc0 : u.rip = plus p.entry 17 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 17,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4531e4 t1
  have pc1 : t1.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ = ⟨plus p.entry 20,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 23 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 17 3 .none,cpu .receive .macosX86 p 20 3 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889f5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 20 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4531e4_eq t1 h.live]
    exact .nil _
  exact ⟨t2,init.append run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,ptr,arg,rfl,same⟩,by simp⟩⟩

theorem start_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w) :
    ∃ t, Segment (engine .windows p env) p.ret s (beginPlan p .windowsX86) t ∧
      Cursor .windows p s w [] 0 (w.offset+w.used) true t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_windows (env := env) e
  have j := Journal.start input
  have kept := keptBefore e.geometry fr j.high
  have min := j.minimum
  have hi := j.high
  have same := j.keep kept (congrArg some (partWord e.geometry fr (d := 16) (by omega)))
  let t1 := op4889f5 u
  have pc0 : u.rip = plus p.entry 17 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 17,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4531e4 t1
  have pc1 : t1.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ = ⟨plus p.entry 20,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 23 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 17 3 .none,cpu .receive .windowsX86 p 20 3 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889f5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 20 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4531e4_eq t1 h.live]
    exact .nil _
  exact ⟨t2,init.append run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,ptr,arg,rfl,same⟩,by simp⟩⟩

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
