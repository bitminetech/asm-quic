import Proofs.QuicShellWaitX86Child

namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (Resources)
variable {w : Resources}

theorem deadlineWord (g : Geometry .wait (profile os) p) (f : Before os p m z) :
    z.readSize .q p.deadline = m.readSize .q p.deadline := by
  apply MemoryFrame.read64 f
  intro j hj hit
  have room := g.deadline rfl
  exact room.2.2 _ (offset_in room.1
    (show inside p.untilSlot p.deadline 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj) (.inl hit)

structure Armed (os : OS) (p : Key) (s : Cpu) (w : Resources) (t : Cpu) : Prop
    extends Stable os p s t where
  arg : t.regs.rbx = p.arg
  deadline : t.regs.rbp = w.deadline

theorem arm_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) :
    ∃ t, Segment (engine .linux p) p.ret s ((Wait.beginPlan p .linuxX86).take 9) t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 20 := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_linux e
  let v := op488b2e u
  have read : u.mem.readSize .q (u.regs.rsi+0) = w.deadline := by
    have word : s.mem.readSize .q p.deadline = w.deadline := Option.some.inj input.deadline
    rw [arg]
    simpa using (deadlineWord e.geometry fr).trans word
  have ev : observe u ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ = ⟨plus p.entry 17,3,Operand.data .wait .linuxX86 p .deadline⟩ := by

    simp [observe,pos,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,arg]
  have step : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 17 3 .deadline] v := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ (by rfl) pos h.live ?_) ev
    rw [op488b2e_eq u h.live]
    exact .nil _
  have next : v.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  exact ⟨v,init.append step,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,ptr,read⟩,next⟩

theorem arm_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) :
    ∃ t, Segment (engine .macos p) p.ret s ((Wait.beginPlan p .macosX86).take 9) t ∧
      Armed .macos p s w t ∧ t.rip = plus p.entry 20 := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_macos e
  let v := op488b2e u
  have read : u.mem.readSize .q (u.regs.rsi+0) = w.deadline := by
    have word : s.mem.readSize .q p.deadline = w.deadline := Option.some.inj input.deadline
    rw [arg]
    simpa using (deadlineWord e.geometry fr).trans word
  have ev : observe u ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ = ⟨plus p.entry 17,3,Operand.data .wait .macosX86 p .deadline⟩ := by

    simp [observe,pos,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,arg]
  have step : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 17 3 .deadline] v := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ (by rfl) pos h.live ?_) ev
    rw [op488b2e_eq u h.live]
    exact .nil _
  have next : v.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  exact ⟨v,init.append step,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,ptr,read⟩,next⟩

theorem arm_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) :
    ∃ t, Segment (engine .windows p) p.ret s ((Wait.beginPlan p .windowsX86).take 9) t ∧
      Armed .windows p s w t ∧ t.rip = plus p.entry 20 := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_windows e
  let v := op488b2e u
  have read : u.mem.readSize .q (u.regs.rsi+0) = w.deadline := by
    have word : s.mem.readSize .q p.deadline = w.deadline := Option.some.inj input.deadline
    rw [arg]
    simpa using (deadlineWord e.geometry fr).trans word
  have ev : observe u ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ = ⟨plus p.entry 17,3,Operand.data .wait .windowsX86 p .deadline⟩ := by

    simp [observe,pos,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,arg]
  have step : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 17 3 .deadline] v := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ (by rfl) pos h.live ?_) ev
    rw [op488b2e_eq u h.live]
    exact .nil _
  have next : v.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  exact ⟨v,init.append step,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,ptr,read⟩,next⟩

end Quic.ShellTime.X86_64.WaitProof
