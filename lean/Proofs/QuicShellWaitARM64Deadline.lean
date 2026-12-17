import Proofs.QuicShellWaitARM64Child

namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (Resources)
variable {w : Resources}

theorem deadlineWord (g : Geometry .wait (profile os) p) (f : Before os p m z) :
    z.read64 p.deadline = m.read64 p.deadline := by
  apply MemoryFrame.read64 f
  intro j hj hit
  have room := g.deadline rfl
  exact room.2.2 _ (offset_in room.1
    (show inside p.untilSlot p.deadline 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj) (.inl hit)

structure Armed (os : OS) (p : Key) (s : State) (w : Resources) (t : State) : Prop
    extends Stable os p s t where
  arg : reg t 19 = p.arg
  deadline : reg t 20 = w.deadline

theorem arm_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) :
    ∃ t, Segment (engine .linux p) p.ret s ((Wait.beginPlan p .linuxArm).take 9) t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 36 := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_linux e
  let v := opf9400034 u
  have read : u.mem.read64 (reg u 1+0) = w.deadline := by
    have word : s.mem.read64 p.deadline = w.deadline := Option.some.inj input.deadline
    rw [arg]
    simpa using (deadlineWord e.geometry fr).trans word
  have ev : observe u (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) = ⟨plus p.entry 32,4,Operand.data .wait .linuxArm p .deadline⟩ := by
    simp [reg] at arg
    simp [observe,pos,Operand.data,State.readReg64,MemWidth.bytes,reg,arg]
  have can : u.mem.canRead (reg u 1+0) 8 = true := by
    rw [arg]
    simpa using fr.readable _ _ (e.deadline rfl).2
  have step : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 32 4 .deadline] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) (by rfl) pos h.live (by intro he; cases he) ?_) ev
    rw [opf9400034_eq _ u can]
    exact .nil _
  have next : v.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  refine ⟨v,init.append step,⟨⟨h.broad,h.stored,h.live,h.sp,?_,h.vec,h.tp⟩,?_,?_⟩,next⟩
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using h.x18
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using ptr
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using read

theorem arm_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) :
    ∃ t, Segment (engine .macos p) p.ret s ((Wait.beginPlan p .macosArm).take 9) t ∧
      Armed .macos p s w t ∧ t.pc = plus p.entry 36 := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_macos e
  let v := opf9400034 u
  have read : u.mem.read64 (reg u 1+0) = w.deadline := by
    have word : s.mem.read64 p.deadline = w.deadline := Option.some.inj input.deadline
    rw [arg]
    simpa using (deadlineWord e.geometry fr).trans word
  have ev : observe u (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) = ⟨plus p.entry 32,4,Operand.data .wait .macosArm p .deadline⟩ := by
    simp [reg] at arg
    simp [observe,pos,Operand.data,State.readReg64,MemWidth.bytes,reg,arg]
  have can : u.mem.canRead (reg u 1+0) 8 = true := by
    rw [arg]
    simpa using fr.readable _ _ (e.deadline rfl).2
  have step : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 32 4 .deadline] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) (by rfl) pos h.live (by intro he; cases he) ?_) ev
    rw [opf9400034_eq _ u can]
    exact .nil _
  have next : v.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  refine ⟨v,init.append step,⟨⟨h.broad,h.stored,h.live,h.sp,?_,h.vec,h.tp⟩,?_,?_⟩,next⟩
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using h.x18
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using ptr
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using read

theorem arm_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) :
    ∃ t, Segment (engine .windows p) p.ret s ((Wait.beginPlan p .windowsArm).take 9) t ∧
      Armed .windows p s w t ∧ t.pc = plus p.entry 36 := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_windows e
  let v := opf9400034 u
  have read : u.mem.read64 (reg u 1+0) = w.deadline := by
    have word : s.mem.read64 p.deadline = w.deadline := Option.some.inj input.deadline
    rw [arg]
    simpa using (deadlineWord e.geometry fr).trans word
  have ev : observe u (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) = ⟨plus p.entry 32,4,Operand.data .wait .windowsArm p .deadline⟩ := by
    simp [reg] at arg
    simp [observe,pos,Operand.data,State.readReg64,MemWidth.bytes,reg,arg]
  have can : u.mem.canRead (reg u 1+0) 8 = true := by
    rw [arg]
    simpa using fr.readable _ _ (e.deadline rfl).2
  have step : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 32 4 .deadline] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0)) (by rfl) pos h.live (by intro he; cases he) ?_) ev
    rw [opf9400034_eq _ u can]
    exact .nil _
  have next : v.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  refine ⟨v,init.append step,⟨⟨h.broad,h.stored,h.live,h.sp,?_,h.vec,h.tp⟩,?_,?_⟩,next⟩
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using h.x18
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using ptr
  · simpa [v,opf9400034,reg,RegFile.write,RegFile.read] using read

end Quic.ShellTime.ARM64.WaitProof
