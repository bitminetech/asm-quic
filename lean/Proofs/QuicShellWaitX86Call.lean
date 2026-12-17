import Proofs.QuicShellWaitX86Deadline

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

structure CounterPoint (p : Key) (w : Resources) (s t : Cpu) : Prop where
  broad : Frame .windows p s.mem t.mem
  stored : Stored .windows p s t.mem

  arg : t.regs.rbx = p.arg
  deadline : t.regs.rbp = w.deadline
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

theorem counterEntry {l cl : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w)
    (bind : CounterImage .x86 .wait p cl s.mem.read) :
    ∃ t, Segment (engine .windows p) p.ret s (Wait.beginPlan p .windowsX86) t ∧
      ShellNow.X86_64.Loaded cl (p.child .wait .x86) t ∧ CounterPoint p w s t := by
  have g := e.geometry
  obtain ⟨u,init,h,initPC⟩ := arm_windows e input
  let t1 := op488d7c2430 u
  have pc0 : u.rip = plus p.entry 20 := initPC
  have ev0 : observe u ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 20,5,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := ope812fcffff t1
  have pc1 : t1.rip = plus p.entry 25 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.call (.rel (-1006)), 5⟩ = ⟨plus p.entry 25,5,Operand.data .wait .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc1,Operand.data]
    have tos : t1.regs.rsp = p.frame .wait .windowsX86 := h.sp
    rw [tos]
  have target : t2.rip = (p.child .wait .x86).entry := by
    change t1.rip+5+(-1006) = 0x14001f650#64 + p.slide
    rw [pc1,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x14001fa20#64+l.slide+25+5+(-1006) = 0x14001f650#64+l.slide
    bv_omega
  have back : (p.child .wait .x86).ret = plus p.entry 30 := childRet e.linked bind

  have canCall : canonical (t1.rip+5+(-1006)) = true := by
    change canonical t2.rip = true
    rw [target]
    apply (e.counter rfl).canonicalCode
    exact .inl ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < (ShellNow.image .x86).code.length;decide)⟩
  have tos : t1.regs.rsp = p.frame .wait .windowsX86 := h.sp
  have scratch : MemoryFrame (area .windows p) u.mem t2.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (t1.regs.rsp-8) (t1.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have start : Before .windows p s.mem t2.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken scratch (fun _ hx => hx.2.1))
  have ret : t2.mem.readSize .q (p.child .wait .x86).sp = (p.child .wait .x86).ret := by
    change (u.mem.writeSize .q (t1.regs.rsp-8) (t1.rip+5)).readSize .q
      (p.frame .wait .windowsX86-8) = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc1,back];simp [plus,BitVec.add_assoc]
  refine ⟨t2,?_,loadCounter e bind start ?_ h.live h.df target ret ?_,
    ⟨start,Stored.extend g h.stored
      (MemoryFrame.weaken scratch (fun _ hx => ⟨hx.2.1,Nat.lt_of_lt_of_le hx.2.2
        (Nat.add_le_add_left (by decide : 32 ≤ 120) _)⟩)),h.arg,h.deadline,h.fs,h.gs,h.csr⟩⟩
  rotate_left
  · change t1.regs.rsp-8 = p.frame .wait .windowsX86-8
    rw [tos]
  · change u.regs.rsp+48 = p.frame .wait .windowsX86+48
    rw [h.sp] <;> rfl
  have trail : Segment (engine .windows p) p.ret u
      ((Wait.beginPlan p .windowsX86).drop 9) t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 20 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d7c2430_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 25 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-1006)), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [ope812fcffff_eq t1 h.live canCall]
    exact .nil _
  exact init.append trail

end Quic.ShellTime.X86_64.WaitProof
