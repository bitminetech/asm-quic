import Proofs.QuicShellWaitX86Possible

import Proofs.QuicShellWaitX86Deadline

namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

variable {port : Port} {q : Query} {ans : Answer}

theorem scratchArea (g : Geometry .wait (profile os) p) {x : Word} (h : area os p x) :
    transient os p x := by
  refine ⟨h.2.1,?_⟩
  have top := h.2.2
  cases os <;> simp [profile,frameSize,image] at top ⊢ <;> omega

theorem transientFrame (h : MemoryFrame (transient os p) m z) : Frame os p m z :=
  MemoryFrame.weaken h (fun _ hit => hit.1)

theorem replyFrame (r : Reply os p s port ans t) :
    MemoryFrame (fun x => area os p x ∨ Wait.touched (profile os) port (args os s) x)
      s.mem t.mem :=
  fun x no => r.outside x (fun h => no (.inl h)) (fun h => no (.inr h))

structure Calling (os : OS) (p : Key) (w : Resources) (s t : Cpu) (port : Port) (q : Query) : Prop where
  direct : port ≠ .counter
  ready : Ready os p t port q
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  arg : t.regs.rbx = p.arg
  deadline : t.regs.rbp = w.deadline
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

theorem Calling.after (g : Geometry .wait (profile os) p)
    (h : Calling os p w s t port q) (r : Reply os p t port ans u)
    (buffer : ∀ x, Wait.touched (profile os) port (args os t) x → transient os p x) :
    Armed os p s w u ∧ u.rip = plus p.entry (Wait.resume (profile os) q) := by
  have ready := h.ready
  rw [Ready,if_neg h.direct] at ready
  have fr : MemoryFrame (transient os p) t.mem u.mem :=
    MemoryFrame.weaken (replyFrame r) (fun x hit => hit.elim (scratchArea g)
      (buffer x))
  have saved := Stored.extend g h.stored fr
  have broad := MemoryFrame.trans h.broad (transientFrame fr)
  obtain ⟨_,_,_,ret,_⟩ := ready
  obtain ⟨bx,bp,r12,r13,r14,r15,df,fs,gs,csr⟩ := r.keep
  refine ⟨⟨⟨broad,saved,r.live,?_,df,fs.trans h.fs,gs.trans h.gs,csr.trans h.csr⟩,
    bx.trans h.arg,bp.trans h.deadline⟩,?_⟩
  · rw [r.sp]
    by_cases lin : os = .linux
    · rw [if_pos lin] at ret ⊢
      exact ret.2
    · rw [if_neg lin] at ret ⊢
      rw [ret.1,BitVec.sub_add_cancel]
  · rw [r.pc]
    by_cases lin : os = .linux
    · rw [if_pos lin] at ret ⊢
      exact ret.1
    · rw [if_neg lin] at ret ⊢
      rw [ret.1,ret.2]

end Quic.ShellTime.X86_64.WaitProof
