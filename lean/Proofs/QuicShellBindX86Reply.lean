import Proofs.QuicShellBindX86Draft

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}


open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

theorem areaSafe (os : OS) (p : Key) (x : Address) (h : area os p x) :
    transient os p x := by
  refine ⟨h.2.1,?_⟩
  have bound := h.2.2
  have room : (if os = .windows then 40 else 0) ≤ frameSize .bind (profile os)-48 := by
    cases os <;> decide
  omega

structure Parked (os : OS) (p : Key) (s t : Cpu) (r : Report) (d : Option Word) (q : Query) : Prop
    extends Kept os p s t r d where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  link : if os = .linux then t.rip+2 = resume (profile os) p q ∧ t.regs.rsp = p.frame .bind (profile os)
    else t.regs.rsp = p.frame .bind (profile os)-8 ∧
      t.mem.readSize .q (p.frame .bind (profile os)-8) = resume (profile os) p q
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

structure Resumed (os : OS) (p : Key) (s t : Cpu) (loc : Nat) (r : Report)
    (d : Option Word) (env : Replies) (q : Query) : Prop
    extends Positioned os p s t loc r d where
  returned : Returned (profile os) p env (t.regs.rax) t.mem.read
    (familyWord os t.mem) (t.mem.readSize .d) q

theorem Reply.after (g : Geometry .bind (profile os) p) (h : Parked os p s t r d q)
    (safe : ∀ x, supplied (profile os) p q x → transient os p x)
    (a : Reply os p env q t u) :
    Resumed os p s u (transfer (profile os) q).resume r d env q := by
  have fr : MemoryFrame (transient os p) t.mem u.mem := by
    exact fun x no => a.outside x (fun hit => no (hit.elim (areaSafe _ _ x) (safe x)))
  have stack : Before os p t.mem u.mem := MemoryFrame.weaken fr (fun _ hit => hit.1)
  have broad : Frame os p s.mem u.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken stack (fun _ => Or.inl))
  have link := h.link
  have sp : u.regs.rsp = p.frame .bind (profile os) := by
    rw [a.sp]
    split <;> split at link <;> first | exact link.2 | contradiction | rw [link.1,BitVec.sub_add_cancel]
  obtain ⟨rbx,rbp,r12,r13,_,_,df,fs,gs,csr⟩ := a.keep
  have stable : Stable os p s u := ⟨broad,h.stored.extend g fr,a.live,sp,df,
    fs.trans h.fs,gs.trans h.gs,csr.trans h.csr⟩
  refine ⟨⟨stable,⟨rbx.trans h.ctx,rbp.trans h.input,r12.trans h.output,
    fun fd hd => r13.trans (h.handle fd hd),Draft.stack g h.draft stack⟩,?_⟩,a.returned⟩
  rw [a.pc]
  split <;> split at link <;> first | exact link.1 | contradiction | rw [link.1];exact link.2

theorem Reply.plain (g : Geometry .bind (profile os) p) (h : Parked os p s t r d q)
    (plain : Plain q) (answer : Reply os p env q t u) :
    Resumed os p s u (transfer (profile os) q).resume r d env q :=
  Reply.after g h (fun x hit => False.elim (plain.noWrites _ _ x hit)) answer

end Quic.ShellUDP.Bind.X86_64.BindProof
