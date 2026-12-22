import Expected.QuicMaybeKeyUpdateX86TimerOps
import Proofs.QuicPhaseStartX86_64Equal
import Proofs.QuicPhaseStartX86_64Prefix

namespace Quic.PhaseStart.X86_64
open X86

private theorem localUnique {base : Word} {s t u : Cpu} {a b}
    (x : Fetched base s a t) (y : Fetched base s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next live step _ ih =>
    cases y with
    | done => simp at len
    | next live₂ step₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)


theorem runTimer {base : Word} {s : Cpu} {r w x} (e : Entry base s r w x) :
    ∃ u log, Runs base s u log := by
  obtain ⟨i,j,t,pre,pto,post,pc,sp,live,ok,regs,amb,mem,bound⟩ := equal base s r w x e
  obtain ⟨k,front,_,conn,space,out,stack,_,_,inputs,_⟩ := prefix_ready base s r w x e
  have loc := localUnique pre front rfl
  subst k
  exact ⟨t,_,i,j,⟨inputs,conn,space,out,stack⟩,pre,pto,post,rfl,bound,pc,sp,live,ok,regs,amb,mem⟩

theorem Runs.common {base : Word} {s t u v : Cpu} {a b} (left : Runs base s u a)
    (right : Runs base t v b) (conn : s.regs.rdi = t.regs.rdi) (clock : s.regs.rsi = t.regs.rsi)
    (stack : s.regs.rsp = t.regs.rsp) (now : snapshot s = snapshot t)
    (words : ptoInputs s = ptoInputs t) : a = b := by
  obtain ⟨i,_,⟨iv,ic,ia,io,isp⟩,_,_,_,ha,_⟩ := left
  obtain ⟨j,_,⟨jv,jc,ja,jo,jsp⟩,_,_,_,hb,_⟩ := right
  rw [ha,hb]
  have frame : stackBase s = stackBase t := congrArg (· - 48) stack
  have leaf := Quic.PTOPeriodUncapped.X86_64.public_trace (ptoBase base) i j
    (iv.trans (words.trans jv.symm)) (ic.trans (conn.trans jc.symm))
    (ia.trans ((congrArg (· + 24) frame).trans ja.symm))
    (io.trans ((congrArg (· + 32) frame).trans jo.symm))
    (isp.trans (frame.trans jsp.symm))
  simp only [prefixTrace, suffixTrace, readClockTrace, storesTrace, postPeriod,
    conn, clock, stack, frame, now, words, leaf]


end Quic.PhaseStart.X86_64
