import Expected.QuicMaybeKeyUpdateARM64TimerOps
import Proofs.QuicPhaseStartARM64Equal
import Proofs.QuicPhaseStartARM64Prefix

namespace Quic.PhaseStart.ARM64
open Arm64
open Quic.PTOPeriodUncapped.ARM64 (ptr)

private theorem localUnique {base : Program} {s t u : State} {a b}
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


theorem runTimer {base : Word} {s : State} (e : Entry base s) :
    ∃ u log, Runs base s u log := by
  obtain ⟨i,j,t,pre,pto,post,pc,sp,live,ok,fp,lr,regs,amb,mem,bound⟩ := equal base s e
  obtain ⟨k,⟨conn,space⟩,ready⟩ := prepared_ready base s e
  have loc := localUnique pre.history ready.history rfl
  subst k
  exact ⟨t,_,i,j,conn,space,pre,pto,post,pc,sp,live,ok,fp,lr,regs,amb,mem,rfl,bound⟩

theorem Runs.common {base : Word} {s t u v : State} {a b} (left : Runs base s u a)
    (right : Runs base t v b) (conn : ptr s 0 = ptr t 0) (clock : ptr s 1 = ptr t 1)
    (stack : s.sp = t.sp) (now : snapshot s = snapshot t)
    (words : ptoInputs s = ptoInputs t) : a = b := by
  obtain ⟨i,_,ic,ia,p,_,_,_,_,_,_,_,_,_,_,_,ha,_⟩ := left
  obtain ⟨j,_,jc,ja,q,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := right
  rw [ha,hb]
  have frame : stackBase s = stackBase t := congrArg (· - 48) stack
  have leaf := Quic.PTOPeriodUncapped.ARM64.public_trace (ptoBase base) i j
    (p.inputs.trans (words.trans q.inputs.symm)) (ic.trans (conn.trans jc.symm))
    (ia.trans ((congrArg (· + 32) frame).trans ja.symm))
    (p.output.trans ((congrArg (· + 40) frame).trans q.output.symm))
  simp only [prefixTrace, suffixTrace, postPeriod, conn, clock, frame, now, words, leaf]


end Quic.PhaseStart.ARM64
