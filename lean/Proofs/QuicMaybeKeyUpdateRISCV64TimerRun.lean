import Proofs.QuicPhaseStartRISCV64Equal
import Expected.QuicMaybeKeyUpdateRISCV64TimerOps


namespace Quic.PhaseStart.RISCV64
open Quic.CloseTimer (checkedDeadline checkedAdd)
open LeanRV64D
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)


theorem runTimer {p : Placement} {c : Call} (e : Entry p c) (ram : LeafRAM p c) :
    ∃ t log, Runs p c t log := by
  obtain ⟨ctx, resumed, trace, first, call, pto, ra, inputs, assembled, frontSteps, pc, sp, status,
    mem, frame, conn, space, out, _⟩ := through_call_ready p c e ram
  obtain ⟨final, suffix, preserved, atCaller, lr, stack, ok, result, suffixSteps⟩ :=
    suffix_equal p c resumed e frame pc sp status mem
  refine ⟨final,_,ctx,resumed,⟨inputs,pto,conn,space,out,ra⟩,first,call,suffix,preserved,
    atCaller,lr,stack,ok,?_,rfl,?_⟩
  · have arithmetic := arithmetic_equal (snapshot p c) (ptoInputs p c).smooth
      (ptoInputs p c).variance (ptoInputs p c).delay (ptoInputs p c).count
    exact result.trans (congrArg (fun date => (finishMemory p c (throughCallMemory p c) date).mem) arithmetic)
  · rw [← assembled, List.length_append]
    omega

theorem Runs.common {p : Placement} {s t : Call} {u v a b}
    (l : Runs p s u a) (r : Runs p t v b)
    (base : s.base = t.base) (conn : s.conn = t.conn) (clock : s.clock = t.clock)
    (stack : s.stack = t.stack) (now : snapshot p s = snapshot p t)
    (words : ptoInputs p s = ptoInputs p t) : a = b := by
  obtain ⟨i,_,⟨iv,ib,ic,ia,io,_⟩,_,_,_,_,_,_,_,_,_,ha,_⟩ := l
  obtain ⟨j,_,⟨jv,jb,jc,ja,jo,_⟩,_,_,_,_,_,_,_,_,_,hb,_⟩ := r
  rw [ha,hb]
  have slots (n : Nat) : slot s n = slot t n := by simp only [slot, frameBase, stack]
  have leaf := Quic.PTOPeriodUncapped.RISCV64.public_trace i j (iv.trans (words.trans jv.symm))
    (ib.trans ((show ptoBase s = ptoBase t by simp only [ptoBase, base]).trans jb.symm))
    (ic.trans (conn.trans jc.symm)) (ia.trans ((slots 3).trans ja.symm)) (io.trans ((slots 4).trans jo.symm))
  have deadline (now : Word) (v : Option Word) : deadlineTrace s now v = deadlineTrace t now v := by
    simp only [deadlineTrace, addTrace, plain, base]
  simp only [prefixTrace, suffixTrace, loadsTrace, finishTrace, plain, postPeriod,
    base, conn, clock, slots, now, words, leaf, deadline]

end Quic.PhaseStart.RISCV64
