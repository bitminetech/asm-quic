import Proofs.QuicMayElicitRVExecution
import Proofs.QuicMayElicitContract

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Contract

theorem linux_equal : LinuxExpected := by
  apply equal_from_execution
  · intro a h
    change Invocation at a
    have e : ExecutionEntry a.load a.args := h.1.1
    obtain ⟨c, u, ctx, r, t, start, branch, nested, inputs, call, tail, pc, lr, sp, status, abi, mem⟩ :=
      fetched_execution a.load a.args e
    refine ⟨?_, t, ?_, status, ⟨pc, lr, sp, abi⟩, mem, ?_⟩
    · intro c' u' f1 f2
      cases (EStateM.Result.ok.inj (start.symm.trans f1)).2
      cases (EStateM.Result.ok.inj (branch.symm.trans f2)).2
      exact ⟨ctx, nested, inputs⟩
    · obtain ⟨c', u', r', s1, s2, s3, obs⟩ := trace_execution e
      cases (EStateM.Result.ok.inj (start.symm.trans s1)).2
      cases (EStateM.Result.ok.inj (branch.symm.trans s2)).2
      cases (EStateM.Result.ok.inj (call.symm.trans s3)).2
      exact ⟨c, u, r, start, branch, call, tail, obs.symm⟩
    · intro i hi
      change t.mem[(a.args.physical a.args.out + BitVec.ofNat 64 i).toNat]? = _
      rw [mem]
      exact patchWord_byte _ _ _ i hi
  · intro a left right t u _ first second
    obtain ⟨c, s, r, h1, h2, h3, h4, h⟩ := first
    obtain ⟨c', s', r', g1, g2, g3, g4, k⟩ := second
    cases (EStateM.Result.ok.inj (h1.symm.trans g1)).2
    cases (EStateM.Result.ok.inj (h2.symm.trans g2)).2
    cases (EStateM.Result.ok.inj (h3.symm.trans g3)).2
    exact ⟨h.trans k.symm, (EStateM.Result.ok.inj (h4.symm.trans g4)).2⟩

end Quic.MayElicit.RVImage
