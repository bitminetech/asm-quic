import Proofs.QuicTlsHashRISCV64Equal

noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private theorem Encoding.injective_fetch {a b : Encoding} (same : a.fetchResult = b.fetchResult) : a = b := by
  cases a <;> cases b <;> simp_all [Encoding.fetchResult]

theorem Replay.deterministic {profile : LinkProfile} {base : Address} {s t u : RAMMachine} {n : Nat}
    (a : Replay profile base s n t) (b : Replay profile base s n u) : t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | step sa _ _ fetchA decodeA retireA _ ih =>
    cases b with
    | step sb _ _ fetchB decodeB retireB rest =>
      have encoding := Encoding.injective_fetch (EStateM.Result.ok.inj (fetchA.symm.trans fetchB)).1
      have decoded : sa.instr = sb.instr := by
        rw [encoding] at decodeA
        exact (EStateM.Result.ok.inj (decodeA.symm.trans decodeB)).1
      rw [encoding, decoded] at retireA
      cases (EStateM.Result.ok.inj (retireA.symm.trans retireB)).2
      exact ih rest

theorem caller_trace : CallerTraceExpected := by
  intro p profile base a b ea eb same c d ra rb c' d' ca cb
  have aEntry := Replay.deterministic ra (replay_to_callee ea)
  have bEntry := Replay.deterministic rb (replay_to_callee eb)
  subst c
  subst d
  obtain ⟨outA, postA, _⟩ := observed_from_callee ea ca
  obtain ⟨outB, postB, _⟩ := observed_from_callee eb cb
  have frame : frameBase a = frameBase b := congrArg (fun sp => sp - 112) same.2.1
  refine ⟨_, _, outA, outB, observed_to_callee ea, ?_, rfl, postA, ?_, rfl⟩
  · rw [frame]
    exact observed_to_callee eb
  · rw [frame, same.2.2.2]
    exact postB

#print axioms caller_trace

end Quic.TlsHash.RISCV64
