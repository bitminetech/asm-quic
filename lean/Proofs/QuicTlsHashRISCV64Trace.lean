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

private theorem siteAt_offset_unique (profile : LinkProfile) :
    ∀ i j : Fin 32, (siteAt profile i).offset = (siteAt profile j).offset → i = j := by
  cases profile <;> decide +kernel

private theorem unique_site {profile : LinkProfile} {a b : Site}
    (ha : a ∈ sites profile) (hb : b ∈ sites profile) (same : a.offset = b.offset) : a = b := by
  obtain ⟨i, hi, ai⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, bj⟩ := List.mem_iff_getElem.mp hb
  have ilt : i < 32 := hi
  have jlt : j < 32 := hj
  have ei : siteAt profile ⟨i, ilt⟩ = a := ai
  have ej : siteAt profile ⟨j, jlt⟩ = b := bj
  rw [← ei, ← ej] at same ⊢
  rw [siteAt_offset_unique profile _ _ same]

private theorem site_offset_bound (profile : LinkProfile) :
    ∀ i : Fin 32, (siteAt profile i).offset < 2^64 := by
  cases profile <;> decide +kernel

private theorem member_offset_bound {profile : LinkProfile} {s : Site} (h : s ∈ sites profile) :
    s.offset < 2^64 := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp h
  subst s
  exact site_offset_bound profile ⟨i, hi⟩

theorem ObservedReplay.deterministic {profile : LinkProfile} {base : Address} {s t u : RAMMachine}
    {a b : List Observation} (x : ObservedReplay profile base s a t)
    (y : ObservedReplay profile base s b u) (count : a.length = b.length) : a = b ∧ t = u := by
  induction x generalizing b u with
  | done =>
    cases y with
    | done => exact ⟨rfl, rfl⟩
    | step => simp at count
  | step sa aMem aPC _ _ aRetire aObs _ ih =>
    cases y with
    | done => simp at count
    | step sb bMem bPC _ _ bRetire bObs last =>
      have encoded := Option.some.inj (aPC.symm.trans bPC)
      rw [BitVec.add_right_inj] at encoded
      have offsets := congrArg BitVec.toNat encoded
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (member_offset_bound aMem), Nat.mod_eq_of_lt (member_offset_bound bMem)] at offsets
      cases unique_site aMem bMem offsets
      cases (EStateM.Result.ok.inj (aRetire.symm.trans bRetire)).2
      have ⟨same, endState⟩ := ih last (by simpa only [List.length_cons, Nat.succ.injEq] using count)
      rw [← aObs, ← bObs, same]
      exact ⟨rfl, endState⟩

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
