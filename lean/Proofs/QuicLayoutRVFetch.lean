import Expected.QuicLayoutRV
import Proofs.RISCV64StableRAM

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Put24.Contract

/-- Replay the Sail instruction fetch at any linked instruction site,
including compressed instructions and the final mapped fetch granule. -/
theorem fetch_at {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ProtectedFrame entry.context.footprint entry.context.entry s)
    (pc : s.regs.get? .PC = some (entry.context.pc + BitVec.ofNat 64 i)) :
    (fetch ()).run s = .ok
      (if isRVC (imageHalf i) then .F_RVC (imageHalf i)
       else .F_Base (imageHalf (i+2) ++ imageHalf i)) s := by
  obtain ⟨word, low, upper⟩ := h.codeScope i hi
  exact fetch_from_initial_frame h.platform frame _ _ _ word low upper
    (h.code i hi) h.misa pc (h.codeAligned i hi)

theorem fetched_deterministic {s t u : RAMMachine} {a b}
    (one : Fetched s a t) (two : Fetched s b u) : a = b ∧ t = u := by
  induction one generalizing b u with
  | ret loaded returns retired =>
    cases two with
    | ret again _ step =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := EStateM.Result.ok.inj (loaded.symm.trans again)
      exact ⟨rfl, (EStateM.Result.ok.inj (retired.symm.trans step)).2⟩
    | next again onward _ _ =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := EStateM.Result.ok.inj (loaded.symm.trans again)
      rw [returns] at onward
      contradiction
  | next loaded onwards retired rest ih =>
    cases two with
    | ret again returns _ =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := EStateM.Result.ok.inj (loaded.symm.trans again)
      rw [returns] at onwards
      contradiction
    | next again _ step tail =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := EStateM.Result.ok.inj (loaded.symm.trans again)
      have same := (EStateM.Result.ok.inj (retired.symm.trans step)).2
      subst same
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

end Quic.Layout.RISCV64
