import Expected.QuicOnStreamWriteRISCV64Children

noncomputable section
namespace Quic.OnStreamWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

theorem copyPC {pc : Address} {i : instruction} {s : RAMMachine}
    {e : Quic.Copy.RISCV64.Event} (h : Quic.Copy.RISCV64.observe pc i s = some e) :
    e.pc = pc := by
  unfold Quic.Copy.RISCV64.observe at h
  split at h
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
        rfl
      · contradiction
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · contradiction
  · cases h
    rfl

theorem copyUnique {a : Invocation} {s t u : RAMMachine}
    (x : transition a .copy s u) (y : transition a .copy s t) : u = t := by
  obtain ⟨xs, x, before, hu⟩ := x
  obtain ⟨ys, y, prior, ht⟩ := y
  induction x generalizing ys t with
  | done =>
    cases y with
    | done => rfl
    | step pc _ obs _ _ =>
      exact False.elim (prior _ List.mem_cons_self ((copyPC obs).trans (Option.some.inj (pc.symm.trans hu))))
  | step pc _ obs exec _ ih =>
    cases y with
    | done =>
      exact False.elim (before _ List.mem_cons_self ((copyPC obs).trans (Option.some.inj (pc.symm.trans ht))))
    | step _ _ _ other tail =>
      have eq := exec.symm.trans other
      cases eq
      apply ih <;> first
        | assumption
        | exact tail
        | exact fun e h => before e (.tail _ h)
        | exact fun e h => prior e (.tail _ h)

end Quic.OnStreamWrite.RISCV64
