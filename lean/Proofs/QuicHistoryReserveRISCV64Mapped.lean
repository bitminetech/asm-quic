import Proofs.QuicHistoryReserveSaved
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Limit
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Quic.HeapAlloc.RISCV64 (patch patch_outside toLE_shift)
attribute [local irreducible] readLE

theorem readView (c : Call) (s : RAMMachine) (v : Address) (w : Nat) (fit : v.toNat + w ≤ 2^64) :
    readLE (mappedBytesView c.g.physical s) v.toNat w = (mappedBytes (mapping c.g s) v w).toNat :=
  HeapAlloc.RISCV64.readLE_mapped (allocInvocation c s) s v w fit

theorem stateLoad {data : Bytes} {i w : Nat} (h : Matches (mappedBytesView c.g.physical s) c.g.d.b.ram data)
    (fit : i+w ≤ c.g.d.b.extent) (pos : 0 < w) :
    (mappedBytes (mapping c.g s) (Offset c.g.d.b.state i) w).toNat = readLE data i w := by
  have ok := HeapAlloc.Registered.inside_offset c.g.d.valid.state fit pos
  exact (readView c s _ w (Nat.le_trans ok.2 c.g.d.valid.state)).symm.trans
    (h.read c.g.d.valid.state fit pos)

private theorem patch_byte (s : RAMMachine) (v : Address) (w : Nat) (data : BitVec (8 * w))
    (small : w ≤ 8) (i : Nat) (hi : i < w) :
    (patch s v w data).mem[(v + BitVec.ofNat 64 i).toNat]? =
      some ((data >>> (8 * i)).setWidth 8) := by
  let step := fun m j => patchRAM m (v + BitVec.ofNat 64 j) ((data >>> (8 * j)).setWidth 8)
  let q := (v + BitVec.ofNat 64 i).toNat
  have apart (j : Nat) (hj : j < w) (neq : i ≠ j) : q ≠ (v + BitVec.ofNat 64 j).toNat := by
    intro eq
    unfold q at eq
    have jl : j < 2^64 := by omega
    have il : i < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jl, Nat.mod_eq_of_lt il] at eq
    have bound := v.isLt
    omega
  have keep (xs : List Nat) (m : RAMMachine) (h : ∀ j ∈ xs, j < w ∧ i ≠ j) :
      (xs.foldl step m).mem[q]? = m.mem[q]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons j xs ih =>
      rw [List.foldl_cons, ih _ (fun k hk => h k (List.mem_cons_of_mem j hk))]
      obtain ⟨lim, ne⟩ := h j (by simp)
      exact patchRAM_outside _ _ _ _ (apart j lim ne)
  have loop (xs : List Nat) (m : RAMMachine) (nd : xs.Nodup)
      (h : ∀ j ∈ xs, j < w) (hit : i ∈ xs) :
      (xs.foldl step m).mem[q]? = some ((data >>> (8 * i)).setWidth 8) := by
    induction xs generalizing m with
    | nil => simp at hit
    | cons j xs ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hit with rfl | tail
      · rw [keep _ _ (fun k hk => ⟨h k (List.mem_cons_of_mem i hk), fun eq =>
            (List.nodup_cons.mp nd).1 (eq ▸ hk)⟩)]
        exact patchRAM_at _ _ _
      · exact ih _ (List.nodup_cons.mp nd).2 (fun k hk => h k (List.mem_cons_of_mem j hk)) tail
  exact loop _ _ List.nodup_range (fun j hj => List.mem_range.mp hj) (List.mem_range.mpr hi)

theorem putView (c : Call) (s : RAMMachine) (v x : Address)
    (fit : v.toNat + 8 ≤ 2^64) (wr : canWrite c.g.d.b v 8) :
    mappedBytesView c.g.physical (patch s (c.g.physical v) 8 x) =
      Registered.put (mappedBytesView c.g.physical s) v x.toNat := by
  funext q
  by_cases hit : v.toNat ≤ q ∧ q < v.toNat + 8
  · have bound : q < 2^64 := by omega
    have idx : q - v.toNat < 8 := by omega
    have eq : v + BitVec.ofNat 64 (q - v.toNat) = BitVec.ofNat 64 q := by
      conv => lhs; lhs; rw [← show BitVec.ofNat 64 v.toNat = v by simp]
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le hit.1]
    unfold Registered.put HeapAlloc.Write.apply mappedBytesView mappedRead
    rw [if_pos hit,if_pos bound,← eq,c.loaded.writeLinear _ _ wr _ idx,
      patch_byte _ _ _ _ (by decide : 8 ≤ 8) _ idx]
    exact (toLE_shift 8 64 x _ idx).symm
  · rw [putOther hit]
    unfold mappedBytesView mappedRead
    by_cases bound : q < 2^64
    · rw [if_pos bound,if_pos bound,patch_outside]
      intro i hi eq
      rw [← c.loaded.writeLinear _ _ wr _ hi] at eq
      have e := c.loaded.writeInjective _ _ _ wr _ hi (BitVec.eq_of_toNat_eq eq.symm)
      have nat := congrArg BitVec.toNat e
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at nat
      omega
    · rw [if_neg bound,if_neg bound]

end Quic.HistoryReserve.RVBody
