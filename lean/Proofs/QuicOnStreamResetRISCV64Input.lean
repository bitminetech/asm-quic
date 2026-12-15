import Proofs.QuicOnStreamResetRISCV64Send


noncomputable section
namespace Quic.OnStreamReset.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 3500000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)

open Quic.StreamResetLocal.Registered (arena streamOf errorOf)
open Quic.HeapFree.RISCV64 (mappedBytesView)
open Quic.HeapAlloc (readLE)
open Quic.StreamDropRx (readLE_succ)
theorem mapped_readLE (s : RAMMachine) (v : Address) (n : Nat)
    (bound : v.toNat+n ≤ 2^64) :
    (mappedBytes (mapping c.g s) v n).toNat = readLE (mappedBytesView c.g.physical s) v.toNat n := by
  induction n generalizing v with
  | zero => simp [mappedBytes, readLE, EthLib.Base.ByteOrder.ofLE]
  | succ n ih =>
    have byte : (mappedBytesView c.g.physical s v.toNat).toNat = ((mapping c.g s).byteAt v).toNat := by
      unfold mappedBytesView
      rw [if_pos v.isLt, BitVec.ofNat_toNat]
      rfl
    rw [readLE_succ, byte]
    cases n with
    | zero =>
      simp [mappedBytes, readLE, EthLib.Base.ByteOrder.ofLE]
    | succ n =>
      have next : (v+1#64).toNat = v.toNat+1 := by
        have fits : v.toNat+1 < 2^64 := by omega
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      have tail := ih (v+1#64) (by rw [next]; omega)
      rw [next] at tail
      simp only [mappedBytes, BitVec.toNat_append]
      rw [← Nat.shiftLeft_add_eq_or_of_lt ((mapping c.g s).byteAt v).isLt, Nat.shiftLeft_eq, tail]
      omega


abbrev memory (t : RAMMachine) := mappedBytesView c.g.physical t

theorem sameByte (h : Back c t es) (v : Address) (hit : frozen c.g (c.g.physical v).toNat) :
    memory c t v.toNat = memory c c.g.s v.toNat := by
  simp [memory,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat,mappedRead,unchanged c h _ hit]

theorem sameArena (h : Back c t es) :
    ∀ i < c.g.d.d.b.size, arena (memory c t) c.g.d.buffers i = arena (memory c c.g.s) c.g.d.buffers i := by
  intro i hi
  have valid : c.g.d.d.b.ram.Valid := c.grants.loans.geometry.stateValid
  have eq := sameByte c h (atByte c.g.d.d.b.state i) (.inr ⟨_,member (r := c.g.d.d.b.ram) valid hi,rfl⟩)
  change c.g.d.d.b.state.toNat + c.g.d.d.b.size ≤ 2^64 at valid
  rw [disp (by omega)] at eq
  exact eq

theorem sameError (h : Back c t es) :
    errorOf (memory c t) c.g.d.buffers = errorOf (memory c c.g.s) c.g.d.buffers := by
  apply StreamDropRx.readLE_agree
  intro i hi
  have valid : c.g.d.event.toNat + c.g.d.eventSize ≤ 2^64 := c.grants.loans.event
  have room := c.g.d.room
  have eq : c.g.d.buffers.error.toNat = c.g.d.event.toNat + 24 :=
    disp (base := c.g.d.event) (n := 24) (by omega)
  have addr : (atByte c.g.d.buffers.error i).toNat = c.g.d.buffers.error.toNat + i := disp (by omega)
  rw [← addr]
  apply sameByte c h
  left
  apply c.grants.code _ (.head _) _
  change c.g.d.event.toNat ≤ _ ∧ _ < c.g.d.event.toNat + c.g.d.eventSize
  rw [addr];omega

theorem memoryEq (eq : s.mem = t.mem) : memory c s = memory c t := by
  funext i
  simp only [memory,mappedBytesView,mappedRead,eq]

theorem visit (h : Back c t es) (p : Tested c t s) (yes : c.g.d.d.v.answer ≠ 0)
    (arrived : Arrival c.g.d c.g.physical (resetSeal c.g) (send c s)) :
    ∃ ys u, Visit c.resources c.g.physical (resetSeal c.g) (send c s) ys u := by
  have eq : memory c (send c s) = memory c t := memoryEq c (s := send c s) p.mem
  apply dispatch c.resources c.grants.loans arrived yes
  · rw [show mappedBytesView c.g.physical (send c s) = memory c t from eq]
    exact sameArena c h
  · rw [show mappedBytesView c.g.physical (send c s) = memory c t from eq]
    have valid : c.g.d.d.b.output.toNat+8 ≤ 2^64 := c.g.d.d.valid.output
    change readLE (mappedBytesView c.g.physical t) c.g.d.d.b.output.toNat 8 = _
    rw [← mapped_readLE c t _ _ valid,outputEq,resultWord c h]
  · rw [show mappedBytesView c.g.physical (send c s) = memory c t from eq]
    exact sameError c h

theorem staleResult (h : Back c t es) (no : c.g.d.d.v.answer = 0) :
    Exact c.resources (memory c t) :=
  stale c.resources no (sameArena c h)

end Quic.OnStreamReset.RVBody
