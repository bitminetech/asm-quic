import Proofs.QuicStreamDropRxWords
import Proofs.QuicOnStreamResetTransport

namespace Quic.OnStreamReset.Loans
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within disp member)
open Quic.HeapAlloc (Bytes)
open Quic.StreamResetLocal.Registered (arena streamOf errorOf untouched)

variable {p : Profile} {c : Data p} (h : Loans c)
include h

theorem resetNotReturn : c.ret ≠ c.reset.actualEntry := by
  have notIn := (h.regions (c.buffers.code p) (.head _)).2.2.2.2.1
  intro eq
  rw [eq] at notIn
  apply notIn
  exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < (StreamResetLocal.Registered.image p).length;cases p <;> decide)⟩

theorem protectOwn {a} (hit : c.own.Contains a) : untouched p c.buffers a := by
  have ht := h.stack
  have base := h.baseNat
  have inStack : c.stack.Contains a := by
    simp only [Region.Contains,Data.stack,Data.own] at hit ⊢
    omega
  have keep {r : Region} (mem : r ∈ c.areas) : ¬ r.Contains a :=
    fun bad => (h.borrowed r mem).2.2.1 _ bad hit
  exact ⟨keep (.head _),fun bad => h.data.2 _ inStack bad,
    keep (.tail _ (.head _)),keep (.tail _ (.tail _ (.head _)))⟩

theorem saved {i j : Nat} (fit : i+j < ownSize p) :
    untouched p c.buffers (atByte (atByte c.base i) j) := by
  apply h.protectOwn
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member (r := c.own) (by
    have ht := h.stack
    have base := h.baseNat
    simp only [Region.Valid,Data.own,Data.stack] at ht ⊢
    omega) fit

theorem arenaMatch {m actual : Bytes}
    (keep : ∀ v : Address, ¬ c.frame.Contains v → actual v.toNat = m v.toNat) :
    ∀ i < c.d.b.size, arena actual c.buffers i = arena m c.buffers i := by
  intro i hi
  have valid : c.d.b.ram.Valid := h.geometry.stateValid
  have hit := member (r := c.d.b.ram) valid hi
  have eq := keep _ (h.cleanRAM hit)
  change c.d.b.state.toNat + c.d.b.size ≤ 2^64 at valid
  change actual (atByte c.d.b.state i).toNat = m (atByte c.d.b.state i).toNat at eq
  rw [disp (by omega)] at eq
  exact eq

theorem errorMatch {m actual : Bytes}
    (keep : ∀ v : Address, ¬ c.frame.Contains v → actual v.toNat = m v.toNat) :
    errorOf actual c.buffers = errorOf m c.buffers := by
  apply StreamDropRx.readLE_agree
  intro i hi
  have valid : c.event.toNat + c.eventSize ≤ 2^64 := h.event
  have room := c.room
  have eq : (c.buffers.error).toNat = c.event.toNat + 24 :=
    disp (base := c.event) (n := 24) (by omega)
  have addr : (atByte c.buffers.error i).toNat = c.buffers.error.toNat + i := disp (by omega)
  rw [← addr]
  apply keep
  intro bad
  apply h.data.1 _ (h.frameIn.sub bad)
  change c.event.toNat ≤ _ ∧ _ < c.event.toNat + c.eventSize
  rw [addr]
  omega

end Quic.OnStreamReset.Loans
