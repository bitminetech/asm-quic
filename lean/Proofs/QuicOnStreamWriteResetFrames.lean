import Proofs.QuicOnStreamWriteCopyGeometry

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamDrop.Registered (rxWord stackWritable)

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {p : Profile} {b : Buffers}


def Within (r area : Region) := inside area r.base r.size

theorem Within.valid {r area : Region} (h : Within r area) (ok : area.Valid) :
    r.Valid := subvalid ok h

theorem Within.sub {r area : Region} {v} (h : Within r area) (hit : r.Contains v) :
    area.Contains v := submem h hit

theorem disjoint_of_end {r s : Region} (h : r.base.toNat + r.size ≤ s.base.toNat) :
    r.Disjoint s := by
  intro v a b
  exact Nat.not_lt_of_le (Nat.le_trans h b.1) a.2

theorem apart_symm {r s : Region} (h : r.Disjoint s) : s.Disjoint r :=
  fun v a b => h v b a


structure ResetFrames (p : Profile) (b : Buffers) : Prop where
  room : 16 ≤ (b.resetBuffers p).sp.toNat
  dropRoom : stackWritable p ≤ ((b.resetBuffers p).drop p).sp.toNat
  rxRoom : StreamDropRx.Registered.stackWritable p ≤ ((b.resetBuffers p).receiver p).sp.toNat
  wordAligned : ((b.resetBuffers p).receiver p).offset.toNat % 8 = 0
  childAligned : (((b.resetBuffers p).drop p).stackBase p).toNat % 16 = p.stack
  reset : Within ((b.resetBuffers p).stackRead p) (b.scratch p)
  drop : Within (((b.resetBuffers p).drop p).stackRead p) (b.scratch p)
  receive : Within (((b.resetBuffers p).receiver p).stackRead p) (b.scratch p)
  word : Within ((b.resetBuffers p).receiver p).offsetRegion (b.scratch p)
  wordApart : ((b.resetBuffers p).receiver p).offsetRegion.Disjoint (((b.resetBuffers p).receiver p).stackRead p)
  recvApart : (((b.resetBuffers p).drop p).stackRead p).Disjoint (((b.resetBuffers p).receiver p).stackWrite p)
  frames : (b.resetBuffers p).stackWrite.base.toNat ≥ (((b.resetBuffers p).drop p).stackWrite p).base.toNat + (((b.resetBuffers p).drop p).stackWrite p).size
  recvLower : (b.resetBuffers p).stackWrite.base.toNat ≥ (((b.resetBuffers p).receiver p).stackWrite p).base.toNat + (((b.resetBuffers p).receiver p).stackWrite p).size
  below : ∀ r ∈ [(b.resetBuffers p).stackRead p, ((b.resetBuffers p).drop p).stackRead p, ((b.resetBuffers p).receiver p).stackRead p],
    r.base.toNat + r.size ≤ (b.fp p).toNat

theorem sub_nat {s : Address} {n : Nat} (ok : n ≤ s.toNat) :
    (s - BitVec.ofNat 64 n).toNat + n = s.toNat := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Geometry.resetFrames (g : Geometry p b) : ResetFrames p b := by
  have lo := g.stack_nat
  have sp := g.fp_nat
  have child := g.child_nat
  have align := g.child_aligned
  have below := g.below
  unfold writable at *
  have sz : 32 ≤ stackWritable p ∧ stackWritable p % 16 = 0 ∧
      8 ≤ (rxWord p).toNat ∧ (rxWord p).toNat ≤ 16 ∧
      (rxWord p).toNat % 8 = 0 ∧ p.stack ≤ 8 ∧ p.stack % 8 = 0 :=
    by cases p <;> decide
  have outer : (b.resetBuffers p).frame.toNat + 16 = (b.childSP p).toNat :=
    sub_nat (s := b.childSP p) (n := 16) (by omega)
  have inner : (((b.resetBuffers p).drop p).stackBase p).toNat + stackWritable p = (b.resetBuffers p).frame.toNat :=
    sub_nat (s := (b.resetBuffers p).frame) (n := stackWritable p) (by omega)
  have last : (((b.resetBuffers p).receiver p).stackBase p).toNat + StreamDropRx.Registered.stackWritable p =
      (((b.resetBuffers p).drop p).stackBase p).toNat :=
    sub_nat (s := ((b.resetBuffers p).drop p).stackBase p) (n := StreamDropRx.Registered.stackWritable p) (by omega)
  have arg : ((b.resetBuffers p).receiver p).offset.toNat + (rxWord p).toNat = (b.resetBuffers p).frame.toNat := by
    change ((b.resetBuffers p).frame - rxWord p).toNat + _ = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  refine ⟨?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_,
    apart_symm (disjoint_of_end ?_), apart_symm (disjoint_of_end ?_), ?_, ?_, ?_⟩
  · change 16 ≤ (b.childSP p).toNat; omega
  · change _ ≤ (b.resetBuffers p).frame.toNat; omega
  · change _ ≤ (((b.resetBuffers p).drop p).stackBase p).toNat; omega
  · change (b.stackBase p).toNat ≤ (b.resetBuffers p).frame.toNat ∧
      (b.resetBuffers p).frame.toNat + (16 + p.stack) ≤ (b.stackBase p).toNat + writable p
    unfold writable; omega
  · change (b.stackBase p).toNat ≤ (((b.resetBuffers p).drop p).stackBase p).toNat ∧
      (((b.resetBuffers p).drop p).stackBase p).toNat + (stackWritable p + p.stack) ≤ (b.stackBase p).toNat + writable p
    unfold writable; omega
  · change (b.stackBase p).toNat ≤ (((b.resetBuffers p).receiver p).stackBase p).toNat ∧
      (((b.resetBuffers p).receiver p).stackBase p).toNat + (StreamDropRx.Registered.stackWritable p + p.stack) ≤
        (b.stackBase p).toNat + writable p
    unfold writable; omega
  · change (b.stackBase p).toNat ≤ ((b.resetBuffers p).receiver p).offset.toNat ∧
      ((b.resetBuffers p).receiver p).offset.toNat + 8 ≤ (b.stackBase p).toNat + writable p
    unfold writable; omega
  · change (((b.resetBuffers p).receiver p).stackBase p).toNat + (StreamDropRx.Registered.stackWritable p + p.stack) ≤ ((b.resetBuffers p).receiver p).offset.toNat
    omega
  · exact (Nat.le_of_eq last)
  · exact (Nat.le_of_eq inner)
  · exact Nat.le_trans (Nat.le_of_eq last) (show (((b.resetBuffers p).drop p).stackBase p).toNat ≤ (b.resetBuffers p).frame.toNat by omega)
  · intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl
    · change (b.resetBuffers p).frame.toNat + (16 + p.stack) ≤ _; omega
    · change (((b.resetBuffers p).drop p).stackBase p).toNat + (stackWritable p + p.stack) ≤ _; omega
    · change (((b.resetBuffers p).receiver p).stackBase p).toNat + (StreamDropRx.Registered.stackWritable p + p.stack) ≤ _
      omega

end Quic.OnStreamWrite.Registered
