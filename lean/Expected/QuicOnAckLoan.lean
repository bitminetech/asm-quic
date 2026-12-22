import Expected.QuicOnAckGoneArgs

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

variable {p : Profile} {b : Buffers} {n : Nat}

def borrowed (p : Profile) (b : Buffers) (n : Nat) : Region :=
  ⟨childSP p b - BitVec.ofNat 64 n,n + p.stack⟩

structure Loan (p : Profile) (b : Buffers) (n : Nat) : Prop where
  space : n ≤ (childSP p b).toNat
  span : inside (b.scratch p) (borrowed p b n).base (n+p.stack)
  limit : (borrowed p b n).base.toNat + (n+p.stack) = (b.fp p).toNat

theorem Geometry.loan (g : Geometry p b) (bound : n ≤ DetectLoss.Registered.totalSize p) :
    Loan p b n := by
  have fp := g.fp_nat
  have sp := g.nested_sp
  have sb := g.stack_nat
  have room := g.below
  unfold writable depth at *
  have enough : n ≤ (childSP p b).toNat := by rw [childSP,sp];omega
  have low : (borrowed p b n).base.toNat = (childSP p b).toNat-n := by
    change (childSP p b - BitVec.ofNat 64 n).toNat = _
    have := (childSP p b).isLt
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    omega
  refine ⟨enough,?_,?_⟩
  · change (b.stackBase p).toNat ≤ _ ∧ _ + _ ≤ (b.stackBase p).toNat + writable p
    rw [low,childSP,sp]
    unfold writable depth
    omega
  rw [low,childSP,sp];omega

def residentText (p : Profile) (b : Buffers) (text : Region) : Prop :=
  text.Valid ∧ (b.code p).Disjoint text ∧ ∀ v, text.Contains v → untouched p b v

end Quic.OnAck.Registered
