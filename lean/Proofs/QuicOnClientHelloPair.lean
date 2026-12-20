import Proofs.QuicOnClientHelloPrepared

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.TPRead (Wire)

variable {p : Profile} {b : Buffers} {m : Bytes} {cur : Address} {hi lo : UInt8} {xs : Wire}

theorem Span.pair (h : Span b m cur (hi::lo::xs)) :
    (inside b.input cur 1 ∧ b.input.Contains cur ∧ m cur.toNat = hi) ∧
    (inside b.input (cur+1) 1 ∧ b.input.Contains (cur+1) ∧ m (cur+1).toNat = lo) := by
  have a := (h.location (i := 0) (by simp)).2
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at a
  exact ⟨a,(h.location (i := 1) (by simp)).2⟩

theorem Geometry.slotByte (g : Geometry p b) {i : Nat} (fit : i < 32) :
    Writable p b (slot p b i) := by
  have ok := g.slotInside (i := i) (n := 1) (by omega) (by decide)
  refine .inr (.inl ?_)
  unfold inside at ok
  unfold Region.Contains
  omega

theorem Geometry.slotWord (g : Geometry p b) {i : Nat} (fit : i + 8 ≤ 32 + p.stack) :
    writes p b (slot p b i) 8 :=
  .inr (.inl (g.slotInside fit (by decide)))

end Quic.OnClientHello.Registered
