import Proofs.QuicOnClientHelloField
import Proofs.QuicOnClientHelloRestore
import Proofs.QuicTPWriteCopy

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt wordWritten written)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.TPWrite.Registered (ByteWrite)

def decoderOffset : Profile → Nat
  | .linuxRV => 112
  | .linuxArm | .macosArm | .windowsArm => 0
  | _ => 32

def decoderEnd (p : Profile) := decoderOffset p + 32 + p.stack

def slot (p : Profile) (b : Buffers) (i : Nat) := cell p b (decoderOffset p + i)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {i j k n : Nat} {v w : Address} {x : UInt8}

theorem Geometry.pos (g : Geometry p b) (bound : i < frame p) :
    (cell p b i).toNat = (b.fp p).toNat + i :=
  offset_nat g.frameValid (d := i) (w := 1) bound (by decide)

theorem decoderFit (p : Profile) : decoderEnd p ≤ frame p := by cases p <;> decide

/-- Only offsets in the half-open interval [lo,hi) may change. -/
def Edit (p : Profile) (b : Buffers) (m t : Bytes) (lo hi : Nat) :=
  ∀ a : Address, a.toNat < (b.fp p).toNat + lo ∨ (b.fp p).toNat + hi ≤ a.toNat →
    t a.toNat = m a.toNat

theorem Edit.refl (p : Profile) (b : Buffers) (m : Bytes) (i j : Nat) : Edit p b m m i j :=
  fun _ _ => rfl

theorem Edit.thenEdit {i' j' lo hi : Nat} (h : Edit p b m t i j) (f : Edit p b t u i' j')
    (lower : lo ≤ i ∧ lo ≤ i') (upper : j ≤ hi ∧ j' ≤ hi) : Edit p b m u lo hi := by
  intro a ha
  rw [f a (by omega),h a (by omega)]

theorem Edit.word (g : Geometry p b) (fit : i+8 ≤ frame p) (store : t = written m (cell p b i) w) :
    Edit p b m t i (i+8) := by
  intro a ha
  have loc := g.pos (i := i) (by omega)
  have miss : ¬ ((cell p b i).toNat ≤ a.toNat ∧ a.toNat < (cell p b i).toNat + 8) := by omega
  simp only [store,written,Quic.HeapAlloc.Write.apply,miss,if_false]

theorem Edit.byte (g : Geometry p b) (fit : i < frame p)
    (store : ByteWrite m t (cell p b i) x) : Edit p b m t i (i+1) := by
  intro a ha
  have miss : a ≠ cell p b i := by
    intro h
    rw [h,g.pos fit] at ha
    omega
  rw [store,if_neg miss]

theorem Edit.atByte (h : Edit p b m t i j) (g : Geometry p b)
    (fit : k < frame p) (apart : k < i ∨ j ≤ k) :
    t (cell p b k).toNat = m (cell p b k).toNat :=
  h _ (by rw [g.pos fit];omega)

theorem Edit.atWord (h : Edit p b m t i j) (g : Geometry p b)
    (fit : k+8 ≤ frame p) (apart : k+8 ≤ i ∨ j ≤ k) :
    wordAt t (cell p b k) = wordAt m (cell p b k) := by
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro d hd
  have pos := g.pos (i := k) (by omega)
  have fit' := g.frameValid
  simp only [Region.Valid] at fit'
  have addr : (cell p b k + BitVec.ofNat 64 d).toNat = (cell p b k).toNat + d := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show d < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [← addr]
  exact h _ (by rw [addr];omega)

theorem Edit.outside (h : Edit p b m t i j) (g : Geometry p b) (fit : j ≤ frame p)
    (a : Address) (away : ¬ (b.scratch p).Contains a) : t a.toNat = m a.toNat := by
  have := g.fp_nat
  have := g.below
  simp only [Region.Contains,Buffers.scratch,g.stack_nat,writable] at away
  unfold writable at *
  apply h
  omega

theorem Edit.input (h : Edit p b m t i j) (g : Geometry p b) (fit : j ≤ frame p)
    (hit : b.input.Contains v) : t v.toNat = m v.toNat :=
  h.outside g fit _ (g.inputProtected hit).2.1

structure Prepared (p : Profile) (b : Buffers) (m t : Bytes) (cur : Address)
    (hi lo : UInt8) (bound : Address := b.stop) : Prop where
  changed : Edit p b m t (decoderOffset p) (decoderEnd p)
  cursor : wordAt t (slot p b 24) = cur
  limit : p.stack = 8 → wordAt t (slot p b 32) = bound
  first : t (slot p b 0).toNat = hi
  second : t (slot p b 1).toNat = lo
  count : wordAt t (slot p b 8) = 2

end Quic.OnClientHello.Registered
