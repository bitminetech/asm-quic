import Proofs.QuicOnOpenStreamData

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten submem)
open Quic.HeapAlloc.Registered (offset_in offset_nat)

variable {p : Profile} {b : Buffers} {v w : Address} {m n orig : Bytes}

theorem byte_shift (w bits : Nat) (v : BitVec bits) (j : Nat) (h : j < w) :
    (EthLib.Base.ByteOrder.toLE w v.toNat).getD j 0 =
      UInt8.ofBitVec ((v >>> (8 * j)).setWidth 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem wordBytes (fit : v.toNat + 8 ≤ 2^64)
    (read : ∀ i < 8, m (v + BitVec.ofNat 64 i).toNat =
      UInt8.ofBitVec ((w >>> (8*i)).setWidth 8)) : wordAt m v = w := by
  refine Eq.trans ?_ (wordWritten m v w)
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) fit (w := 1) hi (by decide)
  have eq := read i hi
  rw [pos] at eq
  unfold written Write.apply
  dsimp only
  rw [if_pos (by omega),Nat.add_sub_cancel_left,byte_shift _ _ _ _ hi,eq]

def changed (p : Profile) (b : Buffers) (q : Address) :=
  (b.connBuffers p).result.Contains q ∨ ((b.connBuffers p).frame p).Contains q

theorem Geometry.changed_scratch (g : Geometry p b) (h : changed p b v) :
    (b.scratch p).Contains v :=
  h.elim (submem g.outputFit) (submem g.lookupFrame)

def Unchanged (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ q : Address, ¬ changed p b q → n q.toNat = m q.toNat

theorem Unchanged.view (h : Unchanged p b m n) (g : Geometry p b) (prior : View b m orig) :
    View b n orig := by
  intro q region
  refine (h q ?_).trans (prior q region)
  intro change
  have stack := submem (Geometry.scratchStack p b) (g.changed_scratch change)
  rcases region with event|state|actions
  · exact g.eventApart (by simp) q event stack
  · exact g.stateApart (by simp) q state stack
  · exact g.actionsApart (by simp) q actions stack

theorem Unchanged.word (h : Unchanged p b m n) (g : Geometry p b)
    (fit : v.toNat + 8 ≤ 2^64) (above : (b.fp p).toNat ≤ v.toNat)
    (apart : v.toNat+8 ≤ (b.request p).toNat ∨ (b.request p).toNat+8 ≤ v.toNat) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) fit (w := 1) hi (by decide)
  rw [← pos]
  apply h
  rintro (left|right)
  · change (Region.mk (b.request p) 8).Contains _ at left
    unfold Region.Contains at left
    dsimp only at left
    omega
  · have hi := g.lookupStack.2.1
    have eq := g.child_nat
    unfold Lookup.Buffers.frame Region.Contains at right
    dsimp only at right
    omega

end Quic.OnOpenStream.Registered
