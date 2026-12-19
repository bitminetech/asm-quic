import Proofs.QuicAckFramePosition
import Proofs.QuicAckFrameARM64Emit

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

def Saved (a : Invocation os) (m : Bytes) :=
  ∀ j, j < (saved a).length → wordAt m (saveBase a.b + BitVec.ofNat 64 (8*j)) = (saved a)[j]!

theorem savedSpill (e : Loaded l a) (j : Nat) (hi : j < (saved a).length) :
    Spilled os.profile a.b (saveBase a.b + BitVec.ofNat 64 (8*j)) := by
  change j < 8 at hi
  rw [show saveBase a.b + BitVec.ofNat 64 (8*j) =
    a.b.fp os.profile + BitVec.ofNat 64 (48+8*j) from save_position a j]
  have fr : Registered.frame os.profile = 144 := by cases os <;> rfl
  have wk : workOffset os.profile = 0 := by cases os <;> rfl
  exact e.geometry.isSpilled (by omega) (by omega)

theorem Saved.keep (e : Loaded l a) {m u : Bytes} (h : Saved a m)
    (d : Keeps os.profile a.b m u) : Saved a u := by
  intro j hj
  exact (d _ (savedSpill e j hj)).trans (h j hj)

structure Core (a : Invocation os) (s : State) : Prop where
  saved : Saved a (bytes s.mem)
  sp : s.sp = a.b.fp os.profile
  state : reg s 19 = a.b.state
  request : reg s 20 = a.b.request
  answer : reg s 22 = a.b.answer
  vector : s.vregs = a.initial.vregs
  fixed : ∀ j : BitVec 5, j = 18 ∨ (25 ≤ j.toNat ∧ j.toNat ≤ 28) →
    s.regs.read j = a.initial.regs.read j

structure Cursor (a : Invocation os) (s : State) (i n : Nat) : Prop extends Core a s where
  slot : reg s 21 = rangeAt a.b i
  left : reg s 23 = BitVec.ofNat 64 n

theorem Cursor.advance (e : Loaded l a) (c : Cursor a s i n) {off : Nat}
    (h : Emitted a k v off s t) : Cursor a t i n := by
  have keep (j : BitVec 5) (lo : 18 ≤ j.toNat) (hi : j.toNat < 30) :
      t.regs.read j = s.regs.read j := h.kept j lo hi
  refine ⟨⟨Saved.keep e c.saved h.keeps,h.sp,?_,?_,?_,h.vector.trans c.vector,?_⟩,?_,?_⟩
  · exact (keep 19 (by decide) (by decide)).trans c.state
  · exact (keep 20 (by decide) (by decide)).trans c.request
  · exact (keep 22 (by decide) (by decide)).trans c.answer
  · intro j hj
    refine (h.kept j ?_ ?_).trans (c.fixed j hj) <;> rcases hj with rfl|q <;> first | decide | omega
  · exact (keep 21 (by decide) (by decide)).trans c.slot
  · exact (keep 23 (by decide) (by decide)).trans c.left

end Quic.AckFrame.ARM64
