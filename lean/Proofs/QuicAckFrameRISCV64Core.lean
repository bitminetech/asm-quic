import Proofs.QuicAckFramePosition
import Proofs.QuicAckFrameRISCV64Emit

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

def Saved (a : Invocation) (m : Bytes) :=
  ∀ j, j < (saved a).length → wordAt m (saveBase a.b + BitVec.ofNat 64 (8*j)) = (saved a)[j]!

theorem savedSpill (e : Loaded l a) (j : Nat) (hi : j < (saved a).length) :
    Spilled .linuxRV a.b (saveBase a.b + BitVec.ofNat 64 (8*j)) := by
  change j < 10 at hi
  rw [show saveBase a.b + BitVec.ofNat 64 (8*j) =
    a.b.fp .linuxRV + BitVec.ofNat 64 (0+8*j) from save_position a j]
  have fr : Registered.frame .linuxRV = 160 := by rfl
  have wk : workOffset .linuxRV = 112 := by rfl
  exact e.geometry.isSpilled (by omega) (by omega)

theorem Saved.keep (e : Loaded l a) {m u : Bytes} (h : Saved a m)
    (d : Keeps .linuxRV a.b m u) : Saved a u := by
  intro j hj
  exact (d _ (savedSpill e j hj)).trans (h j hj)

structure Core (a : Invocation) (s : RAMMachine) : Prop where
  saved : Saved a (bytes a s)
  stable : Stable .linuxRV a.b (bytes a s) (original a)
  sp : HasWord s 2 (a.b.fp .linuxRV)
  state : HasWord s 9 a.b.state
  request : HasWord s 18 a.b.request
  answer : HasWord s 20 a.b.answer

structure Cursor (a : Invocation) (s : RAMMachine) (i n : Nat) : Prop extends Core a s where
  slot : HasWord s 19 (rangeAt a.b i)
  left : HasWord s 21 (BitVec.ofNat 64 n)

theorem Cursor.advance (e : Loaded l a) (c : Cursor a s i n) {off : Nat}
    (h : Emitted l a k v off s t) : Cursor a t i n := by
  refine ⟨⟨Saved.keep e c.saved h.keeps,c.stable.compose h.stable,h.sp,?_,?_,?_⟩,?_,?_⟩
  · exact (h.kept .x9 (by simp [ScratchRegister])).trans c.state
  · exact (h.kept .x18 (by simp [ScratchRegister])).trans c.request
  · exact (h.kept .x20 (by simp [ScratchRegister])).trans c.answer
  · exact (h.kept .x19 (by simp [ScratchRegister])).trans c.slot
  · exact (h.kept .x21 (by simp [ScratchRegister])).trans c.left

end Quic.AckFrame.RISCV64
