import Proofs.QuicAckFramePosition
import Proofs.QuicAckFrameX86Emit

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

def Saved (a : Invocation os) (m : Bytes) :=
  ∀ j, j < (saved a).length → wordAt m (saveBase a.b + BitVec.ofNat 64 (8*j)) = (saved a)[j]!

theorem savedSpill (e : Loaded l a) (j : Nat) (hi : j < (saved a).length) :
    Spilled os.profile a.b (saveBase a.b + BitVec.ofNat 64 (8*j)) := by
  change j < 4 at hi
  rw [show saveBase a.b + BitVec.ofNat 64 (8*j) =
    a.b.fp os.profile + BitVec.ofNat 64 (56+8*j) from save_position a j]
  have fr : Registered.frame os.profile = 88 := by cases os <;> rfl
  have wk : workOffset os.profile = 16 := by cases os <;> rfl
  exact e.geometry.isSpilled (by omega) (by omega)

theorem Saved.keep (e : Loaded l a) {m u : Bytes} (h : Saved a m)
    (d : Keeps os.profile a.b m u) : Saved a u := by
  intro j hj
  exact (d _ (savedSpill e j hj)).trans (h j hj)

structure Core (a : Invocation os) (s : Cpu) : Prop where
  saved : Saved a (bytes s.mem)
  sp : s.regs.rsp = a.b.fp os.profile
  state : s.regs.r12 = a.b.state
  request : s.regs.rbp = a.b.request
  answer : s.regs.r13 = a.b.answer
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15

structure Cursor (a : Invocation os) (s : Cpu) (i n : Nat) : Prop extends Core a s where
  slot : s.regs.rbx = rangeAt a.b i
  left : wordAt (bytes s.mem) (a.b.fp os.profile + 8) = BitVec.ofNat 64 n

theorem counterSpill (e : Loaded l a) : Spilled os.profile a.b (a.b.fp os.profile + 8) :=
  e.geometry.isSpilled (off := 8) (by cases os <;> decide) (by cases os <;> decide)

theorem Cursor.advance (e : Loaded l a) (c : Cursor a s i n) {off : Nat}
    (h : Emitted a k v off s t) : Cursor a t i n := by
  refine ⟨⟨Saved.keep e c.saved h.keeps,h.sp,?_,?_,?_,h.ambient.trans c.ambient,?_,?_⟩,?_,?_⟩
  · exact (h.kept .r12 (by simp [Quic.HeapFree.X86_64.preserved])).trans c.state
  · exact (h.kept .rbp (by simp [Quic.HeapFree.X86_64.preserved])).trans c.request
  · exact (h.kept .r13 (by simp [Quic.HeapFree.X86_64.preserved])).trans c.answer
  · exact (h.kept .r14 (by simp [Quic.HeapFree.X86_64.preserved])).trans c.r14
  · exact (h.kept .r15 (by simp [Quic.HeapFree.X86_64.preserved])).trans c.r15
  · exact (h.kept .rbx (by simp [Quic.HeapFree.X86_64.preserved])).trans c.slot
  · exact (h.keeps _ (counterSpill e)).trans c.left

end Quic.AckFrame.X86_64
