import Proofs.QuicFrameAckX86ByteSites
import Proofs.QuicFrameAckRounds
import Proofs.QuicTPWriteX86Byte

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {xs ys : Slots} {k : ReadKind} {cur last : Address} {wire : Wire} {i : Nat}

def byteLog (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (byteOffset k + 0),4,[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 4),5,[(.write,relativeAddress (b.slot p) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 9),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 12),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 15),2,[]⟩]

theorem byteScope (k : ReadKind) (e : Loaded l a)
    (seg : Segment a.b m cur last wire) (hi : i < (window k wire).length) :
    Scoped os.profile a.b (byteLog k os.profile a.b cur i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (byteOffset k + 0))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,relativeAddress cur i,1))
      (show reads os.profile a.b (relativeAddress cur i) 1 from seg.byteAccess hi))) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 4))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,relativeAddress (a.b.slot os.profile) i,1))
      (show writes os.profile a.b (relativeAddress (a.b.slot os.profile) i) 1 from g.byteAccess hi))) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 9))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 12))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 15))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

def bytePC (k : ReadKind) (wire : Wire) (i : Nat) :=
  if i < (window k wire).length then byteOffset k else byteOffset k + 17

structure ByteAt (a : Invocation os) (k : ReadKind)
    (m : Bytes) (xs ys : Slots) (origin s : Cpu) (cur : Address) (wire : Wire) (i : Nat) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + BitVec.ofNat 64 (bytePC k wire i)
  sp : s.regs.rsp = a.b.fp os.profile
  src : s.regs.rdi = cur
  len : s.regs.r8 = BitVec.ofNat 64 (window k wire).length
  index : s.regs.r9 = BitVec.ofNat 64 i
  kept : ∀ j : GPR, j ≠ .rax → j ≠ .r9 → s.regs.get j = origin.regs.get j
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient origin
  filled : Filled os.profile a.b m (bytes s.mem) xs ys k wire i

theorem fillByte (g : Geometry os.profile a.b) (f : Framed a s)
    (h : Filled os.profile a.b m (bytes s.mem) xs ys k wire i)
    (hi : i < (window k wire).length)
    (store : t.mem = s.mem.write (relativeAddress (a.b.slot os.profile) i) (window k wire)[i].toBitVec) :
    Framed a t ∧ Filled os.profile a.b m (bytes t.mem) xs ys k wire (i+1) := by
  have ok := g.slotByte hi
  constructor
  · apply f.extend
    rw [store]
    intro q hq
    rw [byteRead,if_neg (show q ≠ relativeAddress (a.b.slot os.profile) i from fun eq => hq (eq.symm ▸ ok))]
  · rw [store]
    exact h.step g hi (Quic.TPWrite.X86_64.byteWrite _ _ _)

end Quic.FrameAck.X86_64
