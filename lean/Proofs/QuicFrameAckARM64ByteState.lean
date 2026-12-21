import Proofs.QuicFrameAckARM64ByteSites
import Proofs.QuicFrameAckRounds
import Proofs.QuicTPWriteARM64Byte

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {xs ys : Slots} {k : ReadKind} {cur last : Address} {wire : Wire} {i : Nat}

def byteLog (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (byteOffset k + 0),4,[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 4),4,[(.write,relativeAddress (b.slot p) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 8),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 16),4,[]⟩]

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
  refine Scoped.cons (g.observed (d := (byteOffset k + 8))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 12))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (byteOffset k + 16))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

def bytePC (k : ReadKind) (wire : Wire) (i : Nat) :=
  if i < (window k wire).length then byteOffset k else byteOffset k + 20

structure ByteAt (a : Invocation os) (k : ReadKind)
    (m : Bytes) (xs ys : Slots) (origin s : Arm64.State) (cur : Address) (wire : Wire) (i : Nat) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + BitVec.ofNat 64 (bytePC k wire i)
  sp : s.sp = a.b.fp os.profile
  src : reg s 0 = cur
  slot : reg s 4 = a.b.slot os.profile
  len : reg s 3 = BitVec.ofNat 64 (window k wire).length
  index : reg s 5 = BitVec.ofNat 64 i
  kept : ∀ j : BitVec 5, j ≠ 5 → j ≠ 6 → s.regs.read j = origin.regs.read j
  ambient : s.vregs = origin.vregs
  filled : Filled os.profile a.b m (bytes s.mem) xs ys k wire i

theorem fillByte (g : Geometry os.profile a.b) (f : Framed a s)
    (h : Filled os.profile a.b m (bytes s.mem) xs ys k wire i)
    (hi : i < (window k wire).length)
    (store : t.mem = s.mem.write8 (relativeAddress (a.b.slot os.profile) i) (window k wire)[i].toBitVec) :
    Framed a t ∧ Filled os.profile a.b m (bytes t.mem) xs ys k wire (i+1) := by
  have ok := g.slotByte hi
  constructor
  · apply f.extend
    rw [store]
    exact ⟨fun _ h => TlsAppend.ARM64.readUnchanged _ _ _ _ (fun eq => h (eq.symm ▸ ok)),
      fun _ => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,
      fun _ _ => TlsAppend.ARM64.readPermPreserved _ _ _ _ _⟩
  · rw [store]
    exact h.step g hi (Quic.TPWrite.ARM64.byteWrite _ _ _)

end Quic.FrameAck.ARM64
