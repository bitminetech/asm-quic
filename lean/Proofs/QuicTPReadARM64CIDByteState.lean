import Proofs.QuicTPReadARM64CIDByteSites
import Proofs.QuicTPReadCIDRounds
import Proofs.QuicTPWriteARM64Byte

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def cidByteLog (k : Identity) (p : Profile) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 0),4,[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 4),4,[(.write,relativeAddress (b.slot p) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 8),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 16),4,[]⟩]

theorem cidByteScope (k : Identity) (e : Loaded l a)
    (seg : Segment a.b m cur last wire) (small : wire.length ≤ 20) (hi : i < wire.length) :
    Scoped os.profile a.b (cidByteLog k os.profile a.b cur i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 0))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,relativeAddress cur i,1))
      (show reads os.profile a.b (relativeAddress cur i) 1 from seg.cidAccess hi))) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 4))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,relativeAddress (a.b.slot os.profile) i,1))
      (show writes os.profile a.b (relativeAddress (a.b.slot os.profile) i) 1 from g.cidAccess small hi))) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 8))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 12))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 16))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

def cidBytePC (k : Identity) (wire : Wire) (i : Nat) :=
  if i < wire.length then cidByteOffset k else cidByteOffset k + 20

structure CIDByteAt (a : Invocation os) (k : Identity)
    (origin s : Arm64.State) (cur : Address) (wire : Wire) (i : Nat) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.entry + BitVec.ofNat 64 (cidBytePC k wire i)
  sp : s.sp = a.b.fp os.profile
  src : reg s 21 = cur
  slot : reg s 0 = a.b.slot os.profile
  len : reg s 25 = BitVec.ofNat 64 wire.length
  index : reg s 9 = BitVec.ofNat 64 i
  kept : ∀ j : BitVec 5, j ≠ 9 → j ≠ 10 → s.regs.read j = origin.regs.read j
  ambient : s.vregs = origin.vregs
  filled : StagedID os.profile a.b (bytes origin.mem) (bytes s.mem) wire i

theorem fillCIDByte {origin : Arm64.State} (g : Geometry os.profile a.b) (f : Framed a s)
    (h : StagedID os.profile a.b (bytes origin.mem) (bytes s.mem) wire i)
    (hi : i < wire.length)
    (store : t.mem = s.mem.write8 (relativeAddress (a.b.slot os.profile) i) wire[i].toBitVec) :
    Framed a t ∧ StagedID os.profile a.b (bytes origin.mem) (bytes t.mem) wire (i+1) := by
  have ok := g.cidSlotByte h.limit hi
  constructor
  · apply f.extend
    rw [store]
    exact ⟨fun _ h => TlsAppend.ARM64.readUnchanged _ _ _ _ (fun eq => h (.inr (eq.symm ▸ ok))),
      fun _ => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,
      fun _ _ => TlsAppend.ARM64.readPermPreserved _ _ _ _ _⟩
  · rw [store]
    exact h.step g hi (Quic.TPWrite.ARM64.byteWrite _ _ _)

end Quic.TPRead.ARM64
