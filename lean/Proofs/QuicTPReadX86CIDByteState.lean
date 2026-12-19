import Proofs.QuicTPReadX86CIDByteSites
import Proofs.QuicTPReadCIDRounds
import Proofs.QuicTPWriteX86Byte

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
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
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def cidByteLog (k : Identity) (p : Profile) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 0),4,[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 4),4,[(.write,relativeAddress (b.slot p) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 8),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 11),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (cidByteOffset k + 14),2,[]⟩]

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
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 11))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (cidByteOffset k + 14))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

def cidBytePC (k : Identity) (wire : Wire) (i : Nat) :=
  if i < wire.length then cidByteOffset k else cidByteOffset k + 16

structure CIDByteAt (a : Invocation os) (k : Identity)
    (origin s : Cpu) (cur : Address) (wire : Wire) (i : Nat) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.entry + BitVec.ofNat 64 (cidBytePC k wire i)
  sp : s.regs.rsp = a.b.fp os.profile
  src : s.regs.r12 = cur
  slot : s.regs.rdi = a.b.slot os.profile
  len : s.regs.r8 = BitVec.ofNat 64 wire.length
  index : s.regs.r9 = BitVec.ofNat 64 i
  kept : ∀ j : GPR, j ≠ .rax → j ≠ .r9 → s.regs.get j = origin.regs.get j
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient origin
  filled : StagedID os.profile a.b (bytes origin.mem) (bytes s.mem) wire i

theorem fillCIDByte {origin : Cpu} (g : Geometry os.profile a.b) (f : Framed a s)
    (h : StagedID os.profile a.b (bytes origin.mem) (bytes s.mem) wire i)
    (hi : i < wire.length)
    (store : t.mem = s.mem.write (relativeAddress (a.b.slot os.profile) i) wire[i].toBitVec) :
    Framed a t ∧ StagedID os.profile a.b (bytes origin.mem) (bytes t.mem) wire (i+1) := by
  have ok := g.cidSlotByte h.limit hi
  constructor
  · apply f.extend
    rw [store]
    intro q hq
    rw [byteRead,if_neg (show q ≠ relativeAddress (a.b.slot os.profile) i from fun eq => hq (.inr (eq.symm ▸ ok)))]
  · rw [store]
    exact h.step g hi (Quic.TPWrite.X86_64.byteWrite _ _ _)

end Quic.TPRead.X86_64
