import Proofs.QuicOnClientHelloPrepared
import Proofs.QuicTPWriteARM64Byte
import Proofs.QuicOnClientHelloARM64WordSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPWrite.Registered (ByteWrite)
open Quic.TPRead (Wire)
theorem storeOctet {t : Arm64.State} {dst : Address} {x : UInt8}
    (f : Framed a s) (ok : Writable os.profile a.b dst)
    (store : t.mem = s.mem.write8 dst x.toBitVec) :
    Framed a t ∧ ByteWrite (bytes s.mem) (bytes t.mem) dst x := by
  constructor
  · apply f.extend
    rw [store]
    exact ⟨fun _ h => TlsAppend.ARM64.readUnchanged _ _ _ _ (fun eq => h (eq.symm ▸ ok)),
      fun _ => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,
      fun _ _ => TlsAppend.ARM64.readPermPreserved _ _ _ _ _⟩
  · rw [store]
    exact (Quic.TPWrite.ARM64.byteWrite _ _ _)

def prepareLog (k : Field) (p : Profile) (b : Buffers) (cur : Address) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (wordOffset k + 0),4,[(.write,slot p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 4),4,[(.read,cur,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 8),4,[(.write,slot p b 0,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 12),4,[(.read,cur+1,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 16),4,[(.write,slot p b 1,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 20),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 24),4,[(.write,slot p b 8,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 28),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 32),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 36),4,[]⟩]

theorem prepareScope (k : Field) (e : Loaded l a) {cur : Address}
    (first : inside a.b.input cur 1) (second : inside a.b.input (cur+1) 1) :
    Scoped os.profile a.b (prepareLog k os.profile a.b cur) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (wordOffset k + 0))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 24,8))
      (show writes os.profile a.b (slot os.profile a.b 24) 8 from
        .inr (.inl (g.slotInside (i := 24) (n := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 4))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cur,1))
      (show reads os.profile a.b cur 1 from
        .inr (.inl first)))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 8))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,1))
      (show writes os.profile a.b (slot os.profile a.b 0) 1 from
        .inr (.inl (g.slotInside (i := 0) (n := 1) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 12))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cur+1,1))
      (show reads os.profile a.b (cur+1) 1 from
        .inr (.inl second)))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 16))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 1,1))
      (show writes os.profile a.b (slot os.profile a.b 1) 1 from
        .inr (.inl (g.slotInside (i := 1) (n := 1) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 20))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 24))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 8,8))
      (show writes os.profile a.b (slot os.profile a.b 8) 8 from
        .inr (.inl (g.slotInside (i := 8) (n := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 28))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 32))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 36))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact .empty

end Quic.OnClientHello.ARM64
