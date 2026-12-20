import Proofs.QuicOnClientHelloPrepared
import Proofs.QuicTPWriteX86Byte
import Proofs.QuicOnClientHelloX86WordSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPWrite.Registered (ByteWrite)
open Quic.TPRead (Wire)
open Quic.TPWrite.X86_64 (byteRead)

theorem loadLow (m : Mem) (x : Address) (prev : Val) :
    (Value.trunc .b (Value.writeView .b prev (m.readSize .b x))).setWidth 8 = m.read x := by
  simp [Value.trunc,Value.writeView,Mem.readSize,Size.mask,BitVec.setWidth_and,Mem.readN]
  all_goals try change _ &&& (BitVec.allOnes 8) &&& (BitVec.allOnes 8) = _
  all_goals try rw [BitVec.and_allOnes,BitVec.and_allOnes]

theorem storeOctet {t : Cpu} {dst : Address} {x : UInt8}
    (f : Framed a s) (ok : Writable os.profile a.b dst)
    (store : t.mem = s.mem.write dst x.toBitVec) :
    Framed a t ∧ ByteWrite (bytes s.mem) (bytes t.mem) dst x := by
  constructor
  · apply f.extend
    rw [store]
    intro q hq
    rw [byteRead,if_neg (show q ≠ dst from fun eq => hq (eq.symm ▸ ok))]
  · rw [store]
    exact (Quic.TPWrite.X86_64.byteWrite _ _ _)

def prepareLog (k : Field) (p : Profile) (b : Buffers) (cur : Address) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (wordOffset k + 0),5,[(.write,slot p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 5),5,[(.write,slot p b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 10),2,[(.read,cur,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 12),4,[(.write,slot p b 0,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 16),3,[(.read,cur+1,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 19),4,[(.write,slot p b 1,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 23),9,[(.write,slot p b 8,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 32),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 37),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 42),5,[]⟩]

theorem prepareScope (k : Field) (e : Loaded l a) {cur : Address}
    (first : inside a.b.input cur 1) (second : inside a.b.input (cur+1) 1) :
    Scoped os.profile a.b (prepareLog k os.profile a.b cur) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (wordOffset k + 0))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 24,8))
      (show writes os.profile a.b (slot os.profile a.b 24) 8 from
        .inr (.inl (g.slotInside (i := 24) (n := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 5))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 32,8))
      (show writes os.profile a.b (slot os.profile a.b 32) 8 from
        .inr (.inl (g.slotInside (i := 32) (n := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 10))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cur,1))
      (show reads os.profile a.b cur 1 from
        .inr (.inl first)))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 12))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,1))
      (show writes os.profile a.b (slot os.profile a.b 0) 1 from
        .inr (.inl (g.slotInside (i := 0) (n := 1) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 16))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cur+1,1))
      (show reads os.profile a.b (cur+1) 1 from
        .inr (.inl second)))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 19))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 1,1))
      (show writes os.profile a.b (slot os.profile a.b 1) 1 from
        .inr (.inl (g.slotInside (i := 1) (n := 1) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 23))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 8,8))
      (show writes os.profile a.b (slot os.profile a.b 8) 8 from
        .inr (.inl (g.slotInside (i := 8) (n := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 32))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 37))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 42))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact .empty

end Quic.OnClientHello.X86_64
