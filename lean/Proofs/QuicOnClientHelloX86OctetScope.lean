import Proofs.QuicOnClientHelloX86OctetSites
namespace Quic.OnClientHello.X86_64.Octet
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


def prepareLog (k : ByteField) (p : Profile) (b : Buffers) (cur : Address) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (wordOffset k + 0),5,[(.write,slot p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 5),2,[(.read,cur,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 7),4,[(.write,slot p b 0,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 11),9,[(.write,slot p b 8,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 20),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 25),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (wordOffset k + 30),5,[]⟩]

theorem prepareScope (k : ByteField) (e : Loaded l a) {cur : Address}
    (first : inside a.b.input cur 1) :
    Scoped os.profile a.b (prepareLog k os.profile a.b cur) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (wordOffset k + 0))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 24,8))
      (show writes os.profile a.b (slot os.profile a.b 24) 8 from
        .inr (.inl (g.slotInside (i := 24) (n := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 5))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cur,1))
      (show reads os.profile a.b cur 1 from
        .inr (.inl first)))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 7))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 0,1))
      (show writes os.profile a.b (slot os.profile a.b 0) 1 from
        .inr (.inl (g.slotInside (i := 0) (n := 1) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 11))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.write,slot os.profile a.b 8,8))
      (show writes os.profile a.b (slot os.profile a.b 8) 8 from
        .inr (.inl (g.slotInside (i := 8) (n := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 20))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 25))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (wordOffset k + 30))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact .empty

end Quic.OnClientHello.X86_64.Octet
