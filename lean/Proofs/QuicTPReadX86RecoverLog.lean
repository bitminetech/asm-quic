import Proofs.QuicTPReadX86RecoverSites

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

def recoverLog (k : ReadKind) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (readOffset k + 78),5,[(.read,cell p b 64,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 83),5,[(.read,cell p b 72,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 88),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 91),2,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 93),5,[(.read,cell p b 48,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 98),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 101),5,[(.read,cell p b 56,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 106),2,[]⟩]

theorem recoverScope (k : ReadKind) (e : Loaded l a) :
    Scoped os.profile a.b (recoverLog k os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (readOffset k + 78))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 64,8))
      (show reads os.profile a.b (cell os.profile a.b 64) 8 from
        .inr (.inr (g.frameRead (d := 64) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 83))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 72,8))
      (show reads os.profile a.b (cell os.profile a.b 72) 8 from
        .inr (.inr (g.frameRead (d := 72) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 88))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 91))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 93))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 48,8))
      (show reads os.profile a.b (cell os.profile a.b 48) 8 from
        .inr (.inr (g.frameRead (d := 48) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 98))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 101))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 56,8))
      (show reads os.profile a.b (cell os.profile a.b 56) 8 from
        .inr (.inr (g.frameRead (d := 56) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 106))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact .empty

end Quic.TPRead.X86_64
