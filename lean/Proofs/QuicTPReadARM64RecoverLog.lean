import Proofs.QuicTPReadARM64RecoverSites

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

def recoverLog (k : ReadKind) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (readOffset k + 76),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 80),4,[(.read,cell p b 112,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 84),4,[(.read,cell p b 128,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 88),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 92),4,[]⟩]

theorem recoverScope (k : ReadKind) (e : Loaded l a) :
    Scoped os.profile a.b (recoverLog k os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (readOffset k + 76))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 80))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 112,16))
      (show reads os.profile a.b (cell os.profile a.b 112) 16 from
        .inr (.inr (g.frameRead (d := 112) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 84))
    (by rw [size os];cases k <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 128,8))
      (show reads os.profile a.b (cell os.profile a.b 128) 8 from
        .inr (.inr (g.frameRead (d := 128) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 88))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 92))
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact .empty

end Quic.TPRead.ARM64
