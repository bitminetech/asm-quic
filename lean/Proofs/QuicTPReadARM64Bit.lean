import Proofs.QuicTPReadARM64DuplicateSites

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

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint}

def duplicateLog (b : Buffers) : List Event :=
  [⟨b.entry+364,4,[]⟩,
   ⟨b.entry+368,4,[]⟩,
   ⟨b.entry+372,4,[]⟩,
   ⟨b.entry+376,4,[]⟩]

theorem duplicateScope (e : Loaded l a) : Scoped os.profile a.b (duplicateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 372)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem shiftedBit (s : Arm64.State) (known : id.val ≤ 16)
    (one : reg s 9 = 1) (key : reg s 24 = BitVec.ofNat 64 id.val) :
    reg (duplicateOp1 s) 9 = bit id.val := by
  change reg s 9 <<< ((reg s 24).toNat % 64) = _
  rw [one,key,number_nat,Nat.mod_eq_of_lt (by omega : id.val < 64)]
  rfl

theorem duplicateFlag (id : Varint) (known : id.val ≤ 16) (q : Pending) (s : Arm64.State)
    (seen : reg s 23 = mask q.seen) (key : reg s 9 = bit id.val) :
    ConditionHolds .NE (duplicateOp2 s).pstate = decide (id.val ∈ q.seen) := by
  change (!(reg s 23 &&& reg s 9 == 0)) = _
  rw [seen,key]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq,
    test_mask _ _ known]
  simp

end Quic.TPRead.ARM64
