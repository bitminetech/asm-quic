import Proofs.QuicTPReadARM64Range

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

def capLog (k : ReadKind) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (readOffset k + 8),4,[(.write,arg p b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 16),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 20),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 24),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 28),4,[(.write,arg p b 8,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 32),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 36),4,[]⟩]

theorem capScope (k : ReadKind) (e : Loaded l a) :
    Scoped os.profile a.b (capLog k os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (readOffset k + 8))
    (by rw [size os]; cases k <;> decide) (by decide) (singleAccess
      (x := (.write,arg os.profile a.b 32,8))
      (show writes os.profile a.b (arg os.profile a.b 32) 8 from g.argWrite (by decide)))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 12))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 16))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 20))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 24))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 28))
    (by rw [size os]; cases k <;> decide) (by decide) (singleAccess
      (x := (.write,arg os.profile a.b 8,8))
      (show writes os.profile a.b (arg os.profile a.b 8) 8 from g.argWrite (by decide)))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 32))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 36))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem cmpNE (x y : Address) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  have h : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
    have := x.isLt
    have := y.isLt
    omega
  change (!ConditionHolds .EQ _) = _
  rw [h]
  by_cases eq : x = y <;> simp [eq]

theorem cmpLS (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have lt := unsignedBelow x y
  have ne := cmpNE x y
  have hi : ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 =
      ((!ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2) &&
      ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2) := by
    simp [ConditionHolds]
  change (!ConditionHolds .HI _) = _
  rw [hi,lt,ne]
  have eq : x ≠ y ↔ x.toNat ≠ y.toNat := not_congr BitVec.toNat_inj.symm
  simp only [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.and_eq_false_iff,Bool.not_eq_false']
  omega

theorem selected (seg : Segment a.b m cur last wire) :
    (if ConditionHolds .LS (AddWithCarry64 (last-cur) (~~~8#64) true).2 then last-cur else 8) =
      count wire := by
  rw [seg.count_min,cmpLS]
  simp only [decide_eq_true_eq]
  rfl

end Quic.TPRead.ARM64
