import Proofs.QuicNextRxKeysARM64Setup
namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS}


open Quic.ExpandLabel (collect collect_split collect_eq)
open Quic.DeriveKeys (pos)

theorem wordCopy (m n : Memory) (a b : Address) :
    collect (m.write64 b (n.read64 a)).read8 b 8 = collect n.read8 a 8 := by
  apply collect_eq
  intro i hi
  suffices (m.write64 b (n.read64 a)).read8 (atByte b i) = n.read8 (atByte a i) by rw [this]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [atByte,Memory.read8,Memory.write64,Memory.write8,Memory.read64] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;> change j < 8 at hj <;>
    simp only [BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and] <;>
    (repeat rw [BitVec.getLsbD_append]) <;>
    simp (disch := omega) only [if_pos,if_neg] <;> congr 1 <;> omega

def putPair (m : Memory) (a b : Address) :=
  (m.write64 b (m.read64 a)).write64 (b+8) (m.read64 (a+8))

theorem pairCopy (m : Memory) (a b : Address) :
    collect (putPair m a b).read8 b 16 = collect m.read8 a 16 := by
  rw [show 16 = 8+8 by decide,collect_split,collect_split m.read8]
  congr 1
  · refine Eq.trans ?_ (wordCopy m m a b)
    apply collect_eq
    intro i hi
    have same : (putPair m a b).cells (atByte b i) =
        (m.write64 b (m.read64 a)).cells (atByte b i) := by
      apply write64_outside
      intro j hj eq
      change offset b i = offset b 8 + BitVec.ofNat 64 j at eq
      rw [addOffset] at eq
      have := Quic.MessageHash.offsetInj (by omega) (by omega) eq
      omega
    simp only [Memory.read8,same]
  · exact wordCopy _ _ (a+8) (b+8)

theorem pairAway (m : Memory) (a b : Address) (fit : b.toNat+16 ≤ 2^64)
    (x : Address) (far : ¬within b 16 x) : (putPair m a b).cells x = m.cells x := by
  rw [putPair,write64_outside,write64_outside]
  · rintro i hi rfl
    exact far (Quic.HkdfExtract.inside fit (by omega : i < 16))
  · rintro i hi rfl
    apply far
    change within b 16 (offset b 8 + BitVec.ofNat 64 i)
    rw [addOffset]
    exact Quic.HkdfExtract.inside fit (by omega : 8+i < 16)

end Quic.NextRxKeys.ARM64
