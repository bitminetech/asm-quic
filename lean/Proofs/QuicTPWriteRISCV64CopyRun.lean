import Proofs.QuicTPWriteRISCV64CopyScope

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {off : Nat}

def copyLog (b : Buffers) (k : Fin 8) (ptr : Address) (off n : Nat) :=
  [⟨address b.entry (moveBase k),fetchWidth (address b.entry (moveBase k)) (moveBase k),[]⟩] ++
    walkLog ptr b k off 0 n

theorem copyLength (b : Buffers) (k : Fin 8) (ptr : Address) (off n : Nat) :
    (copyLog b k ptr off n).length = 1 + 6 * n := by
  simp only [copyLog,List.length_append,List.length_cons,List.length_nil,walkLength]

theorem copyScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes .linuxRV a.b (bytes a s) ptr xs)
    (fit : off + xs.length ≤ 88) :
    Scoped .linuxRV a.b (copyLog a.b k ptr off xs.length) := by
  have tail := walkScope e k wire (i := 0) (n := xs.length) (by omega) fit
  have bound := moveBound k
  have span : (a.b.code .linuxRV).size = 464 := rfl
  have width : 0 < fetchWidth (address a.b.entry (moveBase k)) (moveBase k) ∧
      fetchWidth (address a.b.entry (moveBase k)) (moveBase k) ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  exact Scoped.cons (e.geometry.observed (d := moveBase k) (by rw [span];omega) width.1 noAccess) tail

theorem copyBytes (e : Loaded l a) (wire : FromBytes .linuxRV a.b (bytes a s) ptr xs)
    (fit : off + xs.length ≤ 88) (pc : At (a := a) l s (moveBase k))
    (dst : HasWord s 10 (dest a.b off)) (src : HasWord s 11 ptr)
    (count : HasWord s 12 (BitVec.ofNat 64 xs.length)) (sp : HasWord s 2 (a.b.fp .linuxRV)) :
    ∃ t, Runs a (copyLog a.b k ptr off xs.length) s t ∧ Copied l a k ptr xs off s t := by
  have cut := one_branch e pc (lhs := 12) (rhs := 0) (moveSite0 k).1 .eq 18 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) count rfl (moveEnc0 k) (moveTo0 k _) (moveEven0 k)
  have small : BitVec.ofNat 64 xs.length = 0 ↔ 0 = xs.length := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ % _ = 0 ↔ _
    omega
  have w : instructionWidth (moveBase k) = 2 := (moveSite0 k).2
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,small,w] at cut
  have first : ∃ u, Runs a [⟨address a.b.entry (moveBase k),
      fetchWidth (address a.b.entry (moveBase k)) (moveBase k),[]⟩] s u ∧
      Moving l a k ptr xs off s u 0 := by
    have obs := atMove0 k l.actualEntry s
    rw [Nat.add_zero] at obs
    rw [obs] at cut
    rw [e.located.entry]
    have sr : HasWord s 11 (source ptr 0) := by simpa [source] using src
    by_cases zero : 0 = xs.length
    · simp only [if_pos zero] at cut
      refine ⟨_,cut.1,?_,Copying.start wire fit,dst.jump,sr.jump,count.jump,sp.jump,(Steady.refl s).jump⟩
      rw [if_pos zero]
      exact cut.2
    · simp only [if_neg zero] at cut
      refine ⟨_,cut.1,?_,Copying.start wire fit,dst.skip,sr.skip,count.skip,sp.skip,(Steady.refl s).skip⟩
      rw [if_neg zero]
      exact cut.2
  obtain ⟨u,r,h⟩ := first
  obtain ⟨t,run,d⟩ := walk e xs.length h (by omega)
  exact ⟨t,r.append run,d⟩

end Quic.TPWrite.RISCV64
