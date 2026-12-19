import Proofs.QuicTPWriteRISCV64Select

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
variable {j : Fin 4} {c : CopyMaterial}

theorem afterWord (base : Address) (j : Fin 4) :
    wordPC base j 7 = bytePC base j 0 := by
  have eq : ∀ i : Fin 4, wordOffset i 7 = byteOffset i 0 := by decide +kernel
  rw [wordPC,bytePC,eq]

def selectedBytes (a : Invocation) (j : Fin 4) (c : CopyMaterial) (s : RAMMachine) :=
  copyWordDone s (a.b.child .integer) j c

theorem CopyStart.afterWords (h : CopyStart a j c s) (e : Loaded l a) (z : Environment a)
    (area : CopyArea a c) :
    let u := selectedBytes a j c s
    ByteProgress a j (copyByteData c) (keepSource a c) u 0 u ∧ Holds a c u := by
  obtain ⟨words,bytes,live⟩ := h.ready e z
  by_cases al : copyMask c.pointers = 0
  · let v := copyWordData c
    let g := selected a j c s
    let base := a.b.child .integer
    let head := wordLoopState g base j v v.chunks.length
    have last : WordProgress a j v (keepSource a c) g v.chunks.length head :=
      (words al).advance (area.wordLoan e live al) e z _ (Nat.le_refl _)
    have size : v.chunks.length = copyWords c := by simp [v,copyWordData]
    have eq : selectedBytes a j c s = wordExit head base j := by
      unfold selectedBytes copyWordDone
      dsimp only
      rw [if_pos al]
      unfold head
      rw [size]
      rfl
    dsimp only
    rw [eq]
    refine ⟨⟨((last.frame.next _).next _).pc _,?_,?_,?_,?_,fun _ _ => rfl⟩,
      area.agree e live (t := wordExit head base j) last.agree⟩
    · exact (read_put _ _ _).trans (congrArg some (afterWord base j))
    · have d := last.dst
      rw [size] at d
      simp (disch := decide) only [wordExit,wordBefore,read_put_other,copyByteData,addrZero]
      exact d
    · have d := last.src
      rw [size] at d
      simp (disch := decide) only [wordExit,wordBefore,read_put_other,copyByteData,addrZero]
      exact d
    · have d := last.count
      simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add] at d
      simp (disch := decide) only [wordExit,wordBefore,read_put_other,copyByteData,Nat.sub_zero,List.length_drop]
      exact d
  · have eq : selectedBytes a j c s = selected a j c s := by
      unfold selectedBytes copyWordDone
      dsimp only
      rw [if_neg al]
      rfl
    dsimp only
    rw [eq]
    exact ⟨bytes al,live⟩

theorem CopyStart.entry (h : CopyStart a j c s) (e : Loaded l a) (z : Environment a)
    (area : CopyArea a c) : CopyEntry s (a.b.child .integer) j c := by
  obtain ⟨start,kept⟩ := h.afterWords e z area
  obtain ⟨words,_,live⟩ := h.ready e z
  exact ⟨h.selector e z,fun al => (words al).entry (area.wordLoan e live al) e z,
    start.entry (area.byteLoan e kept) e z,area.contiguous e⟩

theorem CopyStart.finish (h : CopyStart a j c s) (e : Loaded l a) (z : Environment a)
    (area : CopyArea a c) : PlatformFrame a (copyDone s (a.b.child .integer) j c) := by
  obtain ⟨start,kept⟩ := h.afterWords e z area
  have done := start.advance (area.byteLoan e kept) e z _ (Nat.le_refl _)
  exact ((done.frame.next _).next _).pc _

end Quic.TPWrite.RISCV64
