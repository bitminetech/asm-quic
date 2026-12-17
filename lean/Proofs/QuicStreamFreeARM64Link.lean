import Proofs.QuicStreamFreeARM64HeapPath
import Proofs.QuicStreamFreeRelease
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

private theorem unlink_word (a b c d : BitVec 8) (w : BitVec 32)
    (h : d ++ c ++ b ++ a = w) :
    a = w.extractLsb' 0 8 ∧ b = w.extractLsb' 8 8 ∧
    c = w.extractLsb' 16 8 ∧ d = w.extractLsb' 24 8 := by
  subst w
  refine ⟨BitVec.extractLsb'_append_eq_right.symm, ?_, ?_, ?_⟩
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8)]
    exact BitVec.extractLsb'_append_eq_right.symm
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16),
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16 - 8)]
    exact BitVec.extractLsb'_append_eq_right.symm
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24),
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24 - 8)]
    exact BitVec.extractLsb'_append_eq_left.symm

private theorem split_image :
    ∀ i ∈ List.range words.length, ∀ j ∈ List.range 4,
      words[i]!.extractLsb' (8*j) 8 = armImage[4*i+j]!.toBitVec := by decide +kernel

theorem wrapper_bytes (e : Loaded load a) (f : Framed a s) :
    readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
  have img : fetchImage os.profile = armImage := by cases os <;> rfl
  rw [img]
  intro n hn
  change n < 296 at hn
  let i := n / 4
  have hi : i < words.length := by change n/4 < 74; omega
  let v := (buffers a).entry + BitVec.ofNat 64 (4*i)
  have w : s.mem.read32 v = words[i] := (Framed.image e f ⟨i,hi⟩).2.2
  have bytes := unlink_word (s.mem.read8 (v + 0#64)) (s.mem.read8 (v + 1#64))
    (s.mem.read8 (v + 2#64)) (s.mem.read8 (v + 3#64)) _ w
  let j := n%4
  have hj : j < 4 := Nat.mod_lt _ (by decide)
  have eq : 4*i+j = n := Nat.div_add_mod n 4
  have matchByte := split_image i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  rw [eq] at matchByte
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show n < armImage.length from hn),Option.getD_some] at matchByte
  have addr : (buffers a).entry + BitVec.ofNat 64 n = v + BitVec.ofNat 64 j := by
    unfold v
    rw [BitVec.add_assoc,← BitVec.ofNat_add,eq]
  rw [addr]
  have piece (k : Nat) (hk : k < 4) :
      s.mem.read8 (v + BitVec.ofNat 64 k) = words[i].extractLsb' (8*k) 8 := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact bytes.1
    · exact bytes.2.1
    · exact bytes.2.2.1
    · exact bytes.2.2.2
  exact (piece j hj).trans matchByte

theorem stackMod (e : Loaded load a) : (buffers a).sp.toNat % 8 = 0 := by
  have h : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
  omega

theorem return_address (e : Loaded load a) (rx : Bool) :
    (heapArgs (buffers a) rx).continuation =
      Quic.HeapFree.Registered.returnPC (a.calls.release rx) := by
  have eq := e.link.releasePC e.incoming.1 rx
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [← entry] at eq
  rw [Quic.HeapFree.Registered.returnPC,eq]
  cases os <;> cases rx <;> simp only [heapArgs,BitVec.add_assoc] <;> rfl

end Quic.StreamFree.ARM64
