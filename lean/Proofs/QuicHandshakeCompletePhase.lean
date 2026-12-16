import Proofs.QuicHandshakeCompleteFields
import Proofs.QuicHandshakeCompleteReference
import Proofs.QuicDiscardSpaceWord

namespace Quic.HandshakeComplete.Registered

open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree (allocatedBlock_spec block_bounds payloadOffset)
open Quic.DropSpaceRecords (readWord writeWord readWritten readWord_writeWord_outside)
open Quic.DiscardSpace.Registered (word_bytes)
set_option maxHeartbeats 600000
variable {m : Bytes} {c n : Nat}

def tlsOffset (m : Bytes) (c : Nat) := readWord m (c+2032)
def flagsWord (m : Bytes) (c : Nat) := RangesAdd.readWord m (c+72)
def roleWord (m : Bytes) (c : Nat) := RangesAdd.readWord m (c+16)
def staged (m : Bytes) (c : Nat) := writeWord m (tlsOffset m c) 9
def announced (m : Bytes) (c : Nat) := writeWord (staged m c) (c+72) (readWord m (c+72) ||| 18)
def pending (m : Bytes) (c : Nat) := writeWord (announced m c) (c+8) 2

theorem word_value (m : Bytes) (d : Nat) :
    (RangesAdd.readWord m d).toNat = readWord m d := StreamAdvance.wordNat m d

theorem is_server : server m c ↔ roleWord m c ≠ 0 := by
  unfold roleWord server
  rw [← word_value]
  apply not_congr
  constructor
  · intro h;apply BitVec.eq_of_toNat_eq;exact h
  · intro h;rw [h];rfl

theorem tls_field {mem : Bytes} {p : Buffers} (a : Input mem p) :
    let s := stateBytes mem p
    let c := connIndex mem p
    Field p (p.state + RangesAdd.readWord s (c+2032)) (tlsOffset s c) := by
  obtain ⟨b,pick,_⟩ := a.tls
  obtain ⟨member,_,atBlock⟩ := allocatedBlock_spec pick
  obtain ⟨aligned,fit⟩ := block_bounds a.heap member
  have start := a.heap.startAligned
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold tlsOffset
    rw [← word_value,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  all_goals
    change tlsOffset (stateBytes mem p) (connIndex mem p) = a.heap.start + b.offset + 16 at atBlock
    omega

theorem staged_word (a : Handshake m n c) (d : Nat) (fit : d+8 ≤ 2520) :
    RangesAdd.readWord (staged m c) (c+d) = RangesAdd.readWord m (c+d) := by
  have after := tls_after_table a
  apply BitVec.eq_of_toNat_eq
  rw [word_value,word_value]
  exact readWord_writeWord_outside _ _ _ _ (.inl (by unfold tlsOffset; omega))

theorem pending_role (a : Handshake m n c) :
    RangesAdd.readWord (pending m c) (c+16) = roleWord m c := by
  apply BitVec.eq_of_toNat_eq
  unfold pending announced roleWord
  rw [word_value,readWord_writeWord_outside _ _ _ _ (.inr (by omega)),
    readWord_writeWord_outside _ _ _ _ (.inl (by omega)),← word_value,staged_word a _ (by decide)]

theorem done_flags (m : Bytes) (c : Nat) :
    (flagsWord m c ||| 18).toNat = readWord m (c+72) ||| 18 := by
  unfold flagsWord
  rw [BitVec.toNat_or,word_value];rfl

theorem pending_flags (m : Bytes) (c : Nat) :
    RangesAdd.readWord (pending m c) (c+72) = flagsWord m c ||| 18 := by
  apply BitVec.eq_of_toNat_eq
  unfold pending announced
  rw [word_value,readWord_writeWord_outside _ _ _ _ (.inr (by omega)),
    readWritten _ _ _ (by rw [← done_flags];exact BitVec.isLt _),done_flags]

theorem pending_client (client : ¬ server m c) : pending m c = activate m c := by
  simp only [activate,if_neg client];rfl

theorem pending_server (srv : server m c) :
    StreamLost.writeWord (pending m c) (c+72) ((flagsWord m c ||| 18) ||| 72) = activate m c := by
  rw [word_bytes,BitVec.toNat_or,done_flags]
  simp only [activate,if_pos srv]
  funext j
  unfold pending announced staged tlsOffset writeWord
  by_cases hit : c+72 ≤ j ∧ j < c+72+8
  · simp only [dif_pos hit,dif_neg (by omega : ¬ (c+8 ≤ j ∧ j < c+8+8))];rfl
  · simp only [dif_neg hit]

end Quic.HandshakeComplete.Registered
