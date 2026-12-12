import Proofs.QuicHeapAllocRegion

namespace Quic.HeapAlloc.Registered
open Quic.Baseline

theorem payload_byte (mem : Bytes) (p : Buffers) {j : Nat} (bound : j < 8) :
    outputBytes mem p (p.payload.toNat + j) =
      (EthLib.Base.ByteOrder.toLE 8 (expected mem p).payload).getD j 0 := by
  unfold outputBytes
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

theorem output_frame (mem : Bytes) (p : Buffers) {a : Nat}
    (framed : ¬ changed p (expected mem p) a) : outputBytes mem p a = mem a := by
  have out : ¬ (p.payload.toNat ≤ a ∧ a < p.payload.toNat + 8) :=
    fun h => framed (Or.inl h)
  unfold outputBytes
  rw [if_neg out]
  split
  · rename_i loc
    have untouched : ∀ w ∈ (expected mem p).writes,
        a - p.state.toNat < w.offset ∨ w.offset + w.width ≤ a - p.state.toNat := by
      intro w has
      apply Classical.byContradiction
      intro hit
      exact framed (Or.inr ⟨w, has, by omega, by omega⟩)
    have bytes := writes_frame (expected mem p).writes (stateBytes mem p) (a - p.state.toNat) untouched
    unfold Result.after stateBytes at *
    rwa [Nat.add_sub_of_le loc.1] at bytes
  · rfl

theorem no_room_bytes {mem : Bytes} {p : Buffers} {text stackBytes : Nat}
    (l : Leases p text stackBytes) (h : Heap (stateBytes mem p) p.extent)
    (empty : (expected mem p).payload = 0) {a : Nat}
    (low : p.state.toNat ≤ a) (high : a < p.state.toNat + p.extent) :
    outputBytes mem p a = mem a := by
  have apart : ¬ (p.payload.toNat ≤ a ∧ a < p.payload.toNat + 8) := by
    intro bytes
    have top : a < 2^64 := by have valid := l.valid p.payloadRegion (by simp); exact Nat.lt_of_lt_of_le bytes.2 valid
    let x := BitVec.ofNat 64 a
    have repr : x.toNat = a := by exact Nat.mod_eq_of_lt top
    exact l.stateApart p.payloadRegion (by simp) x
      (by change p.state.toNat ≤ x.toNat ∧ x.toNat < p.state.toNat + p.extent; rw [repr]; exact ⟨low, high⟩)
      (by change p.payload.toNat ≤ x.toNat ∧ x.toNat < p.payload.toNat + 8; rw [repr]; exact bytes)
  have writes : (expected mem p).writes = [] := zero_means_no_writes h empty
  apply output_frame
  unfold changed
  rw [writes]
  exact fun h => h.elim apart (by simp)

def relocate (p : Buffers) (w : Write) : Write :=
  { w with offset := p.state.toNat + w.offset }

theorem relocate_apply (mem : Bytes) (p : Buffers) (w : Write) :
    stateBytes ((relocate p w).apply mem) p = w.apply (stateBytes mem p) := by
  funext a
  dsimp only [stateBytes, Write.apply, relocate]
  by_cases loc : w.offset ≤ a ∧ a < w.offset + w.width
  · rw [if_pos loc, if_pos (by omega), show p.state.toNat + a - (p.state.toNat + w.offset) = a - w.offset by omega]
  · rw [if_neg loc, if_neg (by omega)]

theorem relocate_writes (mem : Bytes) (p : Buffers) (ws : List Write) :
    stateBytes ((ws.map (relocate p)).foldl (fun m w => w.apply m) mem) p =
      ws.foldl (fun m w => w.apply m) (stateBytes mem p) := by
  induction ws generalizing mem with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih, relocate_apply]

set_option maxHeartbeats 1000000 in
theorem relocated_output {p : Buffers} {mem : Bytes}
    (h : Heap (stateBytes mem p) p.extent) :
    let r := expected mem p
    ({ offset := p.payload.toNat, width := 8, value := r.payload } : Write).apply
      ((r.writes.map (relocate p)).foldl (fun m w => w.apply m) mem) = outputBytes mem p := by
  dsimp only
  let r := expected mem p
  let m := (r.writes.map (relocate p)).foldl (fun m w => w.apply m) mem
  funext a
  dsimp only [Write.apply, outputBytes]
  by_cases out : p.payload.toNat ≤ a ∧ a < p.payload.toNat + 8
  · simp only [if_pos out]
  · simp only [if_neg out]
    split
    · rename_i loc
      have agree := congrFun (relocate_writes mem p r.writes) (a - p.state.toNat)
      change m (p.state.toNat + (a - p.state.toNat)) = r.after (stateBytes mem p) (a - p.state.toNat) at agree
      rw [Nat.add_sub_of_le loc.1] at agree
      exact agree
    · rename_i loc
      apply writes_frame
      intro w hw
      obtain ⟨w, member, rfl⟩ := List.mem_map.mp hw
      have fits := result_writes_fit h _ member
      change a < p.state.toNat + w.offset ∨ (p.state.toNat + w.offset) + w.width ≤ a
      omega

theorem read_preserved_below (mem : Bytes) (ws : List Write) (pos width : Nat)
    (above : ∀ w ∈ ws, pos + width ≤ w.offset) :
    readLE (ws.foldl (fun m w => w.apply m) mem) pos width = readLE mem pos width := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro j bound
  simp only [Vector.getElem_ofFn]
  exact writes_frame ws mem (pos + j) (fun w listed => Or.inl (by have h := above w listed; omega))

end Quic.HeapAlloc.Registered
