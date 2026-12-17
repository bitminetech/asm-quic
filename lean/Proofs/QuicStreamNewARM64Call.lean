import Proofs.QuicStreamNewARM64Stage
import Proofs.QuicStreamNewSpill

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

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
  change n < 260 at hn
  let i := n / 4
  have hi : i < words.length := by change n/4 < 65; omega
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

theorem lookup_code (e : Loaded load a) (f : Framed a s) :
    LookupCode os.profile (buffers a) load a.calls s.mem.read8
      (fun v n => s.mem.canExec v n = true)
      (frameBase (buffers a)) (inputCell (buffers a)) (outputCell (buffers a)) := by
  refine ⟨e.geometry,e.link,e.incoming.1,congrArg (·.actualEntry) e.caller,
    wrapper_bytes e f,?_,by cases os <;> rfl,by cases os <;> rfl,(outputCell_fit e).read⟩
  exact fun v n h => (MemoryFrame.executable f _ _).trans (e.executable v n h)

theorem cells_apart (e : Loaded load a) :
    (Region.mk (outputCell (buffers a)) 8).Disjoint ⟨inputCell (buffers a),8⟩ := by
  have valid := (outputCell_fit e).fit
  have lo := e.geometry.stackNonWrapping
  rw [(sizes os (buffers a)).stack] at lo
  intro v x y
  unfold Region.Contains at x y
  dsimp only at x y
  have high : (inputCell (buffers a)).toNat + 8 = (outputCell (buffers a)).toNat := by
    unfold inputCell outputCell frameBase
    bv_omega
  omega

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 68 + (-44436) = (buffers a).allocEntry := by
  have h := call_target e e.link.alloc (-44368) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem conn_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 112 + (-44640) = (buffers a).connEntry := by
  have h := call_target e e.link.conn (-44528) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem index_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 216 + (-44632) = (buffers a).indexEntry := by
  have h := call_target e e.link.index (-44416) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h

variable {m : Bytes}
variable {d n : Nat}

theorem Control.stored (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64)
    (store : bytes t.mem = written (bytes s.mem) (ptr (buffers a) d) (BitVec.ofNat 64 n)) :
    View (buffers a) (bytes t.mem) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
  have result : Updated (buffers a) (bytes s.mem) (bytes t.mem) ((Write.mk d 8 n).apply m) :=
    store.symm ▸ c.view.modify e.geometry fit bound
  exact ⟨result.view,c.spill.keep (fun i hi => result.word e.geometry ((save_cell e i hi).read))⟩

end Quic.StreamNew.ARM64
