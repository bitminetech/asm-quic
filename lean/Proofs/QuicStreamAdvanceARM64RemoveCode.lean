import Proofs.QuicStreamAdvanceARM64Support
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace R
export Quic.RangesRemove.ARM64 (OS HasImage LoadedEntry CallEntry callTrace count index capacity Traced)
end R

variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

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

theorem remove_text {m : Memory} {base : Address} (image : HasImage base m) :
    readsImage m.read8 (base + 76) [0xb1, 0x00, 0x00, 0x94, 0xf1, 0xff, 0xff, 0x17] := by
  have call := (image ⟨19, by decide⟩).2.2
  have ret := (image ⟨20, by decide⟩).2.2
  change m.read32 (base + 76) = 0x940000b1 at call
  change m.read32 (base + 80) = 0x17fffff1 at ret
  have read (off : Address) (w : BitVec 32) (h : m.read32 (base + off) = w) :=
    unlink_word (m.read8 (base + off + 0#64)) (m.read8 (base + off + 1#64))
      (m.read8 (base + off + 2#64)) (m.read8 (base + off + 3#64)) w h
  obtain ⟨c0,c1,c2,c3⟩ := read 76 _ call
  obtain ⟨u0,u1,u2,u3⟩ := read 80 _ ret
  intro i fit
  change i < 8 at fit
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · change m.read8 (base + 76 + 4) = _
    rw [show base + 76 + 4 = base + 80 + 0#64 by bv_omega]
    exact u0
  · change m.read8 (base + 76 + 5) = _
    rw [show base + 76 + 5 = base + 80 + 1#64 by bv_omega]
    exact u1
  · change m.read8 (base + 76 + 6) = _
    rw [show base + 76 + 6 = base + 80 + 2#64 by bv_omega]
    exact u2
  · change m.read8 (base + 76 + 7) = _
    rw [show base + 76 + 7 = base + 80 + 3#64 by bv_omega]
    exact u3

theorem remove_pos (e : Loaded l a) (srv : Services a d) :
    d.actualCall = l.actualEntry + 76 ∧
    d.actualEntry = (buffers a).rangesPC os.profile ∧
    Remove.returnPC d = l.actualEntry + 80 := by
  have base : l.actualEntry = (buffers a).entry := by change _ = a.caller.actualEntry;rw [e.caller]
  have target : removeLoad l d := e.caller ▸ srv.linked
  have pos := remove_positions e.incoming.1 target base
  rw [base]
  cases os <;> exact pos

theorem removeLink (e : Loaded l a) (srv : Services a d) (ctl : Control a s) :
    Remove.Linked os.profile d s.mem.read8 (listBlock (buffers a)
      (offsetWord (bytes a.initial.mem) (buffers a))) := by
  have base : l.actualEntry = (buffers a).entry := by change _ = a.caller.actualEntry;rw [e.caller]
  have target : removeLoad l d := e.caller ▸ srv.linked
  apply remove_link e.geometry (slot_fit a.input.queue.slot) e.incoming.1 target base
  have img := remove_text (ctl.image e)
  cases os <;> exact img

def removeOS : OS → R.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem remove_contains (e : Loaded l a) (srv : Services a d) {i : Nat}
    (bound : i < 84) :
    ((buffers a).removal os.profile).Contains (d.actualEntry + BitVec.ofNat 64 i) := by
  rw [(remove_pos e srv).2.1]
  exact address_inside _ e.geometry.removeValid (by cases os <;> exact bound)

theorem remove_outside (e : Loaded l a) (srv : Services a d) {i : Nat} (bound : i < 84) :
    ¬ allowed os (buffers a) (d.actualEntry + BitVec.ofNat 64 i) := by
  have mem := remove_contains e srv bound
  rintro (state | stack)
  · exact e.geometry.separateRemove _ List.mem_cons_self _ state mem
  · exact e.geometry.separateRemove ((buffers a).stackRead os.profile) (by simp) _
      (by rw [stackRead_arm,← stackWrite_arm];exact stack) mem

theorem remove_code (e : Loaded l a) (srv : Services a d) (ctl : Control a s) :
    R.HasImage d.actualEntry s.mem := by
  intro i
  obtain ⟨aligned, executable, fetched⟩ := srv.code i
  refine ⟨aligned,(ctl.memory.executable _ _).trans executable,?_⟩
  rw [← fetched, ctl.memory.read32]
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply remove_outside e srv
  have bound : i.val < 21 := i.isLt
  omega

end Quic.StreamAdvance.ARM64
