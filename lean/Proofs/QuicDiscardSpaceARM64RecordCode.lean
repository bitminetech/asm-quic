import Expected.QuicDiscardSpaceARM64RecordEnv
import Proofs.QuicDiscardSpaceARM64RecordFacts
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}

theorem record_stack_eq (p : Buffers) (d : Children l) :
    DropSpaceRecords.ARM64.stack (recordBuffers p d) = (recordBuffers p d).stack os.profile := by
  cases os <;> rfl

theorem RecordEnv.protect (z : RecordEnv a d) {r : Region}
    (hr : r ∈ [DropSpaceRecords.ARM64.caller (recordBuffers (buffers a) d),
      DropSpaceRecords.ARM64.lookupText (recordBuffers (buffers a) d),
      DropSpaceRecords.ARM64.spaceText (recordBuffers (buffers a) d),
      DropSpaceRecords.ARM64.tidyText (recordBuffers (buffers a) d)])
    (i : Nat) (hi : i < r.size) :
    ¬ mutable os.profile (buffers a) (r.base + BitVec.ofNat 64 i) := by
  obtain ⟨valid,st,stack,_⟩ := z.areas r hr
  have here := offset_in valid (show HeapFree.Registered.inside r r.base r.size from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  rintro (hit|hit)
  · exact st _ here hit
  exact stack _ here (stack_in hit)


theorem RecordsStart.permits (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d) :
    DropSpaceRecords.ARM64.Permits (recordBuffers (buffers a) d) s.mem := by
  let b := recordBuffers (buffers a) d
  have fit (v : Address) (hv : DropSpaceRecords.Registered.Fits (DropSpaceRecords.ARM64.stack b) v 8) :
      inside ((buffers a).stackWrite os.profile) v 8 := by
    rw [record_stack_eq] at hv
    have st := (record_stack e.geometry d).2.1
    exact ⟨Nat.le_trans st.1 hv.1,Nat.le_trans hv.2 st.2⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨al,ex,word⟩ := z.body i
    refine ⟨al,(h.writes.executable _ _).trans ex,?_⟩
    refine (h.writes.read32 _ ?_).trans word
    intro j hj
    unfold DropSpaceRecords.ARM64.addr
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have hi : i.val < 63 := i.isLt
    exact z.protect (r := DropSpaceRecords.ARM64.caller b)
      (List.mem_cons_self) _ (show 4*i.val+j < 252 by omega)
  · intro i
    obtain ⟨al,ex,word⟩ := z.record i
    refine ⟨al,(h.writes.executable _ _).trans ex,?_⟩
    refine (h.writes.read32 _ ?_).trans word
    intro j hj

    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have hi : i.val < 12 := i.isLt
    exact z.protect (r := DropSpaceRecords.ARM64.lookupText b)
      (List.mem_cons_of_mem _ (List.mem_cons_self)) _ (show 4*i.val+j < 48 by omega)
  · intro i
    obtain ⟨al,ex,word⟩ := z.space i
    refine ⟨al,(h.writes.executable _ _).trans ex,?_⟩
    refine (h.writes.read32 _ ?_).trans word
    intro j hj

    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have hi : i.val < 7 := i.isLt
    exact z.protect (r := DropSpaceRecords.ARM64.spaceText b)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) _ (show 4*i.val+j < 28 by omega)
  · intro i
    obtain ⟨al,ex,word⟩ := z.tidy i
    refine ⟨al,(h.writes.executable _ _).trans ex,?_⟩
    refine (h.writes.read32 _ ?_).trans word
    intro j hj

    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have hi : i.val < 18 := i.isLt
    exact z.protect (r := DropSpaceRecords.ARM64.tidyText b)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) _ (show 4*i.val+j < 72 by omega)

  · exact fun v hv => h.writes.readable _ _ (e.readable v _ (.inl hv))
  · exact fun v hv => h.writes.readable _ _ (e.readable v _ (.inr (.inl hv)))
  · exact fun v hv => h.writes.readable _ _ (e.readable v _ (.inr (.inr (e.geometry.stack_read (fit v hv)))))
  · exact fun v hv => (h.writes.writeable _ _).trans (e.writable v _ (.inl hv))
  · exact fun v hv => (h.writes.writeable _ _).trans (e.writable v _ (.inr (fit v hv)))

end Quic.DiscardSpace.Machine.ARM64
