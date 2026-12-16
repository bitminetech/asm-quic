import Proofs.QuicStreamAckedARM64Cut
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def replaceTrace (p : Buffers) (q : Nat) : List Event :=
  [⟨p.entry + 152,4,[]⟩,
   ⟨p.entry + 156,4,[]⟩,
   ⟨p.entry + 160,4,[]⟩,
   ⟨p.entry + 164,4,[(.write,ptr p q + 200,1)]⟩,
   ⟨p.entry + 168,4,[]⟩,
   ⟨p.entry + 172,4,[]⟩]

theorem replaceSafe (g : Geometry os.profile p) {q : Nat} (fit : q+352 ≤ p.extent) :
    ∀ ev ∈ replaceTrace p q, allowed os.profile p ev := by
  intro ev mem
  simp only [replaceTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 152 (by decide); simp
  · apply siteBound g 156 (by decide); simp
  · apply siteBound g 160 (by decide); simp
  · apply siteBound g 164 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 200 1 (by decide) (by decide))
  · apply siteBound g 168 (by decide); simp
  · apply siteBound g 172 (by decide); simp

private theorem take_last (e : Loaded l a) {r last : Interval}
    (h : Checkpoint a s r 152) (low : reg s 9 = last.start) (high : reg s 10 = last.stop) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry+152,4,[]⟩,
        ⟨(buffers a).entry+156,4,[]⟩,⟨(buffers a).entry+160,4,[]⟩] s t ∧
      Checkpoint a t last 164 ∧ reg t 9 = 5 ∧ arena a t = arena a s := by
  let p := buffers a
  have pc : s.pc = p.entry + 152 := h.pc
  let s38 := scalar s 38
  have pc38 : s38.pc = p.entry + 156 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  let s39 := scalar s38 39
  have pc39 : s39.pc = p.entry + 160 := by
    change s38.pc + 4 = _
    rw [pc38,BitVec.add_assoc]; rfl
  let s40 := scalar s39 40
  have pc40 : s40.pc = p.entry + 164 := by
    change s39.pc + 4 = _
    rw [pc39,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨38,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := s38) ⟨39,by decide⟩ (h.image e) h.running pc38 trivial
    (scalarStep (s := s39) ⟨40,by decide⟩ (h.image e) h.running pc39 trivial (.stop s40)))
  refine ⟨s40,path,⟨⟨⟨h.running,h.sp,⟨h.fixed.1,?_⟩,h.saved,h.writes⟩,
    h.state,h.ptr,low,high⟩,pc40,h.packet⟩,rfl,rfl⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  have n9 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
  rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
  change (((s.regs.write 21 (reg s 9)).write 22 (reg s 10)).write 9 5).read j = _
  simp [RegFile.read,RegFile.write,n9,n21,n22]

theorem replace_run (e : Loaded l a) {r last : Interval}
    (h : Checkpoint a s r 152) (low : reg s 9 = last.start)
    (high : reg s 10 = last.stop) :
    ∃ t, Steps (buffers a).entry (replaceTrace (buffers a) (input a).stream) s t ∧
      AddArgs a t 176 last ∧ arena a t = truncate (arena a s) (input a).stream := by
  let p := buffers a
  obtain ⟨s40,first,h,count,same⟩ := take_last (last := last) e h low high
  obtain ⟨w,out⟩ := cut_spec e s40.mem
  have pc40 : s40.pc = p.entry + 164 := h.pc
  let s41 := scalar s40 41
  have pc41 : s41.pc = p.entry + 168 := by
    change s40.pc + 4 = _
    rw [pc40,BitVec.add_assoc]; rfl
  let s42 := scalar s41 42
  have pc42 : s42.pc = p.entry + 172 := by
    change s41.pc + 4 = _
    rw [pc41,BitVec.add_assoc]; rfl
  let s43 := scalar s42 43
  have pc43 : s43.pc = p.entry + 176 := by
    change s42.pc + 4 = _
    rw [pc42,BitVec.add_assoc]; rfl
  have ptr : reg s40 20 = streamPtr a := h.ptr
  have grant : Grant s40 41 := by
    change s40.mem.canWrite (reg s40 20 + 200) 1 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (Or.inl (stream_scope e 200 1 (by decide) (by decide)))
  have mem : s43.mem = cut a s40.mem := by
    change s40.mem.write8 (reg s40 20 + 200) ((reg s40 9).setWidth 8) = _
    rw [ptr,count];rfl
  have c : Control a s43 := by
    refine ⟨h.running,h.sp,⟨h.fixed.1,?_⟩,?_,?_⟩
    · intro j hi n19 n20 n21 n22 n23 n24 n29 n30
      have n0 : j ≠ 0#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
      have n1 : j ≠ 1#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
      have n9 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
      rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
      change ((s40.regs.write 0 (reg s40 20 + 200)).write 1 (s40.sp + 64)).read j = _
      simp [RegFile.read,RegFile.write,n0,n1,n9,n21,n22]
    · rw [mem]; exact h.saved.stateWrite e.geometry w
    · rw [mem]; exact h.writes.trans (w.weaken fun _ => Or.inl)
  have path := first.append (scalarStep (s := s40) ⟨41,by decide⟩ (h.image e) h.running pc40 grant
    (scalarStep (s := s41) ⟨42,by decide⟩ (c.image e) h.running pc41 trivial
    (scalarStep (s := s42) ⟨43,by decide⟩ (c.image e) h.running pc42 trivial (.stop s43))))
  refine ⟨s43,?_,⟨⟨c,h.state,h.ptr,h.start,h.stop⟩,pc43,?_,?_,?_⟩,?_⟩
  · simpa only [replaceTrace,observe,ptr] using path
  · change reg s40 20 + 200 = _
    rw [h.ptr]
  · change s40.sp + 64 = _
    rw [h.sp]
  · rw [mem]; exact h.packet.stateWrite e.geometry w
  · rw [← same];unfold arena; rw [mem]; exact out

end Quic.StreamAcked.ARM64
