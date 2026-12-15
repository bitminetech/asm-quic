import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Unlink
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
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

structure CallReady {os : OS} (a : Invocation os) (ready : State) (off : Nat) : Prop where
  pc : ready.pc = a.callee.actualEntry
  control : Control a ready
  arg0 : reg ready 0 = (buffers a).state
  arg1 : reg ready 1 = nestedOffset (buffers a)
  lr : reg ready 30 = (buffers a).entry + 160
  word : (ready.mem.read64 (reg ready 1)).toNat = off

def loanTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 148,4,[(.write,frame p + 32,8)]⟩,
   ⟨pcAt p 152,4,[]⟩,
   ⟨pcAt p 156,4,[]⟩]

theorem loanTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ loanTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [loanTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 148 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 32 8 (by decide) (by decide))
  · apply siteBound g 152 (by decide)
    simp
  · apply siteBound g 156 (by decide)
    simp

theorem heapLoan (e : Loaded l a) (ctl : Control a s) (pc : Located a s 148)
    (view : View (buffers a) (arena a s) m) {off : Nat} (held : Held a s off)
    (small : off < 2^64) :
    ∃ t, Segment a d (loanTrace (buffers a) (streamKey a)) s t ∧
      CallReady a t off ∧ View (buffers a) (arena a t) m := by
  let p := buffers a
  have safe := loanTraceSafe e.geometry (tableFit a)
  have g := e.geometry
  let u := scalar s 37
  let w := scalar u 38
  let t := scalar w 39
  have ent : p.entry = l.actualEntry := by change a.caller.actualEntry = _;rw [e.caller]
  have grant : Grant s 37 := by
    change s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true
    rw [ctl.sp,ctl.memory.writeable]
    refine ⟨spAligned_of_mod _ (ctl.sp.symm ▸ frame_mod g e.stackAligned),e.writable _ _ (Or.inr ?_)⟩
    rw [stackWrite_arm,← stackRead_arm];exact stack_inside g (off := 32) (by decide) (by decide)
  have mem : u.mem = s.mem.write64 (frame p + BitVec.ofNat 64 32) (BitVec.ofNat 64 off) := by
    change s.mem.write64 (s.sp+32) (reg s 10) = _
    rw [ctl.sp,held.offset];rfl
  have stack : MemoryFrame (p.stackRead os.profile).Contains s.mem u.mem := by
    rw [mem];exact stack_store g _ 32 (by decide) _
  have cu : Control a u := by
    refine ⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,ctl.regs,?_,?_⟩
    · apply ctl.memory.trans
      apply stack.weaken
      intro q h
      apply Or.inr
      rw [stackWrite_arm,← stackRead_arm];exact h
    · rw [mem];exact ctl.saved.stackWrite g 32 (by decide) _
  have cw : Control a w := cu.put 1 (by decide) (u.sp + 32)
  have pu : u.pc = pcAt p 152 := nextPC (show s.pc = pcAt p 148 from pc)
  have pw : w.pc = pcAt p 156 := nextPC pu
  have path : Steps p.entry p.heapEntry (loanTrace p (streamKey a)) s t := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨37,by decide⟩ (ctl.image e) ctl.live pc grant
      (scalarStep (s := u) ⟨38,by decide⟩ (cu.image e) cu.live pu trivial
        (scalarStep (s := w) ⟨39,by decide⟩ (cw.image e) cw.live pw trivial (.stop t)))
    simpa only [observe,loanTrace,ctl.sp] using exec
  have ct : Control a t := by
    refine cw.keep rfl rfl rfl rfl ?_ rfl
    intro j _ _ n30
    change (w.regs.write 30 (w.pc+4)).read j = _
    simp [RegFile.read,RegFile.write,n30]
  refine ⟨t,Segment.straight path safe,⟨?_,ct,held.state,?_,?_,?_⟩,?_⟩
  · change w.pc - 48156 = _
    rw [show w.pc = p.entry + 156 from pw,ent,(actual_release e).2.1,BitVec.sub_eq_add_neg]
  · change u.sp + 32 = _
    rw [cu.sp];rfl
  · exact nextPC pw
  · change (u.mem.read64 (u.sp + 32)).toNat = _
    rw [mem,cu.sp]
    have eq := stack_written g s.mem 32 (by decide) (BitVec.ofNat 64 off)
    exact (congrArg BitVec.toNat eq).trans (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small])
  · exact View.trans (stack.state g.stateValid (fun q hit bad =>
      g.stateApart _ List.mem_cons_self q hit bad)) view

end Quic.StreamAdvance.ARM64
