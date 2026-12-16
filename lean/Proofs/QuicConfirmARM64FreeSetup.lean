import Proofs.QuicConfirmARM64FreeReturn

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

set_option maxHeartbeats 560000

structure Dropped (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s 72
  connPtr : reg s 19 = connection a
  savedBase : reg s 27 = (buffers a).state

theorem Submitted.resumed (h : Submitted a s) {z : DiscardPlacement d}
    {log : DiscardSpace.Machine.ARM64.History}
    (eff : DiscardEffect a z a.input.toLoan s log t) : Dropped a t := by
  obtain ⟨i,y,heap,ready,done⟩ := eff.trace
  have r := done.abi
  refine ⟨eff.back,eff.pc,?_,?_⟩
  · exact (r.regs 19 (by decide)).trans h.connPtr
  · exact (r.regs 27 (by decide)).trans h.savedBase

def tlsValue (a : Invocation os) (s : State) := RangesAdd.readWord (arena a s) (index a+2032)

theorem tlsField (a : Invocation os) : Field (buffers a) (connection a+2032) (index a+2032) :=
  Input.connField (mem := bytes a.initial.mem) (p := buffers a) a.input 2032 (by decide) (by decide)

theorem freeValue (e : Loaded l a) (s : State) :
    freePayload a s = (getLocal (buffers a) s.mem 0).toNat := by
  let p := buffers a
  have slotEq : p.freeArg os.profile = localWord p 0 := by cases os <;> rfl
  unfold freePayload
  rw [show (buffers a).freeArg os.profile = _ from slotEq]
  have valid : (localWord p 0).toNat + 8 ≤ 2^64 := by rw [← slotEq];exact e.geometry.free_valid
  exact Quic.HeapAlloc.ARM64.le64 s.mem _ valid

def freeTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨p.entry+72,4,[(.read,connection a + 2032,8)]⟩,⟨p.entry+76,4,[(.write,frame p + 96,8)]⟩,
   ⟨p.entry+80,4,[]⟩,⟨p.entry+84,4,[]⟩,callEvent p .tls]

theorem free_run (e : Loaded l a) (h : Dropped a s) :
    ∃ t, Steps (buffers a).entry (freeTrace a) s t ∧ FreeStart a t ∧
      View (buffers a) (arena a t) (arena a s) ∧
      freePayload a t = DropSpaceRecords.readWord (arena a s) (index a+2032) := by
  let p := buffers a
  have image := h.image e
  have eq := prior_word (s := s) (orig := arena a s) (fun _ _ => rfl) e (tlsField a)
  let u1 := scalar s 18
  have pcu1 : u1.pc = p.entry + 76 := by
    change s.pc + 4 = _
    have before : s.pc = p.entry + 72 := h.pc
    rw [before,BitVec.add_assoc]; rfl
  let u2 := scalar u1 19
  have pcu2 : u2.pc = p.entry + 80 := by
    change u1.pc + 4 = _
    have before : u1.pc = p.entry + 76 := pcu1
    rw [before,BitVec.add_assoc]; rfl
  let u3 := scalar u2 20
  have pcu3 : u3.pc = p.entry + 84 := by
    change u2.pc + 4 = _
    have before : u2.pc = p.entry + 80 := pcu2
    rw [before,BitVec.add_assoc]; rfl
  let t := scalar u3 21
  have pct : t.pc = p.entry + 88 := by
    change u3.pc + 4 = _
    have before : u3.pc = p.entry + 84 := pcu3
    rw [before,BitVec.add_assoc]; rfl
  have gr : Grant s 18 := by
    change s.mem.canRead (reg s 19+2032) 8 = true
    rw [h.connPtr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl ((tlsField a).area e.geometry)))
  have gw : Grant u1 19 := by
    have align := e.geometry.frame_align (initial_align e)
    rw [frame_base] at align
    change s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
    refine ⟨spAligned_of_mod s (h.sp.symm ▸ align),?_⟩
    rw [h.sp,h.writes.writeable]
    exact e.writable _ _ (.inr (stack_room e.geometry 96 8 (by decide) (by decide)))
  have mem : t.mem = putLocal p s.mem 0 (tlsValue a s) := by
    change s.mem.write64 (s.sp + 96) (s.mem.read64 (reg s 19 + 2032)) = _
    rw [h.connPtr,eq,h.sp];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 0 (s.mem.read64 (reg s 19+2032))).write 1 (s.sp+96)).write 0 (reg s 27)).read j = _
    have n0 : j ≠ 0#5 := by bv_omega
    have n1 : j ≠ 1#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n0,n1]
  obtain ⟨ctrl,v,word⟩ := Control.localStore e h.toControl (m := arena a s) (fun _ _ => rfl)
    0 (by decide) (tlsValue a s) mem h.running h.sp fixed
  have path := scalarStep (s := s) ⟨18,by decide⟩ image h.running h.pc gr
    (scalarStep (s := u1) ⟨19,by decide⟩ image h.running pcu1 gw
    (scalarStep (s := u2) ⟨20,by decide⟩ (ctrl.image e) h.running pcu2 trivial
    (scalarStep (s := u3) ⟨21,by decide⟩ (ctrl.image e) h.running pcu3 trivial
    (.stop t))))
  obtain ⟨go,arrived,view⟩ := launch_site e ctrl .tls pct
  refine ⟨launch p .tls t,?_,⟨arrived,h.connPtr,h.savedBase,?_⟩,View.trans view v,?_⟩
  · have sp : u1.sp = frame p := h.sp
    simpa only [freeTrace,observe,h.connPtr,sp] using path.append go
  · change s.sp + 96 = _
    rw [h.sp];cases os <;> rfl
  · rw [freeValue e]
    exact (congrArg BitVec.toNat word).trans (StreamAdvance.wordNat _ _)

end Quic.Confirm.Machine.ARM64
