import Proofs.QuicDetectLossX86Clear
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

structure AckState (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry off
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  ptr : s.regs.r12 = spacePtr a
  view : View (buffers a) (arena a s) (clearView a)
  number : s.mem.readSize .q (slot (buffers a) 16) = largest a
  value : s.regs.rax = largest a

variable {m : Mem}

theorem Spills.stackPut (h : Spills p s m) (g : Geometry os.profile p) (i : Nat)
    (fit : i+8 ≤ 120) (v : Address) : Spills p s (m.writeSize .q (slot p i) v) := by
  have keep (j : Nat) (hj : 120 ≤ j ∧ j+8 ≤ 176) :
      (m.writeSize .q (slot p i) v).readSize .q (slot p j) = m.readSize .q (slot p j) :=
    stack_keep g m j i (by omega) (by omega) (by omega) v
  exact ⟨(keep 160 (by decide)).trans h.savedrbx,
    (keep 152 (by decide)).trans h.savedrbp,
    (keep 144 (by decide)).trans h.savedr12,
    (keep 136 (by decide)).trans h.savedr13,
    (keep 128 (by decide)).trans h.savedr14,
    (keep 120 (by decide)).trans h.savedr15,
    (keep 168 (by decide)).trans h.link⟩

theorem scratch_written (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 120) (v : Address) :
    (m.writeSize .q (slot p i) v).readSize .q (slot p i) = v :=
  stack_written g m i (by omega) v

theorem scratch_keep (g : Geometry os.profile p) (m : Mem) (i j : Nat)
    (wr : i+8 ≤ 120) (rd : j+8 ≤ 120) (apart : i+8 ≤ j ∨ j+8 ≤ i) (v : Address) :
    (m.writeSize .q (slot p i) v).readSize .q (slot p j) = m.readSize .q (slot p j) :=
  stack_keep g m j i (by omega) (by omega) (by omega) v

theorem scratch_frame (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 120) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (m.writeSize .q (slot p i) v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in g.write_valid (stack_room g i 8 (by omega) (by decide)) hi


def readTrace (p : Buffers) (ptr : Address) : List Event :=
  [⟨addr p.entry 81,5,[(.read,ptr+16,8)]⟩,⟨addr p.entry 86,5,[(.write,frame p+16,8)]⟩]

theorem ack_read (e : Loaded l a) (targets : Targets (buffers a)) (h : Reset a s) :
    ∃ t, Steps (buffers a).entry (readTrace (buffers a) (spacePtr a)) s t ∧ AckState a t 91 := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r12+16)}, rip := addr p.entry 86}
  let t : Cpu := {u with mem := s.mem.writeSize .q (u.regs.rsp+16) u.regs.rax, rip := addr p.entry 91}
  have path :=
    scalarStep (s := s) 81 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 81 ≠ 708) h))
      (scalarStep (s := u) 86 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 86 ≠ 708) h)) (.stop t))
  have num : u.regs.rax = largest a := by
    change s.mem.readSize .q (s.regs.r12+16) = _
    rw [h.ptr,prior_word h.view e (ack_field a)]
    exact cleared_number _ _ _
  have sp : u.regs.rsp = frame p := h.sp
  have mem : t.mem = s.mem.writeSize .q (slot p 16) (largest a) := by
    change s.mem.writeSize .q (u.regs.rsp+16) u.regs.rax = _
    rw [sp,num];rfl
  have stack := scratch_frame e.geometry s.mem 16 (by decide) (largest a)
  have saved := h.saved.stackPut e.geometry 16 (by decide) (largest a)
  have read := scratch_written e.geometry s.mem 16 (by decide) (largest a)
  rw [← mem] at stack saved read
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,
    rfl,h.base,h.index,h.connPtr,h.ptr,keep.trans h.view,read,num⟩
  simpa only [readTrace,observe,h.ptr,sp] using path

end Quic.DetectLoss.Machine.X86_64
