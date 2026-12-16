import Proofs.QuicRecordGoneAccounting
import Proofs.QuicRecordGoneX86Locate
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


structure Ledger (a : Invocation os) (s : Cpu) (off : Nat) (m : Bytes) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry off
  base : s.regs.r15 = (buffers a).state
  recPtr : s.regs.rbp = (recordPtr a)
  connPtr : s.regs.rbx = (connection a)
  ack : s.regs.r12 = (acked a)
  detail : s.regs.r13 = packed a
  view : View (buffers a) (arena a s) m

theorem infoField (a : Invocation os) : Field (buffers a) (recordPtr a + 16) ((req a).record+16) :=
  a.input.recordField 16 (by decide) (by decide)

def maskWord (a : Invocation os) := packed a &&& 0xfffffffffeffffff#64

def clearTrace (p : Buffers) (recPtr : Address) : List Event :=
  [⟨addr p.entry 34,4,[(.read,recPtr+16,8)]⟩,⟨addr p.entry 38,3,[]⟩,
   ⟨addr p.entry 41,6,[]⟩,⟨addr p.entry 47,4,[(.write,recPtr+16,8)]⟩]

theorem clear_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (clearTrace (buffers a) (recordPtr a)) s t ∧
      Ledger a t 51 (cleared (arena a a.initial) (req a)) := by
  let p := buffers a
  let u := scalar p.entry s 34
  let v := scalar p.entry u 38
  let w := scalar p.entry v 41
  let t := scalar p.entry w 47
  have image := h.image e
  have code := canonical_code e
  have f := infoField a
  have r : w.regs.rbp = recordPtr a := h.recPtr
  have path := scalarStep (s := s) 34 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (by intro h; contradiction)
    (scalarStep (s := u) 38 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := v) 41 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
        (scalarStep (s := w) 47 (by decide) image rfl h.running code
          targets.space targets.ack targets.loss (by intro h; contradiction) (.stop t))))
  have val : s.mem.readSize .q (s.regs.rbp + 16) = packed a := by
    rw [h.recPtr]
    exact prior_word h.view e f
  have mem : t.mem = s.mem.writeSize .q (recordPtr a + 16) (maskWord a) := by
    change s.mem.writeSize .q (s.regs.rbp + 16)
      (s.mem.readSize .q (s.regs.rbp + 16) &&& (-16777217#64)) = _
    rw [val,h.recPtr]; rfl
  have done := h.toControl.store e h.view f _ mem h.running h.sp h.fixed
  exact ⟨t,by simpa only [clearTrace,observe,h.recPtr,r] using path,
    done.1,rfl,h.base,h.recPtr,h.connPtr,h.ack,val,done.2⟩

end Quic.RecordGone.X86_64