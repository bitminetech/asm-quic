import Proofs.QuicRecordGoneX86Store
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


def conn (a : Invocation os) := connWord (bytes a.initial.mem) (buffers a)
def record (a : Invocation os) := recordWord (bytes a.initial.mem) (buffers a)
def acked (a : Invocation os) := ackWord (bytes a.initial.mem) (buffers a)
def connection (a : Invocation os) := ptrConn (bytes a.initial.mem) (buffers a)
def recordPtr (a : Invocation os) := ptrRecord (bytes a.initial.mem) (buffers a)
def input (a : Invocation os) := requestBytes (bytes a.initial.mem) (buffers a)
def req (a : Invocation os) := request (input a)
def packed (a : Invocation os) := RangesAdd.readWord (arena a a.initial) ((req a).record+16)

theorem record_ptr (a : Invocation os) :
    recordPtr a + 16 = (buffers a).state + BitVec.ofNat 64 ((req a).record+16) :=
  (a.input.recordField 16 (by decide) (by decide)).pos

structure Located (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry 34
  base : s.regs.r15 = (buffers a).state
  recPtr : s.regs.rbp = (recordPtr a)
  connPtr : s.regs.rbx = (connection a)
  ack : s.regs.r12 = (acked a)
  view : View (buffers a) (arena a s) (arena a a.initial)

def locateTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 14,3,[]⟩,⟨addr p.entry 17,3,[(.read,p.request,8)]⟩,
   ⟨addr p.entry 20,4,[(.read,p.request+8,8)]⟩,⟨addr p.entry 24,4,[(.read,p.request+16,8)]⟩,
   ⟨addr p.entry 28,3,[]⟩,⟨addr p.entry 31,3,[]⟩]

theorem locate_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  let u := scalar p.entry s 14
  let v := scalar p.entry u 17
  let w := scalar p.entry v 20
  let y := scalar p.entry w 24
  let z := scalar p.entry y 28
  let t := scalar p.entry z 31
  have c : Control a s := ⟨h.running,h.sp,h.fixed,h.spills,h.writes.weaken fun _ => Or.inr⟩
  have image := c.image e
  have code := canonical_code e
  have r : u.regs.rsi = p.request := h.arg
  have r' : v.regs.rsi = p.request := h.arg
  have r'' : w.regs.rsi = p.request := h.arg
  have path := scalarStep (s := s) 14 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (by intro h; contradiction)
    (scalarStep (s := u) 17 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := v) 20 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
        (scalarStep (s := w) 24 (by decide) image rfl h.running code
          targets.space targets.ack targets.loss (by intro h; contradiction)
          (scalarStep (s := y) 28 (by decide) image rfl h.running code
            targets.space targets.ack targets.loss (by intro h; contradiction)
            (scalarStep (s := z) 31 (by decide) image rfl h.running code
              targets.space targets.ack targets.loss (by intro h; contradiction) (.stop t))))))
  have cw : s.mem.readSize .q s.regs.rsi = conn a := by
    rw [h.arg]
    simpa [conn,connWord] using input_read e.geometry h.writes 0 (by decide)
  have rw8 : s.mem.readSize .q (s.regs.rsi + 8) = record a := by
    rw [h.arg]; exact input_read e.geometry h.writes 8 (by decide)
  have aw : s.mem.readSize .q (s.regs.rsi + 16) = acked a := by
    rw [h.arg]; exact input_read e.geometry h.writes 16 (by decide)
  refine ⟨t,by simpa only [locateTrace,observe,r,r',r''] using path,
    ⟨h.running,h.sp,h.fixed,h.spills,c.writes⟩,rfl,h.state,?_,?_,aw,h.view e⟩
  · change s.mem.readSize .q (s.regs.rsi + 8) + s.regs.rdi = _
    rw [h.state,rw8,BitVec.add_comm]; rfl
  · change s.mem.readSize .q s.regs.rsi + s.regs.rdi = _
    rw [h.state,cw,BitVec.add_comm]; rfl

end Quic.RecordGone.X86_64