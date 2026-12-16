import Proofs.QuicDetectLossX86Store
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def conn (a : Invocation os) := connWord (bytes a.initial.mem) (buffers a)
def space (a : Invocation os) := spaceWord (bytes a.initial.mem) (buffers a)
def connection (a : Invocation os) := ptrConn (bytes a.initial.mem) (buffers a)

structure Located (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry 27
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  view : View (buffers a) (arena a s) (arena a a.initial)

def locateTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 14,3,[]⟩,⟨addr p.entry 17,3,[(.read,p.request,8)]⟩,
   ⟨addr p.entry 20,3,[]⟩,⟨addr p.entry 23,4,[(.read,p.request+8,8)]⟩]

theorem locate_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  let u := scalar p.entry s 14
  let v := scalar p.entry u 17
  let w := scalar p.entry v 20
  let t := scalar p.entry w 23
  have c : Control a s := ⟨h.running,h.sp,h.fixed,h.spills,h.writes.weaken fun _ => Or.inr⟩
  have image := c.image e
  have code := canonical_code e
  have r : u.regs.rsi = p.request := h.arg
  have r' : w.regs.rsi = p.request := h.arg
  have path := scalarStep (s := s) 14 (by decide) image h.pc h.running code
    targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
    (scalarStep (s := u) 17 (by decide) image rfl h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
      (scalarStep (s := v) 20 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
        (scalarStep (s := w) 23 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction) (.stop t))))
  have cw : s.mem.readSize .q s.regs.rsi = conn a := by
    rw [h.arg]
    simpa [conn,connWord] using input_read e.geometry h.writes 0 (by decide)
  have rw8 : s.mem.readSize .q (s.regs.rsi + 8) = space a := by
    rw [h.arg]; exact input_read e.geometry h.writes 8 (by decide)
  refine ⟨t,by simpa only [locateTrace,observe,r,r'] using path,
    ⟨h.running,h.sp,h.fixed,h.spills,c.writes⟩,rfl,h.state,rw8,?_,h.view e⟩
  · change s.mem.readSize .q s.regs.rsi + s.regs.rdi = _
    rw [h.state,cw,BitVec.add_comm]; rfl

end Quic.DetectLoss.Machine.X86_64
