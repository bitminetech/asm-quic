import Proofs.QuicConfirmX86DiscardEffect
import Proofs.QuicConfirmPhase

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

def conn (a : Invocation os) := connWord (bytes a.initial.mem) (buffers a)
def connection (a : Invocation os) := ptrConn (bytes a.initial.mem) (buffers a)
def index (a : Invocation os) := connIndex (bytes a.initial.mem) (buffers a)

structure Located (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s 15
  base : s.regs.rdi = (buffers a).state
  connPtr : s.regs.rbx = connection a
  request : s.regs.rsi = (buffers a).request
  savedBase : s.regs.rbp = (buffers a).state
  view : View (buffers a) (arena a s) (arena a a.initial)

def locateTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 6,3,[]⟩,⟨addr p.entry 9,3,[(.read,p.request,8)]⟩,⟨addr p.entry 12,3,[]⟩]

theorem locate_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  let u := scalar p.entry s 6
  let v := scalar p.entry u 9
  let t := scalar p.entry v 12
  have c : Control a s := ⟨h.running,h.sp,h.fixed,h.spills,h.writes.weaken fun _ => Or.inr⟩
  have image := c.image e
  have arg : u.regs.rsi = p.request := h.arg
  have code := canonical_code e
  have path := scalarStep (s := s) 6 (by decide) image h.pc h.running code (by intro bad; contradiction)
    (scalarStep (s := u) 9 (by decide) image rfl h.running code (by intro bad; contradiction)
    (scalarStep (s := v) 12 (by decide) image rfl h.running code (by intro bad; contradiction)
    (.stop t)))
  have cw : s.mem.readSize .q s.regs.rsi = conn a := by
    rw [h.arg]
    simpa [conn,connWord] using input_read e.geometry h.writes 0 (by decide)
  refine ⟨t,by simpa only [locateTrace,observe,arg] using path,
    ⟨h.running,h.sp,h.fixed,h.spills,c.writes⟩,rfl,h.state,?_,h.arg,h.state,h.view e⟩
  change s.mem.readSize .q s.regs.rsi + s.regs.rdi = _
  rw [h.state,cw,BitVec.add_comm]; rfl

end Quic.Confirm.Machine.X86_64
