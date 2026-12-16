import Proofs.QuicConfirmX86Bytes
import Proofs.QuicConfirmEdges
import Proofs.QuicConfirmX86Evaluation
import Proofs.QuicConfirmGeometry

namespace Quic.Confirm.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}



def AtSite (a : Invocation os) (s : Cpu) (off : Nat) := s.rip = addr (buffers a).entry off

def callOffset (k : Site) := k.offset .linuxX86
def resumeOffset (k : Site) := k.resume .linuxX86
def childEntry (p : Buffers) (k : Site) := p.entry + BitVec.ofNat 64 (k.target .linuxX86)
def linkPC (p : Buffers) (k : Site) := p.entry + BitVec.ofNat 64 (resumeOffset k)

theorem destination {d : Children l} (h : Bound d p) (k : Site) :
    (d.load k).actualEntry = childEntry p k := by
  rw [h.dest]
  cases os <;> rfl

theorem continuation_eq {d : Children l} (h : Bound d p) (k : Site) :
    continuation (d.load k) = linkPC p k := by
  rw [h.ret]
  cases os <;> rfl

def launch (p : Buffers) (k : Site) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (frame p - 8)
           rip := childEntry p k
           mem := s.mem.writeSize .q (frame p - 8) (linkPC p k) }

def callEvent (p : Buffers) (k : Site) : Event :=
  ⟨addr p.entry (callOffset k),5,[(.write,frame p - 8,8)]⟩


theorem launch_run (a : Invocation os) (s : Cpu)
    (image : readsImage s.mem.read (buffers a).entry x86Image) (live : s.ms = none)
    (sp : s.regs.rsp = frame (buffers a))
    (k : Site) (pc : AtSite a s (callOffset k))
    (dest : canonical (childEntry (buffers a) k) = true) :
    Steps (buffers a).entry [callEvent (buffers a) k] s (launch (buffers a) k s) := by
  let p := buffers a
  cases k with
  | discard =>
    have path := step_at (s := s) 39 (by decide) image pc live
      (.stop (step (listedInstr 39) s))
    have loc : s.rip = p.entry + 39 := pc
    change s.regs.rsp = frame p at sp
    have yes : canonical (p.entry + 18446744073709551344#64) = true := dest
    have eq : step (listedInstr 39) s = launch p .discard s := by
      simp [step, Cpu.stopped, live, Op.lockIllegal, listedInstr,
        Cpu.setRipChecked, Cpu.push, Cpu.setReg, Cpu.getReg, Regs.set, Regs.get, Cpu.writeMem,
        Cpu.setRip, Value.trunc, Value.writeView, Size.mask, loc, sp, BitVec.add_assoc, yes,
        launch,childEntry,linkPC,resumeOffset,Site.resume,Site.offset,Site.target,Site.index,
        Profile.callLength,BitVec.ofNat_eq_ofNat,BitVec.reduceAdd]
      <;> first | rfl | exact ⟨rfl,rfl⟩
    rw [eq] at path
    simp only [observe,sp] at path
    exact path
  | tls =>
    have path := step_at (s := s) 64 (by decide) image pc live
      (.stop (step (listedInstr 64) s))
    have loc : s.rip = p.entry + 64 := pc
    change s.regs.rsp = frame p at sp
    have yes : canonical (p.entry + 18446744073709510800#64) = true := dest
    have eq : step (listedInstr 64) s = launch p .tls s := by
      simp [step, Cpu.stopped, live, Op.lockIllegal, listedInstr,
        Cpu.setRipChecked, Cpu.push, Cpu.setReg, Cpu.getReg, Regs.set, Regs.get, Cpu.writeMem,
        Cpu.setRip, Value.trunc, Value.writeView, Size.mask, loc, sp, BitVec.add_assoc, yes,
        launch,childEntry,linkPC,resumeOffset,Site.resume,Site.offset,Site.target,Site.index,
        Profile.callLength,BitVec.ofNat_eq_ofNat,BitVec.reduceAdd]
      <;> first | rfl | exact ⟨rfl,rfl⟩
    rw [eq] at path
    simp only [observe,sp] at path
    exact path

end Quic.Confirm.Machine.X86_64
