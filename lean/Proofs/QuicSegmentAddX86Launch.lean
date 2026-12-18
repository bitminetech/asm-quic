import Proofs.QuicSegmentAddX86Call


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def launchLog (b : Buffers) : List Event :=
  [⟨b.entry + 149,3,[]⟩,
   ⟨b.entry + 152,5,[]⟩,
   ⟨b.entry + 157,5,[]⟩,
   ⟨b.entry + 162,5,[(.write,frameBase b - 8,8)]⟩]

theorem launchScope (e : Loaded load a) :
    Scoped os.profile a.b (launchLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 149) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 157) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 162) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b - 8,8) from .inr (.inr (nested_cell e).1.write)))) ?_
  exact Scoped.empty

theorem launch (e : Loaded load a) {m : Bytes} {g : Gap} (d : Packed a s m g) :
    ∃ t, Runs a (launchLog a.b) s t ∧ InCall a t m g := by
  have it := d.iter
  have h := it.active
  have p := h.atPC
  let u46 := op4c89ff s
  have r45 := site45 e p
  have p46 : At a u46 152 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u47 := op488d742420 u46
  have r46 := site46 e p46
  have p47 : At a u47 157 := by
    refine ⟨?_,p46.live,p46.frame⟩
    change u46.rip + 5 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  let u48 := op488d542428 u47
  have r47 := site47 e p47
  have p48 : At a u48 162 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change u47.rip + 5 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  let t := ope8493bffff u48
  have target : u48.rip + 5 + (-50359) = a.b.alloc := by rw [p48.pc];exact alloc_target e
  have call := site48 e p48 (by rw [target];exact alloc_canonical e)
  have sp : u48.regs.rsp = frameBase a.b := h.stack
  have run := r45.append (r46.append (r47.append call))
  simp only [observe,p.pc,p46.pc,p47.pc,p48.pc,List.cons_append,List.nil_append,sp] at run
  obtain ⟨frame,stage,bank,locals,link⟩ := nestedData e d (u48.rip+5) (t := t) (by
    rw [←sp];rfl)
  have rq : t.regs.rsi = a.b.request os.profile := by
    change s.regs.rsp + 32 = _
    rw [h.stack,requestAddr]
  have out : t.regs.rdx = a.b.output os.profile := by
    change s.regs.rsp + 40 = _
    rw [h.stack,outputAddr]
  refine ⟨t,run,⟨frame,p.live,target,?_,it.state,rq,out,?_⟩,stage,bank,locals,
    h.out,it.state,it.limit,it.position,it.source,it.link,h.ambient⟩
  · rw [link,p48.pc,BitVec.add_assoc];rfl
  · change u48.regs.rsp - 8 = _
    rw [sp]

end Quic.SegmentAdd.X86_64
