import Proofs.QuicOnOpenStreamX86Decision

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def idsLog (p : Buffers) : List Event :=
  [⟨p.entry + 93, 3, []⟩,
   ⟨p.entry + 96, 5, []⟩]

theorem ids_scope (e : Loaded load a) : Scoped os.profile a.b (idsLog a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 93) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_ids {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 93)
    (result : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (idsLog a.b) s t ∧ Control a m t ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 101 ∧ t.regs.rdi = a.b.state ∧
      t.regs.rsi = a.b.locator os.profile := by
  have p25 := c.atPC (off := 93) pc
  let u26 : Cpu := {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}
  have r25 := site25 e p25
  have p26 : At a u26 96 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  let u27 : Cpu := {u26 with regs := {u26.regs with rsi := u26.regs.rsp + 8}, rip := u26.rip+5}
  have r26 := site26 e p26
  have p27 : At a u27 101 := by
    refine ⟨?_,c.live,c.frame⟩
    change u26.rip + 5 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  have eq : a.b.locator os.profile = a.b.request os.profile := by cases os <;> rfl
  refine ⟨u27,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,c.event⟩,?_,p27.pc,c.state,?_⟩
  · have run := (r25.append r26)
    simp only [observe,List.cons_append,List.nil_append,p25.pc,p26.pc] at run
    exact run
  · rw [eq];exact result
  · rw [eq,request_addr a.b os]
    exact congrArg (· + 8) c.sp

end Quic.OnOpenStream.X86_64
