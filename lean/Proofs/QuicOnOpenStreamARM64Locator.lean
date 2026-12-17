import Proofs.QuicOnOpenStreamARM64Decision

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def idsLog (p : Buffers) : List Event :=
  [⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 108, 4, []⟩]

theorem ids_scope (e : Loaded load a) : Scoped os.profile a.b (idsLog a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_ids {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 104)
    (result : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (idsLog a.b) s t ∧ Control a m t ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 112 ∧ reg t 0 = a.b.state ∧
      reg t 1 = a.b.locator os.profile := by
  have p26 := c.atPC (off := 104) pc
  let u27 := opaa1403e0 s
  have r26 := site26 e p26
  have p27 : At a u27 108 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op910103e1 u27
  have r27 := site27 e p27
  have p28 : At a u28 112 := by
    refine ⟨?_,c.live,c.frame⟩
    change u27.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have eq : a.b.locator os.profile = a.b.request os.profile := by cases os <;> rfl
  refine ⟨u28,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.actions,c.event⟩,?_,p28.pc,c.state,?_⟩
  · have run := (r26.append r27)
    simp only [observe,List.cons_append,List.nil_append,p26.pc,p27.pc] at run
    exact run
  · rw [eq];exact result
  · rw [eq,request_addr a.b os]
    exact congrArg (· + 64) c.sp

end Quic.OnOpenStream.ARM64
