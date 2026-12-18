import Proofs.QuicOnStreamWriteARM64ResetReady

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def rejectLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 244, 4, []⟩,
   ⟨p.entry + 248, 4, []⟩,
   ⟨p.entry + 252, 4, []⟩,
   ⟨p.entry + 256, 4, [(.write,p.error os.profile,8)]⟩,
   ⟨p.entry + 260, 4, []⟩]

theorem reject_scope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog os a.b) := by
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 248) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 252) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 256) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.error.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 260) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem enter_reset (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 244) (slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (rejectLog os a.b) s t ∧ ResetReady a t := by
  have cell := error_cell e
  have p61 := c.atPC (off := 244) pc
  let u62 := opaa1303e0 s
  have r61 := site61 e p61
  have p62 : At a u62 248 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  let u63 := op910103e1 u62
  have r62 := site62 e p62
  have p63 : At a u63 252 := by
    refine ⟨?_,c.live,c.frame⟩
    change u62.pc + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  let u64 := op910123e2 u63
  have r63 := site63 e p63
  have p64 : At a u64 256 := by
    refine ⟨?_,c.live,c.frame⟩
    change u63.pc + 4 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have pointer : reg u64 2 = a.b.error os.profile := by
    change s.sp + 72 = _
    rw [c.sp,error_addr]
  have addr : reg u64 2 + 0 = a.b.error os.profile := by rw [pointer];bv_omega
  let u65 := opf900005f u64
  have r64 := site64 e p64 (by rw [addr];exact c.frame.write e _ _ (.inr cell.write))
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u65) (w := 0)
    (.inr cell.write) (by rw [← addr];rfl)
  have p65 : At a u65 260 := by
    refine ⟨?_,c.live,frame⟩
    change u64.pc + 4 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  obtain ⟨view,spill,word,zero⟩ := error_store e c (t := u65) slot mem
  let out := op9400003f u65
  have r65 := site65 e p65
  refine ⟨out,?_,⟨frame,view,spill,word,zero,?_,?_,c.state,?_,pointer,
    c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩⟩
  case refine_2 =>
    change u65.pc + 252 = _
    rw [p65.pc];exact reset_target e
  case refine_3 =>
    change u65.pc + 4 = _
    rw [p65.pc,BitVec.add_assoc];rfl
  case refine_4 =>
    change s.sp + 64 = _
    rw [c.sp,locator_addr]
  have run := ((((r61.append r62).append r63).append r64).append r65)
  simp only [observe,List.cons_append,List.nil_append,pointer] at run
  exact run

end Quic.OnStreamWrite.ARM64
