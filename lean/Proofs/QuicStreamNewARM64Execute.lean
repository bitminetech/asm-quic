import Proofs.QuicStreamNewARM64Retained
import Proofs.QuicStreamNewARM64Exit

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

structure Allocated (a : Invocation os) (s : State) : Prop where
  control : Control a (afterAlloc a.input.layout (original a)) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 72
  status : reg s 0 = StreamNew.status a.input.layout (original a)
  req : reg s 21 = (buffers a).offset
  base : reg s 22 = ptr (buffers a) a.input.layout.base.table
  output : ∀ d, selected a.input.layout (original a) = some d →
    wordAt (bytes s.mem) (outputCell (buffers a)) = BitVec.ofNat 64 d

def allocEvents (a : Invocation os) :=
  allocationLog os (buffers a) a.input.layout (selected a.input.layout (original a))

theorem execute_allocator (e : Loaded load a) (k : AllocCall a s) :
    ∃ t, Runs a (allocEvents a) s t ∧ Allocated a t ∧
      Scoped os.profile (buffers a) (allocEvents a) ∧
      (allocEvents a).length ≤ 7 * a.input.layout.count + 1600 := by
  have entry := alloc_entry e k
  have same := k.key_eq e
  obtain ⟨t,steps,back,status,_,pres⟩ := Quic.AllocSlot.ARM64.callExists _ _ entry
  have ret : t.pc = Quic.AllocSlot.Registered.returnPC a.calls.alloc := by
    rw [same] at back
    rw [alloc_continuation e]
    exact back
  have cert := certificate (a := a) entry steps ret
  rw [same] at cert steps status
  obtain ⟨view,spill,output,outside,scope⟩ := allocation_result e k cert
  have run : Runs a (allocEvents a) s t :=
    alloc_steps e steps (fun _ _ _ _ _ => entry) (alloc_away (allocKey a))
  have bound : (allocEvents a).length ≤ 7 * a.input.layout.count + 1600 := by
    unfold allocEvents allocationLog
    rw [List.length_map]
    exact cert.limit
  refine ⟨t,run,?_,scope,bound⟩
  have pc : t.pc = (buffers a).entry + BitVec.ofNat 64 72 := by
    rw [alloc_continuation e] at ret
    cases os <;> exact ret

  obtain ⟨frame,sys⟩ := allocation_frame e steps k.frame scope
  obtain ⟨live,sp,vec,regs⟩ := pres
  have stack : t.sp = frameBase (buffers a) := by rw [sp,k.sp]; cases os <;> rfl
  exact ⟨⟨frame,view,spill,live.trans k.live,vec.trans k.vector,
    (congrArg Prod.fst sys).trans k.thread,(congrArg Prod.snd sys).trans k.fpsr,
    ⟨(regs 18 (by decide)).trans k.reserved.1,(regs 31 (by decide)).trans k.reserved.2⟩,
    stack,(regs 27 (by decide)).trans k.state⟩,pc,status,(regs 21 (by decide)).trans k.req,
    (regs 22 (by decide)).trans k.base,output⟩

end Quic.StreamNew.ARM64
