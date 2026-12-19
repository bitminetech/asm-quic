import Proofs.QuicOnLossTimerX86TidyMemory
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}


theorem tidyAmbient {base : Address} {es : TidyLog} (h : RingTidy.X86_64.Fetched base es s t) :
    HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s := by
  have eq := DropSpaceRecords.X86_64.tidyAmbient h
  simp only [RecordAt.X86_64.ambient,Prod.mk.injEq] at eq
  simp only [HeapFree.X86_64.ambient,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2]

theorem TidyStart.executeTidy (h : TidyStart a r n m s) (e : Loaded load a) (z : TidyEnv a)
    (c : DetectSaved a s) :
    let es := tidyTrace a.b r n m os.profile
    ∃ t, tidyReturn (a.b.child .tidy) (a.b.resume os.profile 2) es s t ∧
      es.length ≤ 13*n + 15 ∧ Updated a t 139 (trimmedState a.b r n m) := by
  intro es
  have grant := h.admitEntry e z
  obtain ⟨events,t,fetched,pc,_,running,data,sp,abi,bound,_,_,trace⟩ :=
    Quic.RingTidy.X86_64.trace_execution _ _ grant
  obtain ⟨fr,bank,view⟩ := h.stored e c data
  have dest := pc.trans h.link
  have same : events = es := trace.trans (h.trace e)
  rw [same] at fetched bound
  rw [(h.dimensions e).2.2] at bound

  simp only [RingTidy.X86_64.abiFrame,Prod.mk.injEq] at abi
  refine ⟨t,⟨fetched,dest,fun v hit => tidyFirst e z v hit⟩,bound,
    ⟨⟨⟨dest.trans (resume2 _ _),running,fr⟩,?_,bank,(tidyAmbient fetched).trans c.ambient⟩,
      view,abi.2.2.2.2.2.trans c.state,abi.1.trans c.conn⟩⟩
  rw [sp,h.sp,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl]
  exact BitVec.sub_add_cancel _ _

end Quic.OnLossTimer.X86_64
