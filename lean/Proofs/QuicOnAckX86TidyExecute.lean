import Proofs.QuicDropSpaceRecordsX86Ambient
import Proofs.QuicOnAckX86TidyMemory
import Expected.QuicOnAckX86TidyEnv

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.X86_64 (read_word)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

theorem tidyAmbient {base : Address} {es : TidyLog} (h : RingTidy.X86_64.Fetched base es s t) :
    HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s := by
  have eq := DropSpaceRecords.X86_64.tidyAmbient h
  simp only [RecordAt.X86_64.ambient,Prod.mk.injEq] at eq
  simp only [HeapFree.X86_64.ambient,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2]

variable {q : Request} {k : SpaceID} {w : Bytes} {z : Evidence}

theorem executeTidy (e : Loaded l a) (env : TidyEnv a)
    (prior : Sweep a q k m w z s 838)
    (h : TidyStart a r n w (localSlots a q k m z) (invoke a.b .tidy s)) :
    let es := tidyTrace a.b r n w os.profile
    ∃ t, tidyReturn (a.b.child .tidy) (resume a.b .tidy) es (invoke a.b .tidy s) t ∧
      es.length ≤ 13*n + 15 ∧
      Sweep a q k m (trimmedState a.b r n w) z t 843 := by
  intro es
  let c := invoke a.b .tidy s
  have act := prior.active
  have grant := h.executionEntry e env
  obtain ⟨events,t,fetched,pc,_,running,data,sp,abi,bound,_,_,trace⟩ :=
    Quic.RingTidy.X86_64.trace_execution _ _ grant
  obtain ⟨fr,bank⟩ := h.stored e data
  have dest := pc.trans h.link
  have same : events = es := trace.trans (h.trace e)
  rw [same] at fetched bound
  rw [(h.dimensions e).2.2] at bound

  simp only [RingTidy.X86_64.abiFrame,Prod.mk.injEq] at abi
  have stack : t.regs.rsp = a.b.fp os.profile := by
    rw [sp]
    change s.regs.rsp-8+8 = _
    rw [BitVec.sub_add_cancel,act.sp]
  have amb := (tidyAmbient fetched).trans act.ambient
  exact ⟨t,⟨fetched,dest,fun v hit => tidyFirst e env v hit⟩,bound,
    ⟨⟨fr,dest,stack,abi.2.2.2.2.2.trans act.arena,abi.2.2.1.trans act.ranges,
      abi.2.1.trans act.space,abi.2.2.2.1.trans act.count,abi.1.trans act.connection,running,
      (congrArg Prod.fst (tidyAmbient fetched)).trans act.direction,amb⟩,bank⟩⟩

end Quic.OnAck.X86_64
