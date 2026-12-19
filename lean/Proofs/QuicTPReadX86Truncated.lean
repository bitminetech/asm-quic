import Proofs.QuicTPReadX86Reject
import Proofs.QuicTPReadTruncatedID

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def truncatedLog (α : Type) (p : Profile) (b : Buffers) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (.step (firstEvent b) :: (initLog p b).map Observation.step) ++
    tagLog α p b b.start wire ++ (rejectLog p b).map Observation.step ++
    (.step (errorEvent b) :: (restoreLog p b).map Observation.step)

private theorem stepCons {α : Type} (charge : α → Nat) (e : Event) (es : List Event) :
    cost charge (.step e :: es.map Observation.step) = 1 + es.length := by
  simpa only [List.map_cons,List.length_cons,Nat.add_comm] using costSteps charge (e :: es)

theorem truncatedRun (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (bad : TruncatedID (incomingWire a.b (bytes a.initial.mem))) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (truncatedLog rest.Log os.profile a.b (incomingWire a.b (bytes a.initial.mem))) a.initial t ∧
      First engine os.profile a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ t.regs.rax = 8 ∧
      (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
        (incomingWire a.b (bytes a.initial.mem)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (truncatedLog rest.Log os.profile a.b (incomingWire a.b (bytes a.initial.mem))) ≤ 184 := by
  let c := decodedChildren a rest
  obtain ⟨s0,r0,h0⟩ := loopStart e c
  obtain ⟨s1,r1,h1,status,_,bound⟩ := readTag e z rest h0 bad.1
  obtain ⟨status2,invalid⟩ := badTag bad.2
  rw [status2] at status
  obtain ⟨s2,r2,h2⟩ := rejectTag e c h1 status
  obtain ⟨t,r3,abi,code,kept,eq⟩ := failure e c h2
  have run : Route engine os.profile a.b c
        (truncatedLog rest.Log os.profile a.b (incomingWire a.b (bytes a.initial.mem))) a.initial t :=
    .append (.append (.append r0 r1) r2) r3
  obtain ⟨first,unique⟩ := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,run,first,unique,abi,code,kept,rejectOutcome bad.1 invalid eq,?_⟩
  intro charge
  rw [truncatedLog,costAppend,costAppend,costAppend,costSteps,stepCons,stepCons]
  have firstCost : 1 + (initLog os.profile a.b).length +
      (rejectLog os.profile a.b).length + (1 + (restoreLog os.profile a.b).length) = 37 := rfl
  have := bound charge
  omega

theorem truncatedTrace {d : Invocation os} {k : Load os.profile}
    (e : Loaded l a) (f : Loaded k d)
    (z : DecoderGrant a) (w : DecoderGrant d) (layoutEq : a.b = d.b)
    {ctx ctx' : Context} (pub : PublicWire ctx ctx'
      (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (bad : TruncatedID (incomingWire a.b (bytes a.initial.mem))) (rest : Children Cpu) :
    ∃ log t u, Route engine os.profile a.b (decodedChildren a rest) log a.initial t ∧
      Route engine os.profile d.b (decodedChildren d rest) log d.initial u ∧
      t.regs.rax = 8 ∧ u.regs.rax = 8 := by
  obtain ⟨t,r,_,_,_,status,_⟩ := truncatedRun e z rest bad
  obtain ⟨u,r',_,_,_,status',_⟩ := truncatedRun f w rest (bad.transfer pub)
  refine ⟨_,t,u,r,?_,status,status'⟩
  have same : truncatedLog rest.Log os.profile a.b (incomingWire a.b (bytes a.initial.mem)) =
      truncatedLog rest.Log os.profile d.b (incomingWire d.b (bytes d.initial.mem)) := by
    rw [truncatedLog,truncatedLog,tagLog_public rest.Log os.profile a.b a.b.start _ _ pub.size (tag_args pub).2,layoutEq]
  rw [same]
  exact r'

end Quic.TPRead.X86_64
