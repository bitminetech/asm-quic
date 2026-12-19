import Proofs.QuicTPReadX86ShortSize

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

open EthLib.Networking.Quic (Varint)
variable {tail : Wire} {id : Varint}

def malformedLog {α : Type} (p : Profile) (b : Buffers) (log : List (Observation α)) :
    List (Observation α) :=
  (.step (firstEvent b) :: (initLog p b).map Observation.step) ++
    log ++
    (.step (errorEvent b) :: (restoreLog p b).map Observation.step)

private theorem stepCons {α : Type} (charge : α → Nat) (e : Event) (es : List Event) :
    cost charge (.step e :: es.map Observation.step) = 1 + es.length := by
  simpa only [List.map_cons,List.length_cons,Nat.add_comm] using costSteps charge (e :: es)

theorem malformedRun (e : Loaded l a) (rest : Children Cpu)
    (budget : Nat) (log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)))
    (ne : (incomingWire a.b (bytes a.initial.mem)) ≠ []) (invalid : field (incomingWire a.b (bytes a.initial.mem)) = none)
    (body : ∀ s, LoopAt a s 108 a.b.start (incomingWire a.b (bytes a.initial.mem)) {} →
      ∃ u, Route engine os.profile a.b (decodedChildren a rest) log s u ∧
        LoopAt a u 1441 a.b.start (incomingWire a.b (bytes a.initial.mem)) {} ∧
        ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤ budget) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (malformedLog os.profile a.b log) a.initial t ∧
      First engine os.profile a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ t.regs.rax = 8 ∧
      (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
        (incomingWire a.b (bytes a.initial.mem)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (malformedLog os.profile a.b log) ≤ budget + 48 := by
  let c := decodedChildren a rest
  obtain ⟨s0,r0,h0⟩ := loopStart e c
  obtain ⟨s2,r2,h2,bound⟩ := body _ h0
  obtain ⟨t,r3,abi,code,kept,eq⟩ := failure e c h2
  have run : Route engine os.profile a.b c
        (malformedLog os.profile a.b log) a.initial t :=
    .append (.append r0 r2) r3
  obtain ⟨first,unique⟩ := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,run,first,unique,abi,code,kept,rejectOutcome ne invalid eq,?_⟩
  intro charge
  rw [malformedLog,costAppend,costAppend,stepCons,stepCons]
  have firstCost : 1 + (initLog os.profile a.b).length +
      (1 + (restoreLog os.profile a.b).length) = 29 := rfl
  have := bound charge
  omega

theorem shortSizeRun (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (ok : (Varint.decodeList (incomingWire a.b (bytes a.initial.mem))).toOption = some (id,tail))
    (bad : (Varint.decodeList tail).toOption = none) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (malformedLog os.profile a.b
          (shortSizeLog rest.Log os.profile a.b a.b.start (incomingWire a.b (bytes a.initial.mem)) tail)) a.initial t ∧
      First engine os.profile a.b (decodedChildren a rest) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a rest) a.initial u → t = u) ∧
      restores a t ∧ t.regs.rax = 8 ∧
      (∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      outcome (view (bytes a.initial.mem) a.b.connection) (view (bytes t.mem) a.b.connection)
        (incomingWire a.b (bytes a.initial.mem)) 8 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (malformedLog os.profile a.b
          (shortSizeLog rest.Log os.profile a.b a.b.start (incomingWire a.b (bytes a.initial.mem)) tail)) ≤ 329 := by
  obtain ⟨ne,invalid⟩ := invalid_size ok bad
  exact malformedRun e rest 281 _ ne invalid (fun _ h => shortSize e z rest h ok bad)

theorem shortSizeTrace {d : Invocation os} {k : Load os.profile}
    (e : Loaded l a) (f : Loaded k d)
    (z : DecoderGrant a) (w : DecoderGrant d) (layoutEq : a.b = d.b)
    {ctx ctx' : Context} (pub : PublicWire ctx ctx'
      (incomingWire a.b (bytes a.initial.mem)) (incomingWire d.b (bytes d.initial.mem)))
    (ok : (Varint.decodeList (incomingWire a.b (bytes a.initial.mem))).toOption = some (id,tail))
    (bad : (Varint.decodeList tail).toOption = none) (rest : Children Cpu) :
    ∃ log t u, Route engine os.profile a.b (decodedChildren a rest) log a.initial t ∧
      Route engine os.profile d.b (decodedChildren d rest) log d.initial u ∧
      t.regs.rax = 8 ∧ u.regs.rax = 8 := by
  obtain ⟨ys,right,invalid,logs⟩ := shortSize_public rest.Log os.profile a.b a.b.start pub ok bad
  obtain ⟨t,r,_,_,_,status,_⟩ := shortSizeRun e z rest ok bad
  obtain ⟨u,r',_,_,_,status',_⟩ := shortSizeRun f w rest right invalid
  refine ⟨_,t,u,r,?_,status,status'⟩
  have same : malformedLog os.profile a.b
        (shortSizeLog rest.Log os.profile a.b a.b.start (incomingWire a.b (bytes a.initial.mem)) tail) =
      malformedLog os.profile d.b
        (shortSizeLog rest.Log os.profile d.b d.b.start (incomingWire d.b (bytes d.initial.mem)) ys) := by
    rw [logs,layoutEq]
  erw [same]
  exact r'

end Quic.TPRead.X86_64
