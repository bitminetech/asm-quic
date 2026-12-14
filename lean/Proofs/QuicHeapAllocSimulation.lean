import Proofs.QuicHeapAllocSchedule
import Proofs.QuicPut24Contract

namespace Quic.HeapAlloc.Registered
open Quic.Baseline Quic.Put24.Contract

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


variable {p : Buffers} {rv : Bool} {a b : Phase} {m u : Bytes} {zs : List Segment}

def record (rv : Bool) (p : Buffers) (zs : List Segment) := zs.flatMap (schedule rv p)

theorem Walk.data (walk : Walk p a m zs b u) (l : Leases p (textBytes rv) (stackBytes rv)) :
    ∀ d ∈ (record rv p zs).filterMap Event.data, allowed p rv d := by
  induction walk with
  | nil => simp [record]
  | cons leg _ ih =>
    intro d mem
    rw [record,List.flatMap_cons,List.filterMap_append,List.mem_append,schedule_data] at mem
    exact mem.elim (leg.access l d) (ih d)

theorem record_length (rv : Bool) (p : Buffers) (zs : List Segment) :
    (record rv p zs).length ≤ budget zs := by
  induction zs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [record,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (schedule_length p rv z) ih

structure Simulation (rv : Bool) (p : Buffers) (S : Type) where
  run : List Event → S → S → Prop
  hold : Phase → Bytes → S → Prop
  nil : ∀ s, run [] s s
  append : ∀ {xs ys s t v}, run xs s t → run ys t v → run (xs ++ ys) s v
  step : ∀ {a b m u z s}, Leg p a m z b u → hold a m s →
    ∃ t, run (schedule rv p z) s t ∧ hold b u t

theorem Simulation.exec {S : Type} (sim : Simulation rv p S) (walk : Walk p a m zs b u)
    {s : S} (ok : sim.hold a m s) :
    ∃ t, sim.run (record rv p zs) s t ∧ sim.hold b u t := by
  induction walk generalizing s with
  | nil => exact ⟨s,sim.nil s,ok⟩
  | cons leg _ ih =>
    obtain ⟨t,h,q⟩ := sim.step leg ok
    obtain ⟨v,k,f⟩ := ih q
    exact ⟨v,sim.append h k,f⟩

variable {profile : Profile}

structure Verified (model : Model profile) (rv : Bool) (l : Load profile) (s : model.Initial)
    (es : List Event) (t : model.Final) : Prop where
  status : model.statusWord t = 0
  memory : model.after t = outputBytes (model.before s) (model.buffers l s)
  abi : model.returned l s t
  trace : es = record rv (model.buffers l s) (route (model.before s) (model.buffers l s))

theorem equalOfSimulation (model : Model profile) (rv : Bool)
    (stack : model.stackBytes = stackBytes rv)
    (lease : ∀ {l s}, model.entry l s → Leases (model.buffers l s) (textBytes rv) (stackBytes rv))
    (valid : ∀ {l s}, model.entry l s →
      Nonempty (Heap (stateBytes (model.before s) (model.buffers l s)) (model.buffers l s).extent))
    (run : ∀ {l s}, model.entry l s → ∃ es t, model.run l s es t ∧ Verified model rv l s es t)
    (unique : ∀ {l s es fs t u}, model.entry l s → model.run l s es t → model.run l s fs u →
      es = fs ∧ t = u)
    (code : ∀ {l s es t}, model.entry l s → model.run l s es t →
      (∀ e ∈ es, inside ⟨(model.buffers l s).entry,model.image.length⟩ e.pc e.width) ∧
        model.externalActions l es = []) : Equal (requirements model) := by
  have every {l s es t} (e : model.entry l s) (r : model.run l s es t) :
      Verified model rv l s es t := by
    obtain ⟨fs,u,run,facts⟩ := run e
    obtain ⟨rfl,rfl⟩ := unique e r run
    exact facts
  have statusProof : Executions model (fun _ _ _ t => model.statusWord t = 0) :=
    fun _ _ _ _ h r => (every h r).status
  have outputProof : ByteResult model := fun _ _ _ _ h r => (every h r).memory
  have roomProof : NoRoom model := by
    intro l s es t h r
    dsimp only
    intro empty addr lo hi
    rw [(every h r).memory]
    exact no_room_bytes (lease h) (Classical.choice (valid h)) empty lo hi
  have abiProof : Executions model (fun l s _ t => model.returned l s t) :=
    fun _ _ _ _ h r => (every h r).abi
  have rollbackProof : Rollback model := by
    intro l s es t h r failed
    exact False.elim (failed (statusProof l s es t h r))
  have frameProof : Frame model := by
    intro l s es t h r addr untouched
    rw [(every h r).memory]
    exact output_frame _ _ untouched
  have traceProof : Trace model := by
    intro l l' s s' es es' t t' h h' r r' sameKey
    change es = es'
    rw [(every h r).trace,(every h' r').trace,sameRoute sameKey,show model.buffers l s =
      model.buffers l' s' from congrArg Public.pointers sameKey]
  have dataProof : Executions model (fun l s es _ =>
      ∀ e ∈ es, permitted (model.buffers l s) model.image.length model.stackBytes e) := by
    intro l s es t h r e he
    refine ⟨(code h r).1 _ he,?_⟩
    rw [stack]
    have data := (route_valid (Classical.choice (valid h))).1.data (lease h)
    rw [← (every h r).trace] at data
    cases dataEq : e.data with
    | none => trivial
    | some d =>
      have mem := List.mem_filterMap.mpr ⟨e,he,dataEq⟩
      obtain ⟨kind,addr,w⟩ := d
      cases kind <;> exact data _ mem
  have existsProof : ∀ l s, model.entry l s → ∃ es t, model.run l s es t := by
    intro l s h
    obtain ⟨es,t,r,_⟩ := run h
    exact ⟨es,t,r⟩
  have boundsProof : Executions model (fun _ _ es _ => es.length ≤ 1400) := by
    intro l s es t h r
    rw [(every h r).trace]
    exact Nat.le_trans (record_length _ _ _) (route_valid (Classical.choice (valid h))).2
  have effectsProof : Executions model (fun l _ es _ => model.externalActions l es = []) :=
    fun _ _ _ _ h r => (code h r).2
  have independentProof : Executions model (fun l s _ t =>
      let p := model.buffers l s
      ∀ j < 8, model.after t (p.payload.toNat + j) =
        (EthLib.Base.ByteOrder.toLE 8 (expected (model.before s) p).payload).getD j 0) := by
    intro l s es t h r
    dsimp only
    intro j bound
    rw [(every h r).memory]
    exact payload_byte _ _ bound
  have timingProof : ∀ (cost : Event → Nat) (retire : Nat),
      Observation model (fun es => es.length * retire + (es.map cost).sum) := by
    intro cost retire l l' s s' es es' t t' h h' run run' sameKey
    have traceEq : es = es' := traceProof l l' s s' es es' t t' h h' run run' sameKey
    rw [traceEq]
  constructor
  · exact statusProof
  · exact roomProof
  · exact outputProof
  · exact independentProof
  · exact rollbackProof
  · exact ⟨roomProof, outputProof⟩
  · exact ⟨frameProof, dataProof⟩
  · exact ⟨⟨frameProof, dataProof⟩, effectsProof⟩
  · exact ⟨⟨existsProof, boundsProof⟩, effectsProof⟩
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact effectsProof
  · exact ⟨Quic.Put24.Contract.direct_target_after_slide _, abiProof⟩
  · exact ⟨⟨frameProof, dataProof⟩, effectsProof⟩
  · exact effectsProof
  · exact ⟨existsProof, boundsProof⟩
  · exact ⟨⟨existsProof, boundsProof⟩, effectsProof⟩
  · exact ⟨outputProof, frameProof⟩
  · exact traceProof
  · exact traceProof
  · exact timingProof
  · exact ⟨outputProof, frameProof⟩
  · exact timingProof
  · exact effectsProof
  · exact ⟨rollbackProof, effectsProof⟩
  · exact effectsProof
  · exact effectsProof


end Quic.HeapAlloc.Registered
