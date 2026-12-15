import Proofs.QuicConnFindODCIDBounds
import Proofs.QuicPut24Contract

namespace Quic.ConnFindODCID.Registered

open Quic.Baseline Quic.Put24.Contract

variable {p : Profile}

structure Certificate (k : Public) (e : Extents) (answer : Word × Option Word) : Prop where
  response : answer = publicResult k.path
  bounds : Footprint p k e (trace p k)
  length : (trace p k).fetches.length ≤ 46 * 65535 + 20

theorem certify (p : Profile) (k : Public) (r : Read memory) (m : memory) (extent : Extents)
    (l : Layout r m k.buffers extent ⟨k.entry,(image p).length⟩ ⟨k.stack,p.stack⟩)
    (path : r.path m k.buffers = k.path) :
    Certificate (p := p) k extent (r.answer m k.buffers) := by
  refine ⟨(answer_path _ _ _ l.table).trans (congrArg publicResult path),
    footprint p k r m extent l path,?_⟩
  unfold trace
  simp only [List.length_map, ← path]
  exact actualPathLength p _ _ _ _ l

def Machine.Run (m : Machine p) (l : Load p) (s : m.State) :=
  ∃ t, m.completed l s (trace p (m.publicView l s)) t ∧
    m.status t = some (publicResult (m.publicView l s).path).1 ∧
    m.Output s t ∧ m.frame s t ∧ m.returned l s t

theorem Machine.sound (m : Machine p)
    (facts : ∀ l s, m.admitted l s →
      Certificate (p := p) (m.publicView l s) (m.inputExtents s) (m.answer s))
    (run : ∀ l s, m.admitted l s → m.Run l s)
    (unique : ∀ l s es fs t u, m.completed l s es t → m.completed l s fs u → es = fs ∧ t = u) :
    Equal m.Requirements := by
  have done : m.All fun l s es t => es = trace p (m.publicView l s) ∧
      m.status t = some (m.answer s).1 ∧ m.Output s t ∧ m.frame s t ∧ m.returned l s t := by
    intro l s es t h r
    obtain ⟨u,full,status,rest⟩ := run l s h
    obtain ⟨et,rfl⟩ := unique l s es _ t u r full
    rw [(facts l s h).response]
    exact ⟨et,status,rest⟩
  have status : m.All fun _ s _ t => m.status t = some (m.answer s).1 :=
    fun l s es t h r => (done l s es t h r).2.1
  have output : m.All fun _ s _ t => m.Output s t ∧ m.frame s t :=
    fun l s es t h r => ⟨(done l s es t h r).2.2.1,(done l s es t h r).2.2.2.1⟩
  have size : m.All fun l s _ t => (m.publicView l s).path = .tooSmall ↔ m.status t = some 1 := by
    intro l s es t h r
    rw [status l s es t h r,(facts l s h).response]
    cases (m.publicView l s).path <;> simp [publicResult]
  have independent : m.ResultsIndependent := by
    intro l s u es fs t v h h' r r' eq
    refine ⟨by rw [status l s es t h r,status l u fs v h' r',eq],?_⟩
    have a := (output l s es t h r).1
    have b := (output l u fs v h' r').1
    unfold Machine.Output at a b
    rw [← eq] at b
    cases val : (m.answer s).2 with
    | none => simp
    | some value =>
      rw [val] at a b
      exact fun _ i hi => (a.2 i hi).trans (b.2 i hi).symm
  have rollback : m.All fun _ s _ t => m.status t ≠ some 0 → m.memory t = m.memory s := by
    intro l s es t h r bad
    rw [status l s es t h r,(facts l s h).response] at bad
    have a := (output l s es t h r).1
    unfold Machine.Output at a
    rw [(facts l s h).response] at a
    cases hp : (m.publicView l s).path <;> simp [hp,publicResult] at bad a
    exact a
  have bounds : m.All fun l s es _ => Footprint p (m.publicView l s) (m.inputExtents s) es := by
    intro l s es t h r
    rw [(done l s es t h r).1]
    exact (facts l s h).bounds
  have localRun : m.All fun _ _ es _ => (∀ e ∈ es.fetches, e.kind = .fetch) ∧
      ∀ e ∈ es.data, e.kind = .read ∨ e.kind = .write := by
    intro l s es t h r
    obtain ⟨f,d⟩ := bounds l s es t h r
    refine ⟨fun e he => (f e he).1,?_⟩
    intro e he
    have ok := d e he
    cases key : e.kind <;> simp [key] at ok ⊢
  have bounded : m.Execution := by
    constructor
    · intro l s h
      obtain ⟨t,r,_⟩ := run l s h
      exact ⟨_,t,r⟩
    · intro l s es t h r
      rw [(done l s es t h r).1]
      exact (facts l s h).length
  have traces : m.PublicTrace := by
    refine ⟨fun l s es t h r => (done l s es t h r).1,?_⟩
    intro l s u es fs t v h h' r r' eq
    rw [(done l s es t h r).1,(done l u fs v h' r').1,eq]
  have timing : m.Timing := by
    intro cost env l s u es fs t v h h' r r' eq
    rw [traces.2 l s u es fs t v h h' r r' eq]
  have disclosure : m.All fun _ s _ t =>
      m.status t = some (m.answer s).1 ∧ m.Output s t ∧ m.frame s t :=
    fun l s es t h r => ⟨status l s es t h r,output l s es t h r⟩
  exact ⟨status,size,output,independent,rollback,fun l s es t h r _ => (output l s es t h r).1,
    bounds,⟨bounds,localRun⟩,⟨bounded,localRun⟩,localRun,localRun,localRun,localRun,localRun,
    ⟨direct_target_after_slide p,fun l s es t h r => (done l s es t h r).2.2.2.2⟩,
    ⟨bounds,localRun⟩,localRun,bounded,⟨bounded,localRun⟩,disclosure,traces,traces,timing,
    disclosure,timing,localRun,⟨rollback,localRun⟩,localRun,localRun⟩

end Quic.ConnFindODCID.Registered
