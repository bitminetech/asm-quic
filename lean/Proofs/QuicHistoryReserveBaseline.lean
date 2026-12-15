import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveCost

namespace Quic.HistoryReserve.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {p : Profile} {m : Model p}

structure Simulation (m : Model p) where
  invariant : m.Call → Phase → Bytes → m.State → Prop
  events : Public → Part → List m.Event
  path : m.Call → m.State → List m.Event → m.State → Prop
  empty : ∀ c s, path c s [] s
  append : ∀ {c s t u xs ys}, path c s xs t → path c t ys u → path c s (xs++ys) u
  advance : ∀ {c s t es}, path c s es t → Prefix (m.advance c) (m.stop c) s t
  checked : ∀ {c t es}, path c (m.initial c) es t → m.checked c t es
  initial : ∀ c, invariant c .start (m.data c).a.readByte (m.initial c)
  step : ∀ {c q d part q' d' s},
    Move (m.data c).l q d part q' d' → invariant c q d s →
      ∃ t, invariant c q' d' t ∧ path c s (events (m.data c).key part) t ∧
        (events (m.data c).key part).length ≤ part.limit
  terminal : ∀ {c} {r : Result} {t}, invariant c (.returned r.status) r.bytes t →
    m.stop c t ∧ m.abi c t ∧ m.frame c t ∧ Gives m c t r

namespace Simulation

variable (z : Simulation m) {c : m.Call} {t : m.State}

theorem walk {q q' : Phase} {d d' : Bytes} {xs : List Part} {s : m.State}
    (walk : Walk (m.data c).l q d xs q' d') (h : z.invariant c q d s) :
    ∃ t, z.invariant c q' d' t ∧ z.path c s (xs.flatMap (z.events (m.data c).key)) t ∧
      (xs.flatMap (z.events (m.data c).key)).length ≤ charge xs := by
  induction walk generalizing s with
  | nil => exact ⟨s,h,z.empty c s,Nat.le_refl _⟩
  | @step _ _ part _ _ xs _ _ edge _ ih =>
    obtain ⟨u,inv,step,bound⟩ := z.step edge h
    obtain ⟨t,final,rest,limit⟩ := ih inv
    refine ⟨t,final,?_,?_⟩
    · rw [List.flatMap_cons]
      exact z.append step rest
    · rw [List.flatMap_cons,List.length_append]
      exact Nat.add_le_add bound limit

def trace (k : Public) := k.path.flatMap (z.events k)

theorem realize {k : Option Nat} {r : Result}
    (out : Outcome (m.data c).l k r)
    (run : Walk (m.data c).l .start (m.data c).a.readByte
      (m.data c).key.path (.returned r.status) r.bytes) :
    ∃ t, Witness m c t (z.trace (m.data c).key) ∧ Gives m c t r := by
  obtain ⟨t,h,exec,cost⟩ := z.walk run (z.initial c)
  obtain ⟨stop,abi,frame,gives⟩ := z.terminal (r := r) h
  refine ⟨t,⟨⟨z.advance exec,stop⟩,z.checked exec,?_,abi,frame,⟨_,_,out,gives⟩⟩,gives⟩
  have bound := pathBound (m.data c).key
  simp only [Data.key,publicKey,geometry,List.length_map] at bound
  exact Nat.le_trans cost bound

theorem total (c : m.Call) : ∃ t, Witness m c t (z.trace (m.data c).key) := by
  obtain ⟨_,_,out,run⟩ := fullWalk (m.data c).b (m.data c).l
  obtain ⟨t,h,_⟩ := z.realize (c := c) out run
  exact ⟨t,h⟩

theorem every (h : Returned m c t) : Witness m c t (z.trace (m.data c).key) := by
  obtain ⟨u,run⟩ := z.total c
  exact (First.unique run.first h) ▸ run

theorem samePath {x y : Data p} (args : x.arguments = y.arguments)
    {k : Option Nat} {r : Result}
    (out : Outcome x.l k r)
    (run : Walk x.l .start x.a.readByte x.key.path (.returned r.status) r.bytes) :
    Outcome y.l k r ∧ Walk y.l .start y.a.readByte y.key.path (.returned r.status) r.bytes := by
  cases x
  cases y
  unfold Data.arguments at args
  cases args
  exact ⟨out,run⟩

include z in
theorem independent : Independent m := by
  intro c d args t u rt ru
  obtain ⟨k,r,out,run⟩ := fullWalk (m.data c).b (m.data c).l
  obtain ⟨out',run'⟩ := samePath args out run
  obtain ⟨_,w,one⟩ := z.realize (c := c) out run
  obtain ⟨_,v,two⟩ := z.realize (c := d) out' run'
  exact ⟨_,_,out,out',First.unique w.first rt ▸ one,First.unique v.first ru ▸ two⟩

include z in
theorem observe {α : Type} (f : List m.Event → α) : Observation m f := by
  intro c d key t u ht hu
  exact ⟨_,_,z.every ht,z.every hu,congrArg f (congrArg z.trace key)⟩

include z in
theorem rollback : Rollback m := by
  intro c t h ne
  obtain ⟨k,r,out,status,bytes⟩ := (z.every h).result
  have nz : r.status ≠ 0 := by intro zero;apply ne;rw [status,zero];rfl
  intro i hi
  have size : (m.data c).b.ram.size = (m.data c).a.bytes := (m.data c).valid.size
  exact (bytes i hi).trans ((out.rollback nz).2 i (size ▸ hi))

include z in
theorem equal (children : m.children) : Quic.Baseline.Equal (requirements m) := by
  have every : Every m := fun _ _ h => ⟨_,z.every h⟩
  have total : Total m := by
    intro c
    obtain ⟨t,w⟩ := z.total c
    exact ⟨t,_,w⟩
  have results : Results m := fun _ _ h => (z.every h).result
  have cost : ∀ f : m.Event → Nat, Observation m (fun es => (es.map f).sum) :=
    fun _ => z.observe _
  exact ⟨results,results,results,z.independent,z.rollback,⟨results,every⟩,
    every,⟨results,every⟩,every,every,every,⟨results,every⟩,⟨results,every⟩,
    ⟨linked p,children,every⟩,every,every,every,⟨total,every⟩,total,
    z.observe id,z.observe id,z.observe id,cost,⟨results,z.observe id⟩,cost,
    every,every,every,every⟩

end Simulation

end Quic.HistoryReserve.Registered
