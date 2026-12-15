import Expected.QuicStateSizeContract
import Proofs.QuicPut24Contract

namespace Quic.StateSize.Registered
open Quic.Baseline Quic.Put24.Contract
open Quic.Layout (Bytes configPrefix resultSize status readWord)
open Quic.Layout.Registered (Observation Machine configOffsets timed)

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem publicReference (b c : Bytes)
    (h : configOffsets.map (readWord b) = configOffsets.map (readWord c)) :
    reference b = reference c := by
  simp only [configOffsets,List.map_cons,List.map_nil,List.cons.injEq] at h
  have eq : Quic.Layout.config b = Quic.Layout.config c := by
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,_⟩
    simp only [Quic.Layout.config,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
  unfold reference Quic.Layout.evaluate
  rw [eq]

theorem outcomes (b : Bytes) :
    reference b = .invalid ∨
      ∃ r, reference b = .layout r ∧ r.stateSize < 2^64 := by
  unfold reference Quic.Layout.evaluate
  simp only [Nat.lt_irrefl,if_false]
  split
  · rename_i h
    exact Or.inr ⟨_,rfl,(Quic.Layout.layoutBounds _ h).2.2.2.2⟩
  · exact Or.inl rfl

theorem successful (b : Bytes) :
    success b = true ↔ BitVec.ofNat 64 (status (reference b)) = 0 := by
  rcases outcomes b with h|⟨r,h,_⟩ <;> rw [success,output,h] <;> simp [status]

variable {p : Profile} {m : Model p}

structure Ready (m : Model p) (l : Load p) (a : m.Initial) (s : m.child.State) : Prop where
  admitted : m.child.admitted (m.callee a) s
  key : m.child.publicKey (m.callee a) s = childKey p (m.buffers l a) (m.config a)
  agrees : m.child.reference (m.callee a) s = reference (m.config a)

structure Returned (m : Model p) (l : Load p) (a : m.Initial) (s t : m.child.State) : Prop where
  execution : ∃ tr, m.child.fetched (m.callee a) s tr t
  status : m.child.statusWord t = some (BitVec.ofNat 64 (status (reference (m.config a))))
  abi : m.child.returned (m.callee a) s t
  output : m.child.output (m.callee a) s t (reference (m.config a))

structure Effects (m : Model p) (l : Load p) (a : m.Initial) (tr : List Observation) (t : m.Final) : Prop where
  trace : tr = (m.finish (success (m.config a))).map (Site.event p (m.buffers l a))
  abi : m.abi l a t
  result : m.result t = some (BitVec.ofNat 64 (status (reference (m.config a))))
  value : m.value l a t
  frame : m.frame l a t

structure Bridge (m : Model p) where
  checked : Equal m.child.Requirements
  invariant : ∀ (l : Load p) (a : m.Initial), m.child.State → Prop
  geometry : ∀ l a, m.entry l a → Geometry p (m.buffers l a)
  safe : ∀ ok, (m.code ++ m.finish ok).all (Site.safe p ok) = true
  bound : ∀ ok, m.code.length + m.child.steps + (m.finish ok).length ≤ 160
  start : ∀ l a, m.entry l a → ∃ tr s, m.enter l a tr s
  setup : ∀ l a tr s, m.entry l a → m.enter l a tr s →
    tr = m.code.map (Site.event p (m.buffers l a)) ∧ Ready m l a s ∧ invariant l a s
  finish : ∀ l a s t, m.entry l a → invariant l a s → Ready m l a s → Returned m l a s t →
    (∃ tr r, m.leave l a t tr r) ∧ ∀ tr r, m.leave l a t tr r → Effects m l a tr r

theorem Bridge.returned (b : Bridge m) {l a s t tr} (h : Ready m l a s)
    (run : m.child.fetched (m.callee a) s tr t) : Returned m l a s t := by
  have ret : m.child.statusWord t = some (BitVec.ofNat 64
      (status (m.child.reference (m.callee a) s))) :=
    b.checked.referenceStatus _ _ _ _ h.admitted run
  have out : m.child.output (m.callee a) s t (m.child.reference (m.callee a) s) :=
    b.checked.referenceOutput _ _ _ _ h.admitted run
  rw [h.agrees] at ret out
  exact ⟨⟨_,run⟩,ret,b.checked.callingConvention.2 _ _ _ _ h.admitted run,out⟩

theorem Bridge.effects (b : Bridge m) {l a t} (x : Path m l a t) (e : m.entry l a) :
    Effects m l a x.post t := by
  obtain ⟨_,ready,h⟩ := b.setup _ _ _ _ e x.enter
  exact (b.finish _ _ _ _ e h ready (b.returned ready x.layout)).2 _ _ x.leave

theorem Bridge.trace (b : Bridge m) : m.publicTrace id := by
  intro l a t a' t' x y e e' callee buffers inputs
  obtain ⟨pre,ready,_⟩ := b.setup _ _ _ _ e x.enter
  obtain ⟨pre',ready',_⟩ := b.setup _ _ _ _ e' y.enter
  have ad := ready.admitted
  have ky := ready.key
  have run := x.layout
  rw [callee] at ad ky run
  have key : m.child.publicKey (m.callee a') x.start = m.child.publicKey (m.callee a') y.start := by
    rw [ky,ready'.key,buffers]
    unfold childKey
    rw [inputs]
  have same : x.inner = y.inner := b.checked.publicControlAndAddresses _ _ _ _ _ _ _ ad ready'.admitted key run y.layout
  have successEq : success (m.config a) = success (m.config a') := by
    unfold success output
    rw [publicReference _ _ inputs]
  change x.events = y.events
  rw [Path.events,Path.events,pre,pre',same,(b.effects x e).trace,(b.effects y e').trace,buffers,successEq]

theorem Bridge.equal (b : Bridge m) : Equal m.claim := by
  have callee : m.called := by
    intro l a tr s e run
    have r := (b.setup _ _ _ _ e run).2.1
    exact ⟨r.admitted,r.key,r.agrees⟩
  have scope : m.scope := by
    intro l a t x e
    obtain ⟨pre,r,_⟩ := b.setup _ _ _ _ e x.enter
    refine ⟨b.geometry _ _ e,pre,(b.effects x e).trace,b.safe _,?_⟩
    rw [← r.key]
    exact b.checked.memoryBounds _ _ _ _ r.admitted x.layout
  have progress : m.progress := by
    constructor
    · intro l a e
      obtain ⟨pre,s,start⟩ := b.start _ _ e
      obtain ⟨_,r,h⟩ := b.setup _ _ _ _ e start
      obtain ⟨tr,t,run⟩ := b.checked.terminationAndBounds.1 _ _ r.admitted
      obtain ⟨post,u,done⟩ := (b.finish _ _ _ _ e h r (b.returned r run)).1
      exact ⟨u,⟨⟨s,t,pre,tr,post,start,run,done⟩⟩⟩
    · intro l a t x e
      obtain ⟨pre,r,_⟩ := b.setup _ _ _ _ e x.enter
      have lim : x.inner.length ≤ m.child.steps := b.checked.terminationAndBounds.2 _ _ _ _ r.admitted x.layout
      rw [Path.events,pre,(b.effects x e).trace,List.length_append,List.length_append,
        List.length_map,List.length_map]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left lim _) _) (b.bound _)
  have st : m.All fun _ a t _ => m.result t = some (BitVec.ofNat 64 (status (reference (m.config a)))) :=
    fun _ _ _ x e => (b.effects x e).result
  have cap : m.All fun _ _ t _ => m.result t ≠ some 1 := by
    intro l a t x e
    rw [(b.effects x e).result]
    rcases outcomes (m.config a) with h|⟨r,h,_⟩ <;> rw [h] <;> simp [status]
  have frame : m.All fun l a t _ => m.frame l a t := fun _ _ _ x e => (b.effects x e).frame
  have out : m.All fun l a t _ => m.value l a t ∧ m.frame l a t :=
    fun _ _ _ x e => ⟨(b.effects x e).value,(b.effects x e).frame⟩
  have rollback : m.All fun l a t _ => m.result t ≠ some 0 →
      ∀ v, ¬ ((m.buffers l a).scratch p).Contains v → m.after t v = m.before a v := by
    intro l a t x e fail v hv
    exact (b.effects x e).frame v hv fun ok => False.elim (fail
      ((b.effects x e).result.trans (congrArg some ((successful _).mp ok))))
  have abi : m.All fun l a t _ => m.abi l a t := fun _ _ _ x e => (b.effects x e).abi
  have effects := And.intro callee (And.intro scope abi)
  have footprint := And.intro scope frame
  have timing : ∀ timing env, m.publicTrace (timed timing env) := by
    intro timing env l a t a' t' x y e e' c k w
    exact congrArg (timed timing env) (b.trace l a t a' t' x y e e' c k w)
  have disclosure := And.intro st (And.intro out scope)
  exact ⟨st,cap,out,⟨out,b.trace⟩,rollback,out,footprint,⟨footprint,effects⟩,
    ⟨progress,effects⟩,effects,effects,effects,effects,callee,⟨direct_target_after_slide _,abi⟩,
    ⟨footprint,effects⟩,effects,progress,⟨progress,effects⟩,disclosure,b.trace,b.trace,timing,
    disclosure,timing,effects,⟨rollback,effects⟩,effects,effects⟩

end Quic.StateSize.Registered
