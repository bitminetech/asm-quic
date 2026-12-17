import Proofs.QuicConnFreeSent

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.StreamFree (shape Shape)

variable {l : Layout} {f : Fields} {ss : List Member} {es : List Effect}

def openEffects (f : Fields) : List Effect :=
  [.release f.tls] ++ f.sentBlocks ++ [.release f.token]

def pair (l : Layout) (f : Fields) (i : Nat) := spaceEffects l i (f.spaces i)

noncomputable def openOps (n : Nat) (f : Fields) (s : Shape) : List Action :=
  .enter :: .call .tls 0 f.tls s :: .inspect ::
    (sentOps n f (changeShape n s [.release f.tls]) ++
      [.call .token 0 f.token (changeShape n s ([.release f.tls] ++ f.sentBlocks)), .spaces])

noncomputable def pairOps (n : Nat) (f : Fields) (i : Nat) (s : Shape) : List Action :=
  [.call .tx i (f.spaces i).tx s,
    .call .rx i (f.spaces i).rx (changeShape n s [.release (f.spaces i).tx]), .clear i]

theorem open_clear (q : Nat) (f : Fields) : Effect.clear q ∉ openEffects f := by
  unfold openEffects Fields.sentBlocks
  split
  · simp
  · split <;> simp

theorem Execute.opening (r : Execute n h (openEffects f) k) (input : Input l h f ss) :
    Plan l n f .enter m (openOps n f (shape h)) (.tx 0) u := by
  unfold openEffects at r
  obtain ⟨_, _, both, token⟩ := r.split
  obtain ⟨_, _, tls, sent⟩ := both.split
  have limits := Layout.bounds input.directory.bounds
  have val := both.read (a := l.token) (w := 8)
    (Or.inr (by unfold Layout.token; omega))
    (fun q hit => (open_clear q f (List.mem_append_left _ hit)).elim)
  unfold openOps
  rw [tls.updated, both.updated]
  exact .cons .enter (.cons (tls.call (.tls input.fields.tls))
    (.cons (.inspect (tls.afterTLS input)) ((sent.sent l).append
      (.cons (token.call (.token (val.trans input.fields.token))) (.cons .spaces (.nil _ _))))))

def Prior (l : Layout) (i : Nat) (es : List Effect) : Prop :=
  ∀ q, Effect.clear q ∈ es → q + 8 ≤ l.ctx i

theorem prior_open (l : Layout) (f : Fields) : Prior l 0 (openEffects f) :=
  fun q hit => (open_clear q f hit).elim

theorem Prior.more (a : Prior l i es) (f : Fields) : Prior l (i+1) (es ++ pair l f i) := by
  intro q hit
  rcases List.mem_append.mp hit with left | right
  · have := a q left
    unfold Layout.ctx Layout.space at *
    omega
  · simp only [pair, spaceEffects, List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, false_or, Effect.clear.injEq, Layout.ctx, Layout.crx, Layout.space] at right
    unfold Layout.ctx Layout.space
    omega

theorem Execute.space (pre : Execute n h es k) (r : Execute n k (pair l f i) g)
    (input : Input l h f ss) (valid : i < 3) (prior : Prior l i es) :
    Plan l n f (.tx i) u (pairOps n f i (shape k)) (afterSpace i) v := by
  have limits := Layout.bounds input.directory.bounds
  obtain ⟨tx, rx⟩ := input.fields.spaces i valid
  have load {q : Nat} (lo : l.ctx i ≤ q) (hi : q ≤ l.crx i) :
      readLE u q 8 = readLE m q 8 := by
    apply pre.read (Or.inr ?_) (fun p hit => Or.inl (Nat.le_trans (prior p hit) lo))
    unfold Layout.ctx Layout.crx Layout.space at *
    omega
  have order : l.ctx i ≤ l.crx i := by unfold Layout.ctx Layout.crx; omega
  have send := (load (Nat.le_refl _) order).trans tx
  have recv := (load order (Nat.le_refl _)).trans rx
  obtain ⟨_, _, one, tail⟩ := Execute.split (left := [.release (f.spaces i).tx])
    (right := [.release (f.spaces i).rx, .clear (l.ctx i), .clear (l.crx i)]) r
  obtain ⟨_, _, two, done⟩ := Execute.split (left := [.release (f.spaces i).rx])
    (right := [.clear (l.ctx i), .clear (l.crx i)]) tail
  have same := pre.result.2.start
  have keep := one.read (a := l.crx i) (w := 8) (Or.inr
    (by unfold Layout.crx Layout.space; omega)) (by intro q hit; simp at hit)
  unfold pairOps
  rw [one.updated]
  exact .cons (one.call (.tx valid send)) (.cons (two.call (.rx valid (keep.trans recv)))
    (.cons (done.reset valid) (.nil _ _)))

end Quic.ConnFree
