import Proofs.QuicInitialDeriveMemory

namespace Quic.InitialDerive
open Quic.HkdfExtract (Addr within atByte plus inside)
open Quic.ExpandLabel (Reader Span collect collect_eq collect_size collect_split)
open Quic.DeriveKeys (subspan slice pos)
variable {lo prk tmp a : Addr} {size n depth i : Nat} {p : Args} {m t u : Reader}
  {done : List UInt8} {side : Side}

theorem beginFrame (h : ∀ a, ¬within lo size a → t a = m a) :
    Progress lo size p m t [] :=
  ⟨rfl,fun a ha _ => h a ha⟩

theorem Progress.keep (h : Progress lo size p m t done) (g : Buffers lo size p)
    (le : done.length ≤ 96) (frame : ∀ a, ¬within lo size a → u a = t a) :
    Progress lo size p m u done :=
  ⟨(collect_eq (fun _ hi => frame _ (g.output.away (Nat.lt_of_lt_of_le hi le)))).trans h.bytes,
    fun a ha hd => (frame _ ha).trans (h.frame a ha hd)⟩

theorem Progress.expand (h : Progress lo size p m t done) (g : Buffers lo size p)
    (le : done.length ≤ 96) (w : Workspace lo size prk tmp)
    (sub : ∀ b, within a depth b → within lo size b)
    (away : Span a depth prk 32) (seed : collect t prk 32 = initial (input p n m))
    (lit : collect m p.pool 60 = literals)
    (run : Quic.ExpandLabel.Post a depth (InitialDerive.expand p prk tmp side) t u) :
    Progress lo size p m u done ∧ collect u prk 32 = initial (input p n m) ∧
      collect u tmp 32 = secret (input p n m) side := by
  have args : Quic.ExpandLabel.input (InitialDerive.expand p prk tmp side) t =
      request (input p n m) side := by
    change Quic.ExpandLabel.Input.mk (collect t prk 32) (collect t (atByte p.pool side.offset) 9) [] 32 = _
    rw [seed,label (h.pool g le lit) side]
    rfl
  refine ⟨h.keep g le ?_,(collect_eq ?_).trans seed,?_⟩
  · intro b hb
    exact run.2 b (fun y => hb (sub _ y)) (fun y => hb (w.secret _ y))
  · exact fun i hi => run.2 _ (away.away hi) (w.separate i hi)
  · apply List.ext_getElem
    · rw [collect_size,secretSize]
    intro i hi hj
    have bound := hi
    rw [collect_size] at bound
    have eq := run.1 i bound
    rw [args] at eq
    change (secret (input p n m) side)[i]? = some (UInt8.ofBitVec (u (atByte tmp i))) at eq
    rw [getElem?_pos (secret (input p n m) side) i hj] at eq
    simpa only [collect,List.getElem_map,List.getElem_range] using (Option.some.inj eq).symm

theorem Progress.derive (h : Progress lo size p m t done) (g : Buffers lo size p)
    (atPos : done.length = side.start) (w : Workspace lo size prk tmp)
    (le : depth ≤ size) (away : Span lo depth prk 32)
    (seed : collect t prk 32 = initial (input p n m))
    (key : collect t tmp 32 = secret (input p n m) side)
    (run : Quic.DeriveKeys.Post lo depth (InitialDerive.derive p tmp side) t u) :
    Progress lo size p m u (done ++ keys (input p n m) side) ∧
      collect u prk 32 = initial (input p n m) := by
  have fit : side.start+48 ≤ 96 := by cases side <;> decide
  have loc := pos g.output.bound (show side.start < 96 by omega)
  have bytes := run.committed
  have frame := run.frame
  simp only [Quic.DeriveKeys.secret,InitialDerive.derive,key,Quic.DeriveKeys.length] at bytes frame
  refine ⟨⟨?_,?_⟩,(collect_eq ?_).trans seed⟩
  · rw [List.length_append,keysSize,collect_split,atPos,bytes]
    have prev : collect u p.dst done.length = done := by
      refine (collect_eq ?_).trans h.bytes
      intro i hi
      have ri := Nat.lt_of_lt_of_le hi (show done.length ≤ 96 by omega)
      apply frame _ (subspan le (g.output.away ri))
      rw [within,loc,pos g.output.bound ri]
      omega
    rw [← atPos,prev]
    rfl
  · intro b hb far
    rw [List.length_append,keysSize,within] at far
    refine (frame b (subspan le hb) ?_).trans (h.frame b hb ?_)
    · rw [within,loc]
      omega
    · unfold within
      omega
  · intro i hi
    apply frame _ (away.away hi)
    intro hit
    apply g.output.apart _ _ (w.key i hi)
    rw [within,loc] at hit
    unfold within
    omega

theorem finish (h : Progress lo size p m t
    (([] ++ keys (input p n m) .client) ++ keys (input p n m) .server)) :
    Post lo size p n m t := by
  rw [List.nil_append] at h
  exact h

#print axioms Progress.expand
#print axioms Progress.derive

end Quic.InitialDerive
