import Proofs.QuicShellClosePlan

namespace Quic.ShellClose.Model
open Quic.Put24.Contract (Profile Load)

variable {a : Profile} (m : Model a) (p : Key)

/-- All iterations preserve the size and all descriptor words. The next
    slot's write cannot overwrite an earlier report. -/
structure Keeps (i : Nat) (s t : m.CPU) : Prop where
  header : m.wordAt p t 0 = m.wordAt p s 0
  descriptor : ∀ j < 4, m.wordAt p t (16+40*j) = m.wordAt p s (16+40*j)
  earlier : ∀ j < i, m.wordAt p t (24+40*j) = m.wordAt p s (24+40*j)

structure Report (i : Nat) (x : Answers) (t : m.CPU) : Prop where
  valid : x.Valid (platform a)
  recorded : ∃ v, m.wordAt p t (24+40*i) = some v ∧ ∀ fd,
    record (platform a) fd x = record (platform a) fd ⟨v,v >>> 32⟩

structure Snapshot (w : Resources) (xs : List Answers) (s : m.CPU) : Prop where
  size : xs.length ≤ w.sockets.length
  header : m.wordAt p s 0 = some (BitVec.ofNat 64 p.extent)
  handles : ∀ i (hi : i < w.sockets.length), m.wordAt p s (16+40*i) = some w.sockets[i]
  reports : ∀ j (hj : j < xs.length), m.Report p j xs[j] s

structure Finish (w : Resources) (s : m.CPU) (inv : Nat → Nat → m.CPU → Prop) : Prop where
  done : ∀ u, inv w.sockets.length 0 u → ∃ t,
    Segment (m.engine p) p.ret u (endPlan p a) t ∧
    (m.engine p).pc t = some p.ret ∧ m.abi s t ∧ m.frame p w.sockets.length s t ∧
    m.status t = some 0 ∧ m.wordAt p t 8 = some 0 ∧ m.Keeps p w.sockets.length u t

/-- The continuation is arbitrary, including a continuation that inspects
    earlier reports. The item proof must handle every native completion. -/
structure Loop (w : Resources) (s : m.CPU) (inv : Nat → Nat → m.CPU → Prop) : Prop
    extends m.Finish p w s inv where
  start : ∃ t, Segment (m.engine p) p.ret s (headPlan p a) t ∧
    inv 0 w.sockets.length t ∧ m.Keeps p 0 s t
  item : ∀ i n u fd, i+n+1 = w.sockets.length → inv i (n+1) u →
    m.wordAt p u (16+40*i) = some fd →
    (if platform a = .windows then fd ≠ -1 else fd.toNat < 2^31) →
    ∀ ys (post : List Word → m.CPU → Prop),
    (∀ t x, inv (i+1) n t → m.Keeps p i u t → m.Report p i x t →
      Executes (platform a) (m.engine p) p.ret t ys
        (fun vs z => post (responses (platform a) [x] ++ vs) z)) →
    Executes (platform a) (m.engine p) p.ret u (onePlan p i fd a ++ ys) post

variable {m p} {s u t : m.CPU} {w : Resources} {xs : List Answers}
  {inv : Nat → Nat → m.CPU → Prop}

theorem Snapshot.keep (snap : m.Snapshot p w xs u) (bound : w.sockets.length ≤ 4)
    (k : m.Keeps p xs.length u t) : m.Snapshot p w xs t := by
  refine ⟨snap.size,k.header.trans snap.header,
    fun j hj => (k.descriptor j (by omega)).trans (snap.handles j hj),?_⟩
  intro j hj
  obtain ⟨ok,v,read,eq⟩ := snap.reports j hj
  exact ⟨ok,v,(k.earlier j hj).trans read,eq⟩

theorem Snapshot.push (snap : m.Snapshot p w xs t) {x}
    (size : xs.length < w.sockets.length) (r : m.Report p xs.length x t) :
    m.Snapshot p w (xs ++ [x]) t := by
  refine ⟨by simp; omega,snap.header,snap.handles,?_⟩
  intro j hj
  by_cases earlier : j < xs.length
  · rw [List.getElem_append_left earlier]
    exact snap.reports j earlier
  · have eq : j = xs.length := by simp only [List.length_append,List.length_singleton] at hj; omega
    subst j
    simpa using r

theorem Snapshot.complete (snap : m.Snapshot p w xs t) (size : xs.length = w.sockets.length)
    (ok : m.status t = some 0) (zero : m.wordAt p t 8 = some 0) :
    m.Output p w (responses (platform a) xs) t xs := by
  refine ⟨size,?_,rfl,ok,snap.header,zero,?_⟩
  · intro x mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact (snap.reports i hi).valid
  · intro i hi
    simp only [result,List.length_zipWith] at hi
    have hx : i < xs.length := by omega
    have hf : i < w.sockets.length := by omega
    obtain ⟨v,read,eq⟩ := (snap.reports i hx).recorded
    simp only [result,List.getElem_zipWith]
    exact ⟨snap.handles i hf,v,read,congrArg handoff (eq w.sockets[i])⟩

private theorem responses_add (os : OS) (xs : List Answers) (x : Answers) (vs : List Word) :
    responses os xs ++ (responses os [x] ++ vs) = responses os (xs ++ [x]) ++ vs := by
  simp only [responses,List.flatMap_append,List.append_assoc]

theorem Loop.run (rule : m.Loop p w s inv) (valid : Permitted (platform a) w)
    (rest : List Word) (split : w.sockets.drop xs.length = rest)
    (snap : m.Snapshot p w xs u) (atLoop : inv xs.length rest.length u) :
    Executes (platform a) (m.engine p) p.ret u (loopPlan a p xs.length rest)
      (fun vs z => m.Post p s w (responses (platform a) xs ++ vs) z) := by
  induction rest generalizing xs u with
  | nil =>
    have size : xs.length = w.sockets.length := by
      have l := congrArg List.length split
      simp only [List.length_drop,List.length_nil] at l
      have := snap.size
      omega
    rw [size] at atLoop
    obtain ⟨t,path,pc,abi,frame,ok,zero,k⟩ := rule.done u atLoop
    rw [← size] at k
    rw [loopPlan,← List.append_nil (endPlan p a)]
    apply path.thenRun
    apply Executes.done pc
    simp only [List.append_nil]
    exact ⟨abi,frame,xs,(snap.keep valid.1 k).complete size ok zero⟩
  | cons fd rest ih =>
    have l := congrArg List.length split
    simp only [List.length_drop,List.length_cons] at l
    have inRange : xs.length < w.sockets.length := by omega
    have eq : w.sockets[xs.length] = fd := by
      have front := congrArg List.head? split
      simpa only [List.head?_drop,List.getElem?_eq_getElem inRange,List.head?_cons,
        Option.some.injEq] using front
    have mem : fd ∈ w.sockets := eq ▸ List.getElem_mem inRange
    rw [loopPlan]
    apply rule.item xs.length rest.length u fd (by omega) atLoop
      ((snap.handles _ inRange).trans (congrArg some eq)) (valid.2.2.2 fd mem)
    intro t x next keep out
    have new := (snap.keep valid.1 keep).push inRange out
    have tail : w.sockets.drop (xs ++ [x]).length = rest := by
      simp only [List.length_append,List.length_singleton,← List.drop_drop,split]
      rfl
    have step := ih tail new (by simpa using next)
    simp only [List.length_append,List.length_singleton] at step
    exact step.mono fun vs z h => by rw [responses_add]; exact h

theorem Loop.total (hp : m.plan = Quic.ShellClose.plan a)
    (verify : ∀ l p s w, m.Entry l p s w → Geometry a p ∧ ∃ inv, m.Loop p w s inv) :
    m.Total := by
  intro l p s w e
  obtain ⟨g,inv,rule⟩ := verify l p s w e
  obtain ⟨u,path,next,k⟩ := rule.start
  have snap : m.Snapshot p w [] s :=
    ⟨Nat.zero_le _,e.header,e.handles,fun j hj => by simp at hj⟩
  refine ⟨Model.within hp g e.permitted,?_⟩
  rw [hp,Quic.ShellClose.plan]
  exact path.thenRun (rule.run e.permitted w.sockets rfl (snap.keep e.permitted.1 k) next)

end Quic.ShellClose.Model
