import Proofs.QuicShellReceiveBounds
import Proofs.QuicShellReceiveTotal

namespace Quic.ShellUDP.Receive
open Quic.Put24.Contract (Load Profile)
open Quic.ShellReceive (Input Replies Attempt Reply Datagram attempts growth request drain)

variable {a : Profile} (m : Model a) (p : Key) (s : m.CPU) (w : Input) (env : Replies)

def Block (q : Query) (xs : List Action) (next : m.CPU → Prop) :=
  ∀ cs ys post, (∀ t, next t → Executes (m.engine p env) p.ret t cs ys post) →
    Executes (m.engine p env) p.ret s (q :: cs) (xs ++ ys) post

abbrev Prefix := List Attempt

structure Points (S : Type) where
  cursor : Prefix → Nat → Nat → Bool → S → Prop
  space : Prefix → Nat → Nat → Word → S → Prop
  reply : Prefix → Nat → Nat → Word → Reply → S → Prop
  decoded : Prefix → Nat → Nat → Word → Datagram → S → Prop

def extended (past : Prefix) (i off : Nat) (fd : Word) (r : Reply) :=
  past ++ [⟨i,fd,off,r⟩]

structure Flow (v : Points m.CPU) : Prop where
  start : ∃ t, Segment (m.engine p env) p.ret s (beginPlan p a) t ∧
    v.cursor [] 0 (w.offset+w.used) true t
  stop : ∀ past i off outer u, v.cursor past i off outer u →
    attempts p.extent w env = past → off = w.offset+w.used+growth past →
    ((outer = true ∧ i = w.sockets.length) ∨
      (i < w.sockets.length ∧ ¬ off+2112 ≤ p.extent)) →
    Executes (m.engine p env) p.ret u [] (enter a p i w.sockets.length outer ++ finishPlan p a)
      (m.Post p s w env)
  room : ∀ past i off outer u fd, v.cursor past i off outer u →
    w.sockets[i]? = some fd → off+2112 ≤ p.extent →
    ∃ t, Segment (m.engine p env) p.ret u (enter a p i w.sockets.length outer) t ∧
      v.space past i off fd t
  receive : ∀ past i off fd u k, v.space past i off fd u →
    let q := Query.recvfrom k off (request (platform a) fd)
    Block m p u env q (preparePlan p a ++ providerPlan p q a) (v.reply past i off fd (env k))
  failed : ∀ past i off fd u, v.reply past i off fd .error u →
    ∃ t, Segment (m.engine p env) p.ret u (resultPlan p a ++ failedPlan p a) t ∧
      v.cursor (extended past i off fd .error) (i+1) off true t
  success : ∀ past i off fd d u, v.reply past i off fd (.received d) u →
    let q := Query.decode off d.family
    Block m p u env q (resultPlan p a ++ publishPlan p off a ++ decodePlan p a ++
      [.native none .adapter q]) (v.decoded past i off fd d)
  back : ∀ past i off fd d u, v.decoded past i off fd d u →
    ∃ t, Segment (m.engine p env) p.ret u (backPlan p a) t ∧
      v.cursor (extended past i off fd (.received d)) i (off+d.size) false t

variable {m p s w env} {v : Points m.CPU}

theorem growth_extend (past : Prefix) (x : Attempt) :
    growth (past ++ [x]) = growth past + x.bytes := by
  induction past with
  | nil => simp [growth]
  | cons _ _ ih => simp only [List.cons_append,growth,ih,Nat.add_assoc]

theorem Flow.walk (f : Flow m p s w env v) (k i off : Nat) (fds : List Word)
    (past : Prefix) (outer : Bool) (u : m.CPU) (atPC : v.cursor past i off outer u)
    (index : i+fds.length = w.sockets.length) (rest : w.sockets.drop i = fds)
    (live : fds = [] → outer = true)
    (all : attempts p.extent w env = past ++ drain p.extent env k i off fds)
    (pos : off = w.offset+w.used+growth past) :
    let ts := (drain p.extent env k i off fds).map turn
    Executes (m.engine p env) p.ret u (script (platform a) k ts)
      (loop a p w.sockets.length k i outer ts) (m.Post p s w env) := by
  induction k,i,off,fds using drain.induct p.extent env generalizing past u outer with
  | case1 =>
    rw [drain,List.append_nil] at all
    rw [drain]
    exact f.stop _ _ _ _ _ atPC all pos (.inl ⟨live rfl,by simpa using index⟩)
  | case4 k i off fd ds h =>
    rw [drain] at all ⊢
    simp only [h,↓reduceDIte,List.append_nil] at all ⊢
    exact f.stop _ _ _ _ _ atPC all pos (.inr ⟨by simp at index;omega,h⟩)
  | case2 k i off fd ds h hr ih =>
    have hit : w.sockets[i]? = some fd := by
      have first : (w.sockets.drop i)[0]? = some fd := by rw [rest];rfl
      rw [List.getElem?_drop,Nat.add_zero] at first
      exact first
    obtain ⟨t,hd,space⟩ := f.room _ _ _ _ _ _ atPC hit h
    have call := f.receive _ _ _ _ _ k space
    rw [hr] at call
    rw [drain] at all ⊢
    simp only [h,↓reduceDIte,hr] at all
    simp only [h,↓reduceDIte,hr,List.map_cons,script,loop,attempt,turn,calls,Option.isNone_none,
      Option.isSome_none,Bool.false_eq_true,if_false,List.cons_append,List.nil_append]
    rw [List.append_assoc,List.append_assoc,List.append_assoc _ (resultPlan p a)]
    refine hd.thenRun (call _ _ _ ?_)
    intro z rep
    obtain ⟨t',failed,next⟩ := f.failed _ _ _ _ _ rep
    rw [← List.append_assoc]
    refine failed.thenRun (ih _ _ _ next (by simp at index;omega) ?_ (fun _ => rfl) ?_ ?_)
    · rw [← List.drop_drop,rest];rfl
    · simpa [extended] using all
    · simp [extended,growth_extend,Attempt.bytes,pos]
  | case3 k i off fd ds h d hr ih =>
    have hit : w.sockets[i]? = some fd := by
      have first : (w.sockets.drop i)[0]? = some fd := by rw [rest];rfl
      rw [List.getElem?_drop,Nat.add_zero] at first
      exact first
    obtain ⟨t,hd,space⟩ := f.room _ _ _ _ _ _ atPC hit h
    have call := f.receive _ _ _ _ _ k space
    rw [hr] at call
    rw [drain] at all ⊢
    simp only [h,↓reduceDIte,hr] at all
    simp only [h,↓reduceDIte,hr,List.map_cons,script,loop,attempt,turn,calls,Option.isNone_some,
      Option.isSome_some,if_true,List.cons_append,List.nil_append]
    simp only [List.append_assoc]
    refine hd.thenRun ?_
    rw [← List.append_assoc (preparePlan p a) (providerPlan _ _ _)]
    refine call _ _ _ ?_
    intro z rep
    have child := f.success _ _ _ _ _ _ rep
    rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
    refine child _ _ _ ?_
    intro y ok
    obtain ⟨t',back,next⟩ := f.back _ _ _ _ _ _ ok
    refine back.thenRun (ih _ _ _ next index rest (by simp) ?_ ?_)
    · simpa [extended] using all
    · simp [extended,growth_extend,Attempt.bytes,pos,Nat.add_assoc]

theorem Flow.total (plan_eq : m.plan = plan a)
    (run : ∀ l p s w env, m.Entry l p s w →
      Geometry .receive a p ∧ ∃ v, Flow m p s w env v) : m.Total := by
  intro l p s w env entry
  obtain ⟨g,v,f⟩ := run l p s w env entry
  obtain ⟨t,beginPath,first⟩ := f.start
  refine ⟨within plan_eq g entry.2.valid env,?_⟩
  unfold Model.actions
  rw [plan_eq]
  exact beginPath.thenRun
    (f.walk 0 0 (w.offset+w.used) w.sockets [] true t first (Nat.zero_add _) rfl
      (fun _ => rfl) rfl rfl)

end Quic.ShellUDP.Receive
