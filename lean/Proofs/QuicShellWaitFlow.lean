import Proofs.QuicShellWaitPlan
import Proofs.QuicShellTimeTotal

namespace Quic.ShellTime.Wait
open Quic.Put24.Contract (Load Profile)
open Quic.ShellWait (Resources Permitted delay millis)

variable {a : Profile} (m : Model .wait a) (p : Key) (s : m.CPU)

structure Inputs (w : Resources) : Prop where
  permitted : Permitted (platform a) w
  deadline : m.wordAt s p.deadline = some w.deadline
  count : m.wordAt s (p.arg+8) = some (BitVec.ofNat 64 w.sockets.length)
  slot : ∀ i (hi : i < w.sockets.length),
    m.wordAt s (plus p.arg (16 + 40*i)) = some w.sockets[i]

def Block (c : Command) (xs : List Action) (next : m.CPU → Prop) :=
  ∀ cs ys post, (∀ t, next t → Executes (m.engine p) p.ret t cs ys post) →
    Executes (m.engine p) p.ret s (c :: cs) (xs ++ ys) post

def Exit (t : m.CPU) :=
  m.abi s t ∧ m.frame p s t ∧ m.status t = some 0

structure Points (os : OS) (S : Type) where
  time : Monotonic os → S → Prop
  loop : Nat → Nat → S → Prop
  ready : Nat → S → Prop
  done : S → Prop

def requests (a : Profile) (p : Key) : List Command → List Action
  | [] => []
  | c :: cs => dispatch a p c.query (cs.map Command.expose)

structure Flow (w : Resources) (v : Points (platform a) m.CPU) : Prop where
  mono : ∀ sample : Monotonic (platform a),
    Block m p s ⟨.monotonic,sample.answer⟩ (beginPlan p a ++ monoPlan p a ++ monoTestPlan p a)
      (fun t => if sample.read.isSome then v.time sample t else v.done t)
  duration : ∀ sample now u, v.time sample u → sample.read = some now →
    ∃ t, Segment (m.engine p) p.ret u (durationPath a p w.deadline now) t ∧
      v.loop (delay w.deadline now) 0 t
  slot : ∀ us i u, v.loop us i u → i < w.sockets.length →
    ∃ t, Segment (m.engine p) p.ret u (testPlan p a ++ slotPlan p i a) t ∧ v.loop us (i+1) t
  stop : ∀ us u, v.loop us w.sockets.length u →
    ∃ t, Segment (m.engine p) p.ret u (testPlan p a ++ emptyPlan p a) t ∧ v.ready us t
  poll : ∀ us u, v.ready us u → us ≤ 60000000 → ∀ reply,
    let cs := pollScript (platform a) w.sockets us reply
    Executes (m.engine p) p.ret u cs (requests a p cs) (Exit m p s)
  finish : ∀ u, v.done u →
    Executes (m.engine p) p.ret u [] (finishPath a p) (Exit m p s)

variable {m p s} {w : Resources} {v : Points (platform a) m.CPU}

theorem Flow.fill (f : Flow m p s w v) (us : Nat) (u) (start : v.loop us 0 u)
    (i : Nat) (hi : i ≤ w.sockets.length) :
    ∃ t, Segment (m.engine p) p.ret u (iterations a p i) t ∧ v.loop us i t := by
  induction i with
  | zero => exact ⟨u,.nil _,start⟩
  | succ i ih =>
    obtain ⟨x,pre,h⟩ := ih (by omega)
    obtain ⟨y,step,k⟩ := f.slot us i x h hi
    rw [iterations,List.append_assoc]
    exact ⟨y,pre.append step,k⟩

theorem micros_eq {os} (sample : Monotonic os) {now} (eq : sample.read = some now) :
    micros os sample.answer.expose = now := by
  cases sample <;> simp [Monotonic.read] at eq
  all_goals try split at eq
  all_goals simp_all [micros,Monotonic.answer,Answer.expose]

theorem pollPath (p : Key) (a : Profile) (d now : Word) (fds : List Word)
    (hi : fds.length ≤ 4) (us reply) :
    let cs := pollScript (platform a) fds us reply
    afterMono a p d now (cs.map Command.expose) =
      durationPath a p d now ++ iterations a p fds.length ++ testPlan p a ++ emptyPlan p a ++
      requests a p cs := by
  unfold pollScript ShellWait.schedule
  cases ho : platform a <;> simp only [List.map_cons,List.map_nil,waitQuery,
    Command.expose,afterMono,requests,sockets,Nat.min_eq_left hi]
  cases fds with
  | nil => rfl
  | cons fd rest =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,if_false]
    by_cases h : reply.setWidth 32 = -1 <;>
      simp only [h,if_pos,if_neg,List.map_cons,List.map_nil,waitQuery,Command.expose,
        afterMono,sockets,Nat.min_eq_left hi,requests]

theorem Flow.run (f : Flow m p s w v) (entry : Inputs m p s w)
    (sample : Monotonic (platform a)) (reply) :
    Executes (m.engine p) p.ret s (waitScript w sample reply)
      (plan a p w.deadline ((waitScript w sample reply).map Command.expose))
      (Exit m p s) := by
  unfold waitScript
  simp only [List.map_cons,plan]
  apply f.mono
  intro u h
  cases eq : sample.read with
  | none =>
    rw [eq] at h
    exact f.finish u h
  | some now =>
    rw [eq] at h
    obtain ⟨x,pre,hx⟩ := f.duration sample now u h eq
    obtain ⟨y,loop,hy⟩ := f.fill _ x hx _ (Nat.le_refl _)
    obtain ⟨z,stop,hz⟩ := f.stop _ y hy
    have tail := f.poll _ z hz (Nat.min_le_left _ _) reply
    simp only [Command.expose,micros_eq sample eq]
    rw [pollPath p a _ _ _ entry.permitted.1, List.append_assoc _ (testPlan p a)]
    exact ((pre.append loop).append stop).thenRun tail

theorem Flow.total (planEq : m.plan = plan a)
    (proof : ∀ l p s, m.loaded l p s → Geometry .wait a p ∧
      ∀ w, Inputs m p s w → ∃ v, Flow m p s w v) : m.Total := by
  intro l p s i entry
  obtain ⟨g,paths⟩ := proof l p s entry.1
  refine ⟨within planEq g i,?_⟩
  cases i with
  | wait w sample reply =>
    have input : Inputs m p s w :=
      ⟨entry.2.1,entry.2.2.1,entry.2.2.2.1,entry.2.2.2.2⟩
    obtain ⟨v,f⟩ := paths w input
    unfold Model.actions
    rw [planEq]
    apply (f.run input sample reply).mono
    intro t h
    exact ⟨h.1,h.2.1,h.2.2,(by intro tick eq; cases eq),fun _ => rfl⟩

end Quic.ShellTime.Wait
