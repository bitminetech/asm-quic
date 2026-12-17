import Proofs.QuicShellClockPlan
import Proofs.QuicShellTime

namespace Quic.ShellTime.Clock
open Quic.Put24.Contract (Profile Load)
open Quic.ShellClock (Bytes Tick Sample Random)

variable {a : Profile} (m : Model .clock a) (p : Key) (s : m.CPU)

def Block (c : Command) (xs : List Action) (next : m.CPU → Prop) :=
  ∀ cs ys post, (∀ t, next t → Executes (m.engine p) p.ret t cs ys post) →
    Executes (m.engine p) p.ret s (c :: cs) (xs ++ ys) post

def Exit (value : Option Tick) (t : m.CPU) :=
  m.abi s t ∧ m.frame p s t ∧ m.status t = some (if value.isSome then 0 else 9) ∧
    ∀ tick, value = some tick → m.Stored p t tick

structure Points (S : Type) where
  failed : S → Prop
  first : Word → S → Prop
  second : Word → Word → S → Prop
  filling : Word → Word → Bytes → S → Prop

def check (bad : m.CPU → Prop) (success : Word → m.CPU → Prop) :
    Option Word → m.CPU → Prop
  | none => bad
  | some v => success v

def readPlan (a : Profile) (p : Key) (off n : Nat) :=
  askPlan p a ++ givePlan p (.entropy off n) a ++ checkPlan p a

structure Flow (v : Points m.CPU) : Prop where
  mono : ∀ sample : Monotonic (platform a),
    Block m p s ⟨.monotonic,sample.answer⟩ (beginPlan p a ++ monoPlan p a ++ monoTestPlan p a)
      (check m v.failed v.first sample.read)
  wall : ∀ now u, v.first now u → ∀ sample : Wall (platform a),
    Block m p u ⟨.wall,sample.answer⟩ (wallSetupPlan p a ++ wallPlan p a ++ wallTestPlan p a)
      (check m v.failed (v.second now) sample.read)
  setup : ∀ now unix u, v.second now unix u → ∃ t,
    Segment (m.engine p) p.ret u (randomSetupPlan p a) t ∧ v.filling now unix [] t
  failedRead : ∀ now unix xs n u, v.filling now unix xs u → xs.length + n = 32 → 0 < n →
    (platform a ≠ .linux → xs = []) →
    ∀ code : Word, (match platform a with
      | .linux => code = 0 ∨ 2^64 - 4095 ≤ code.toNat
      | .macos => code.setWidth 32 = -1
      | .windows => code.setWidth 32 ≠ 0) →
    Block m p u ⟨.entropy (32-n) n,.failure code⟩ (readPlan a p (32-n) n) v.failed
  read : ∀ now unix xs n u, v.filling now unix xs u → xs.length + n = 32 → 0 < n →
    (platform a ≠ .linux → xs = []) →
    ∀ bytes : Bytes, 0 < bytes.length → bytes.length ≤ n →
      (bytes.length < n → platform a = .linux) →
    Block m p u ⟨.entropy (32-n) n,.delivered bytes⟩
      (readPlan a p (32-n) n ++ nextReadPlan p a) (v.filling now unix (xs ++ bytes))
  success : ∀ now unix xs u, v.filling now unix xs u → xs.length = 32 →
    Executes (m.engine p) p.ret u [] (okPath a p) (Exit m p s (some ⟨now,unix,xs⟩))
  failure : ∀ u, v.failed u →
    Executes (m.engine p) p.ret u [] (failPath a p) (Exit m p s none)

variable {m p s} {v : Points m.CPU}

def tick (now unix : Word) (xs : Bytes) (result : Option Bytes) :=
  result.map (fun ys => Tick.mk now unix (xs ++ ys))

theorem Flow.fill (f : Flow m p s v) (now unix : Word) {n : Nat}
    (r : Random (platform a) n) (xs : Bytes) (u : m.CPU)
    (h : v.filling now unix xs u) (bound : xs.length + n = 32) (pos : 0 < n)
    (start : platform a ≠ .linux → xs = []) :
    Executes (m.engine p) p.ret u (entropy r) (randomPath a p ((entropy r).map Command.expose))
      (Exit m p s (tick now unix xs r.data)) := by
  generalize eq : platform a = os at r
  induction r generalizing xs u with
  | failed code err =>
    subst eq
    exact f.failedRead now unix xs _ u h bound pos start code err [] (failPath a p) _
      (fun t ht => f.failure t ht)
  | complete bytes full =>
    subst eq
    have hread := f.read now unix xs _ u h bound pos start bytes (by omega) (by omega) (by omega)
    simp only [entropy,List.map_cons,List.map_nil,Command.expose,Answer.expose,randomPath,
      Random.data,tick,Option.map_some]
    rw [← List.append_assoc]
    exact hread [] (okPath a p) _ (fun t ht => f.success now unix _ t ht
      (by rw [List.length_append,full,bound]))
  | partialRead bytes progress short rest ih =>
    have hread := f.read now unix xs _ u h bound pos start bytes progress (by omega) (fun _ => eq)
    simp only [entropy,List.map_cons,Command.expose,Answer.expose,randomPath,Random.data]
    rw [← List.append_assoc]
    apply hread
    intro t ht
    have tail := ih (xs ++ bytes) t ht (by rw [List.length_append];omega) (by omega)
      (fun bad => False.elim (bad eq)) eq
    simpa only [tick,Option.map_map,Function.comp_def,List.append_assoc] using tail

theorem Flow.run (f : Flow m p s v) (sample : Sample (platform a)) :
    Executes (m.engine p) p.ret s (clockScript sample)
      (plan a p 0 ((clockScript sample).map Command.expose))
      (Exit m p s (ShellClock.result sample)) := by
  unfold clockScript ShellClock.result
  simp only [List.map_cons,plan]
  apply f.mono
  intro u hu
  cases h : sample.mono.read with
  | none =>
    rw [h] at hu
    exact f.failure u hu
  | some now =>
    rw [h] at hu
    simp only [List.map_cons,afterMono]
    apply f.wall now u hu
    intro t ht
    cases j : sample.wall.read with
    | none =>
      rw [j] at ht
      exact f.failure t ht
    | some unix =>
      rw [j] at ht
      obtain ⟨z,pre,hz⟩ := f.setup now unix t ht
      have nonempty : ∀ {os n} (r : Random os n),
          afterWall a p ((entropy r).map Command.expose) =
            randomSetupPlan p a ++ randomPath a p ((entropy r).map Command.expose) := by
        intro os n r
        cases r <;> rfl
      rw [nonempty]
      apply pre.thenRun
      have tail := f.fill now unix sample.random [] z hz rfl (by decide) (fun _ => rfl)
      cases hr : sample.random.data <;> rw [hr] at tail <;> exact tail

theorem Flow.total (planEq : m.plan = plan a)
    (proof : ∀ l p s, m.loaded l p s → Geometry .clock a p ∧ ∃ v, Flow m p s v) :
    m.Total := by
  intro l p s w entry
  obtain ⟨g,v,f⟩ := proof l p s entry.1
  refine ⟨within planEq g w,?_⟩
  cases w with
  | clock sample =>
    unfold Model.actions
    rw [planEq]
    apply (f.run sample).mono
    intro t h
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
    change ShellClock.status sample ≠ 0 → ShellClock.result sample = none
    unfold ShellClock.status
    cases ShellClock.result sample <;> simp

end Quic.ShellTime.Clock
