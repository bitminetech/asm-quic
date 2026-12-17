import Reference.QuicShellWait
import Reference.QuicShellClock

namespace Quic.ShellWait
open Quic.ShellTime

theorem duration (deadline now : Word) :
    delay deadline now ≤ 60000000 ∧ millis (delay deadline now) ≤ 60000 ∧
    delay deadline now ≤ millis (delay deadline now)*1000 ∧
    millis (delay deadline now)*1000 < delay deadline now + 1000 := by
  unfold delay millis
  omega

theorem elapsed (deadline now : Word) (expired : deadline ≤ now) :
    delay deadline now = 0 := by
  have le : deadline.toNat ≤ now.toNat := expired
  unfold delay
  omega

theorem waitBound {os} (w : Resources) (sample : Monotonic os) (reply : Word) :
    (requests w sample reply).length ≤ 3 := by
  unfold requests
  cases sample.read with
  | none => simp
  | some v =>
    cases os <;> simp [schedule]
    split <;> simp
    split <;> simp

end Quic.ShellWait

namespace Quic.ShellClock
open Quic.ShellTime

theorem Random.completeLength {os n} (r : Random os n) {xs : Bytes}
    (ok : r.data = some xs) : xs.length = n := by
  induction r generalizing xs with
  | failed => contradiction
  | complete bytes full =>
    cases ok
    exact full
  | partialRead bytes pos short rest ih =>
    simp only [Random.data] at ok
    cases hr : rest.data with
    | none => simp [hr] at ok
    | some ys =>
      rw [hr] at ok
      cases ok
      rw [List.length_append,ih hr];omega

theorem Random.requestBound {os n} (r : Random os n) (pos : 0 < n) :
    r.requests.length ≤ n := by
  induction r with
  | failed => exact pos
  | complete => exact pos
  | partialRead bytes progress short rest ih =>
    have tail := ih (by omega)
    simp only [Random.requests,List.length_cons]
    omega

theorem Random.allInBounds {os n} (r : Random os n) (pos : 0 < n) (fits : n ≤ 32) :
    ∀ q ∈ r.requests, ∃ off len, q = .entropy off len ∧ 0 < len ∧ off + len = 32 := by
  induction r with
  | failed | complete =>
    intro q h
    simp only [Random.requests,List.mem_singleton] at h
    exact ⟨_,_,h,pos,by omega⟩
  | partialRead bytes progress short rest ih =>
    intro q h
    simp only [Random.requests,List.mem_cons] at h
    rcases h with h | h
    · exact ⟨_,_,h,pos,by omega⟩
    · exact ih (by omega) (by omega) q h

theorem tickSize {os} (s : Sample os) {t : Tick} (ok : result s = some t) :
    t.entropy.length = 32 := by
  unfold result at ok
  cases m : s.mono.read <;> simp [m] at ok
  cases w : s.wall.read <;> simp [w] at ok
  cases r : s.random.data <;> simp [r] at ok
  subst t
  exact s.random.completeLength r

theorem clockBound {os} (s : Sample os) : (requests s).length ≤ 34 := by
  have bound := s.random.requestBound (by decide)
  unfold requests
  cases s.mono.read <;> cases s.wall.read <;> simp <;> omega

end Quic.ShellClock
