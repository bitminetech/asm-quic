import Proofs.QuicShellReceivePlan
import Proofs.QuicShellReceiveReference

namespace Quic.ShellUDP.Receive
open Quic.ShellReceive (Input Replies attempts request drain)
open Quic.Put24.Contract (Profile)

variable {a : Profile} {p : Key} {m : Model a}

theorem enterBound (g : Geometry .receive a p) (ok : 24 ≤ p.extent)
    (i n : Nat) (count : n ≤ 4) (outer : Bool) : Bound a p (enter a p i n outer) 15 := by
  unfold enter
  split
  · split
    · exact (testBound g).append ((selectBound g i (by omega)).append (roomBound g ok))
    · exact ((testBound g).append (Bound.nil (n := 0))).weaken (by decide)
  · exact (roomBound g ok).weaken (by decide)

theorem attemptBound (g : Geometry .receive a p) (k : Nat) (t : Turn)
    (ok : t.off+2112 ≤ p.extent) : Bound a p (attempt a p k t) 36 := by
  have pre := ((prepareBound g).append (providerBound g
    (.recvfrom k t.off (request (platform a) t.fd)))).append (resultBound g)
  unfold attempt
  cases t.outcome with
  | none => exact (pre.append (failedBound g)).weaken (by decide)
  | some v =>
    have child : Bound a p [.native none .adapter (.decode t.off v.1)] 1 :=
      ⟨by simp [Action.safe],by simp⟩
    have body := ((publishBound g t.off (by omega)).append (decodeBound g)).append child
    exact (pre.append (body.append (backBound g))).weaken (by decide)

theorem drain_room (extent : Nat) (env : Replies) (k i off : Nat) (fds : List Word) :
    ∀ t ∈ (drain extent env k i off fds).map turn, t.off+2112 ≤ extent := by
  induction k, i, off, fds using drain.induct extent env with
  | case1 => simp [drain]
  | case2 _ _ _ _ _ h hr ih =>
    rw [drain]
    simp only [h,↓reduceDIte,hr,List.map_cons,List.forall_mem_cons]
    exact ⟨h,ih⟩
  | case3 _ _ _ _ _ h d hr ih =>
    rw [drain]
    simp only [h,↓reduceDIte,hr,List.map_cons,List.forall_mem_cons]
    exact ⟨h,ih⟩
  | case4 _ _ _ _ _ h => simp [drain,h]

theorem loopBound (g : Geometry .receive a p) (ok : 24 ≤ p.extent)
    (n : Nat) (count : n ≤ 4) (k i : Nat) (outer : Bool) (ts : List Turn)
    (fit : ∀ t ∈ ts, t.off+2112 ≤ p.extent) :
    Bound a p (loop a p n k i outer ts) (31 + 51 * ts.length) := by
  induction ts generalizing k i outer with
  | nil => exact (enterBound g ok i n count outer).append (finishBound g)
  | cons t ts ih =>
    have pre := (enterBound g ok i n count outer).append (attemptBound g k t (fit t (.head _)))
    have tail := ih (k+1) (if t.outcome.isSome then i else i+1) t.outcome.isNone
      (fun x hx => fit x (.tail _ hx))
    exact (pre.append tail).weaken (by simp only [List.length_cons];omega)

theorem within (eq : m.plan = plan a) (g : Geometry .receive a p) {w : Input}
    (ok : w.Valid (platform a) p.extent) (env : Replies) : m.Within p w env := by
  obtain ⟨fit,aligned,_⟩ := ShellReceive.result_bound ok env
  obtain ⟨count,_,_,lo,_,_,space⟩ := ok
  have path := (beginBound g).append
    (loopBound g (by omega) w.sockets.length count 0 0 true (turns p w env)
      (drain_room p.extent env 0 0 (w.offset+w.used) w.sockets))
  have bound : Bound a p (m.actions p w env) (17 + (31 + 51 * (turns p w env).length)) := by
    unfold Model.actions
    rw [eq]
    exact path
  refine ⟨g,bound.safe,?_,fit,aligned⟩
  have h := bound.length
  simp only [turns,List.length_map,attempts] at h ⊢
  have k := (ShellReceive.drain_bound p.extent env 0 0 (w.offset+w.used) w.sockets space).2.2
  omega

end Quic.ShellUDP.Receive
