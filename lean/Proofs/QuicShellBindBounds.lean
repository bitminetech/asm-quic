import Proofs.QuicShellBindPlan
import Proofs.QuicShellBindResources

namespace Quic.ShellUDP.Bind
open Quic.Put24.Contract (Profile)
open Quic.ShellSockaddr (Family)
open Quic.ShellBind (Input Replies Outcome Attempt Allowed Obligations attempt)

variable {a : Profile} {p : Key} {i : Nat}

theorem oneBound (g : Geometry .bind a p) (idx : i < 4)
    (f : Family) (o : Outcome) (q : Query) : Bound a p (one a p i f o q) 17 := by
  cases q with
  | encode v => exact (encodeBound g _).weaken (by decide)
  | decode b slot =>
    cases slot with
    | none => exact (copyBound g _).weaken (by decide)
    | some => exact (publishBound g i _ idx).weaken (by decide)
  | provider r =>
    cases r with
    | startup => exact (startupBound g _).weaken (by decide)
    | socket d k proto =>
      let q := Query.provider (.socket d k proto)
      have ask : Bound a p (if f = .ipv4 then socket4Plan p q a else socketPlan p q a) 16 := by
        split
        · exact socket4Bound g _
        · exact socketBound g _
      have save : Bound a p (if o = .socketFailed then [] else savedPlan p a) 1 := by
        split
        · exact .nil
        · exact savedBound g
      exact ask.append save
    | ioctl => exact (ioctlBound g _).weaken (by decide)
    | fcntl arg =>
      change Bound a p (if arg.command = 4 then modePlan p _ a else flagPlan p _ a) 17
      split
      · exact (modeBound g _).weaken (by decide)
      · exact (flagBound g _).weaken (by decide)
    | reset => exact (resetBound g _).weaken (by decide)
    | option fd level key v =>
      simp only [one]
      split
      · exact ((familyBound g).append (onlyBound g _)).weaken (by decide)
      · split
        · have fam : Bound a p (if f = .ipv4 then familyPlan p a else []) 3 := by
            split
            · exact familyBound g
            · exact .nil
          exact (fam.append (recvBound g _)).weaken (by decide)
        · exact (sendBound g _).weaken (by decide)
    | bind => exact (attachBound g _).weaken (by decide)
    | name => exact (nameBound g _).weaken (by decide)
    | close => exact (closeBound g _).weaken (by decide)
    | cleanup => exact (cleanupBound g _).weaken (by decide)

theorem seriesBound (g : Geometry .bind a p) (idx : i < 4)
    (f : Family) (o : Outcome) (qs : List Query) :
    Bound a p (qs.flatMap (one a p i f o)) (qs.length * 17) := by
  induction qs with
  | nil => exact .nil
  | cons q rest ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact (oneBound g idx f o q).append ih

theorem scriptBound (w : Input) (x : Attempt) :
    (script w x).length ≤ x.calls.length * 2 + 2 := by
  have le (rs : List ShellBind.Request) :
      (rs.flatMap (expand w.address)).length ≤ rs.length * 2 := by
    induction rs with
    | nil => exact Nat.le_refl _
    | cons r rs ih =>
      rw [List.flatMap_cons,List.length_cons,List.length_append]
      have short : (expand w.address r).length ≤ 2 := by cases r <;> exact Nat.le_of_ble_eq_true rfl
      omega
  unfold script
  rw [List.length_append]
  exact Nat.add_le_add (le _) (by cases x.outcome <;> exact Nat.le_of_ble_eq_true rfl)

theorem planBound (g : Geometry .bind a p) (w : Input) (env : Replies)
    (res : Obligations (platform a) w env) :
    let x := attempt (platform a) w env
    let qs := script w x
    Bound a p (plan a p w.sockets.length w.address.family qs x.outcome)
      (21+6+qs.length*17+2+15) := by
  intro x qs
  have init : Bound a p (if x.outcome = .full then [] else initializePlan p a) 6 := by
    split
    · exact .nil
    · exact initializeBound g
  have series : Bound a p (qs.flatMap (one a p w.sockets.length w.address.family x.outcome))
      (qs.length * 17) := by
    by_cases small : w.sockets.length < 4
    · exact seriesBound g small _ _ _
    · have full : x = ⟨[],.full⟩ := by
        simpa only [ShellBind.Ownership, if_pos (Nat.le_of_not_lt small)] using res.ownership
      unfold qs
      rw [full]
      exact .nil
  have last : Bound a p (finalStatus a p x.outcome) 2 := by
    cases x.outcome with
    | full => exact .nil
    | bound => exact successBound g
    | _ => exact (failureBound g).weaken (by decide)
  exact ((((beginBound g).append init).append series).append last).append (finishBound g)

theorem within {m : Model a} {w : Input} {env : Replies}
    (uses : m.plan = plan a) (g : Geometry .bind a p) (hw : w.Valid (platform a))
    (he : Allowed (platform a) w env) : m.Within p w env := by
  have res := ShellBind.obligations hw he
  have h := planBound g w env res
  refine ⟨g,?_,?_,res⟩
  · unfold Model.actions
    rw [uses]
    exact h.safe
  · unfold Model.actions
    rw [uses]
    let x := attempt (platform a) w env
    let qs := script w x
    have cap : x.calls.length ≤ 12 := res.bound
    have size : qs.length ≤ x.calls.length * 2 + 2 := scriptBound w x
    have len : (plan a p w.sockets.length w.address.family qs x.outcome).length ≤
        21+6+qs.length*17+2+15 := h.length
    change (plan a p w.sockets.length w.address.family qs x.outcome).length + 128 * qs.length ≤ _
    omega

end Quic.ShellUDP.Bind
