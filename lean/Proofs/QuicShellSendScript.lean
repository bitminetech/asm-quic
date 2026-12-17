import Expected.QuicShellSendScript
import Proofs.QuicShellSendReference

namespace Quic.ShellUDP.Send
open Quic.ShellSend (Input Row issue requests)
open Quic.ShellSockaddr (OS)

theorem effects (os : OS) (fds : List Word) (off : Nat) (rs : List Row) :
    (script os fds off rs).filterMap Query.effect = rs.filterMap (issue os fds) := by
  induction rs generalizing off with
  | nil => rfl
  | cons r rs ih =>
    rw [script,List.filterMap_append,ih,List.filterMap_cons]
    unfold calls issue
    cases r.body with
    | other => rfl
    | send d => dsimp only; cases fds[d.socket.toNat]? <;> rfl

theorem no_request (os : OS) (fds : List Word) (off : Nat) (r : Row)
    (h : choice os fds r = .skip ∨ choice os fds r = .unknown) :
    calls os fds off r = [] := by
  unfold calls
  unfold choice at h
  cases e : r.body with
  | other => rfl
  | send d =>
    rw [e] at h
    dsimp only at h ⊢
    cases get : fds[d.socket.toNat]? with
    | none => rfl
    | some fd => simp [get] at h

theorem script_length (os : OS) (fds : List Word) (off : Nat) (rs : List Row) :
    (script os fds off rs).length = 2 * (rs.filterMap (issue os fds)).length := by
  induction rs generalizing off with
  | nil => rfl
  | cons r rs ih =>
    rw [script,List.length_append,ih,List.filterMap_cons]
    unfold calls issue
    cases r.body with
    | other => simp
    | send d => dsimp only; cases fds[d.socket.toNat]? <;> simp <;> omega

end Quic.ShellUDP.Send
