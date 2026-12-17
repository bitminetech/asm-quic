import Reference.QuicShellBind

namespace Quic.ShellBind
open Quic.ShellSockaddr (Family OS)
open Quic.ShellSend (Peer)

/-- Only non-consuming operations on this particular handle may be
    interposed between acquisition and the final transfer. -/
def Borrow (os : OS) (fd : Word) : Request → Prop
  | .fcntl q => os = .macos ∧ ShellFcntl.Permitted ⟨fd,none,none⟩ q
  | .ioctl h _ _ => os = .windows ∧ h = fd
  | .reset (.control h _ _) => os = .windows ∧ h = fd ∧
      Winsock.Permitted .reset ⟨1,some fd,none⟩ h
  | .option h _ _ _ | .bind h _ | .name h _ _ => h = fd
  | _ => False

inductive Held (os : OS) (fd : Word) : Attempt → Prop where
  | publish : Held os fd ⟨[],.bound fd⟩
  | release : Held os fd ⟨.close fd :: cleanup os,.retired fd⟩
  | use {r a} (permitted : Borrow os fd r) (tail : Held os fd a) :
      Held os fd (a.before r)

def Started (os : OS) (w : Input) (e : Replies) (a : Attempt) :=
  ∃ tail : Attempt, a = tail.before (socket os w.address.family) ∧
    match e.socket with
    | none => tail = ⟨cleanup os,.socketFailed⟩
    | some fd => validHandle os fd ∧ fd ∉ w.sockets ∧ Held os fd tail

def Ownership (os : OS) (w : Input) (e : Replies) (a : Attempt) :=
  if w.sockets.length ≥ 4 then a = ⟨[],.full⟩
  else if os = .windows then
    ∃ tail : Attempt, a = tail.before (.startup (Winsock.request .startup 0)) ∧
      if e.startup = 0 then Started os w e tail else tail = ⟨[],.startupFailed⟩
  else Started os w e a

structure Obligations (os : OS) (w : Input) (e : Replies) : Prop where
  ownership : Ownership os w e (attempt os w e)
  capacity : (result os w e).status = 1 ↔ w.sockets.length ≥ 4
  sufficient : w.sockets.length < 4 → (result os w e).status = 0
  rollback : (result os w e).status ≠ 0 →
    (attempt os w e).calls = [] ∧ (result os w e).active = w.sockets ∧
    (result os w e).output = .unchanged
  active : let fds := (result os w e).active
           fds.length ≤ 4 ∧ fds.Nodup ∧ ∀ fd ∈ fds, validHandle os fd
  bound : (attempt os w e).calls.length ≤ 12

end Quic.ShellBind
