import Proofs.QuicShellBindBounds
import Expected.QuicShellBindNative

namespace Quic.ShellUDP.Bind
open Quic.ShellSockaddr (Family OS)
open Quic.ShellBind

inductive Point where
  | startup
  | socket
  | mode (fd : Word)
  | flag (fd : Word)
  | ioctl (fd : Word)
  | reset (fd : Word)
  | only (fd : Word)
  | recv (fd : Word)
  | send (fd : Word)
  | encode (fd : Word)
  | attach (fd : Word)
  | name (fd : Word)
  | publish (fd : Word)
  | copy (fd : Word)
  | close (fd : Word)
  | cleanup (fd : Option Word)
  | done (o : Outcome)

def first (os : OS) : Point := if os = .windows then .startup else .socket

def finalError : Option Word → Outcome
  | none => .socketFailed
  | some fd => .retired fd

def released (os : OS) (fd : Option Word) : Point :=
  if os = .windows then .cleanup fd else .done (finalError fd)

def tuning (f : Family) (fd : Word) : Point :=
  if f = .ipv6 then .only fd else .recv fd

def acquiredAt (os : OS) (f : Family) (fd : Word) : Point :=
  match os with
  | .linux => tuning f fd
  | .macos => .mode fd
  | .windows => .ioctl fd

/-- An instruction block contains exactly one provider call or one
    address conversion. The socket decision also controls the save
    of the freshly acquired handle. -/
inductive Hop (os : OS) (w : Input) (e : Replies) (o : Outcome) :
    Point → Query → Point → Prop where
  | startup (win : os = .windows) :
      Hop os w e o .startup (.provider (.startup (Winsock.request .startup 0)))
        (if e.startup ≠ 0 then .done .startupFailed else .socket)
  | absent (empty : e.socket = none) (out : o = .socketFailed) :
      Hop os w e o .socket (.provider (socket os w.address.family)) (released os none)
  | opened {fd} (got : e.socket = some fd) (out : o ≠ .socketFailed) :
      Hop os w e o .socket (.provider (socket os w.address.family))
        (acquiredAt os w.address.family fd)
  | mode (fd) (mac : os = .macos) :
      Hop os w e o (.mode fd) (.provider (.fcntl ⟨fd,4,4⟩))
        (if e.nonblock ≠ 0 then .close fd else .flag fd)
  | flag (fd) (mac : os = .macos) :
      Hop os w e o (.flag fd) (.provider (.fcntl ⟨fd,2,1⟩))
        (if e.cloexec ≠ 0 then .close fd else tuning w.address.family fd)
  | ioctl (fd) (win : os = .windows) :
      Hop os w e o (.ioctl fd) (.provider (.ioctl fd 0x8004667e 1))
        (if e.nonblock ≠ 0 then .close fd else .reset fd)
  | reset (fd) (win : os = .windows) :
      Hop os w e o (.reset fd) (.provider (.reset (Winsock.request .reset fd)))
        (tuning w.address.family fd)
  | only (fd) (ipv6 : w.address.family = .ipv6) :
      Hop os w e o (.only fd) (.provider (ShellBind.only os fd))
        (if e.only.setWidth 32 ≠ 0 then .close fd else .recv fd)
  | recv (fd) :
      Hop os w e o (.recv fd) (.provider (buffer os fd true)) (.send fd)
  | send (fd) :
      Hop os w e o (.send fd) (.provider (buffer os fd false)) (.encode fd)
  | encode (fd) : Hop os w e o (.encode fd) (.encode w.address) (.attach fd)
  | attach (fd) :
      Hop os w e o (.attach fd) (.provider (ShellBind.bind os fd w.address))
        (if e.bind.setWidth 32 ≠ 0 then .close fd else .name fd)
  | name (fd) :
      Hop os w e o (.name fd) (.provider (.name fd w.address.family 32))
        (if e.name.setWidth 32 ≠ 0 then .close fd else .publish fd)
  | publish (fd) :
      Hop os w e o (.publish fd) (.decode w.address.family (some w.sockets.length)) (.copy fd)
  | copy (fd) :
      Hop os w e o (.copy fd) (.decode w.address.family none) (.done (.bound fd))
  | close (fd) :
      Hop os w e o (.close fd) (.provider (.close fd)) (released os (some fd))
  | cleanup (fd) (win : os = .windows) :
      Hop os w e o (.cleanup fd) (.provider .cleanup) (.done (finalError fd))

inductive Route (os : OS) (w : Input) (e : Replies) (o : Outcome) :
    Point → List Query → Prop where
  | done : Route os w e o (.done o) []
  | next {u v q xs} (hop : Hop os w e o u q v) (tail : Route os w e o v xs) :
      Route os w e o u (q :: xs)

def Follows (os : OS) (w : Input) (e : Replies) (u : Point) (x : Attempt) :=
  Route os w e x.outcome u (script w x)

variable (os : OS) (w : Input) (e : Replies) (fd : Word)

theorem releaseRoute (v : Option Word) :
    Follows os w e (released os v) ⟨cleanup os,finalError v⟩ := by
  cases os <;> cases v
  all_goals first | exact Route.done | exact Route.next (.cleanup _ rfl) .done

theorem closeRoute : Follows os w e (.close fd) (retire os fd) := by
  exact Route.next (.close fd) (releaseRoute os w e (some fd))

theorem attachRoute : Follows os w e (.recv fd) (attach os w.address e fd) := by
  unfold attach
  refine Route.next (.recv fd) (.next (.send fd) (.next (.encode fd) (.next (.attach fd) ?_)))
  split
  · exact closeRoute os w e fd
  · refine Route.next (.name fd) ?_
    split
    · exact closeRoute os w e fd
    · exact Route.next (.publish fd) (.next (.copy fd) .done)

theorem optionsRoute :
    Follows os w e (tuning w.address.family fd) (options os w.address e fd) := by
  unfold options tuning
  split
  · rename_i ip
    refine Route.next (.only fd ip) ?_
    split
    · exact closeRoute os w e fd
    · exact attachRoute os w e fd
  · exact attachRoute os w e fd

theorem configureRoute :
    Follows os w e (acquiredAt os w.address.family fd) (configure os w.address e fd) := by
  cases os with
  | linux => exact optionsRoute .linux w e fd
  | macos =>
    simp only [configure,acquiredAt]
    refine Route.next (.mode fd rfl) ?_
    split
    · exact closeRoute .macos w e fd
    · refine Route.next (.flag fd rfl) ?_
      split
      · exact closeRoute .macos w e fd
      · exact optionsRoute .macos w e fd
  | windows =>
    simp only [configure,acquiredAt]
    refine Route.next (.ioctl fd rfl) ?_
    split
    · exact closeRoute .windows w e fd
    · exact Route.next (.reset fd rfl) (optionsRoute .windows w e fd)

theorem acquireRoute (grants : Allowed os w e) :
    Follows os w e .socket (acquire os w.address e) := by
  unfold acquire
  cases got : e.socket with
  | none => exact Route.next (.absent got rfl) (releaseRoute os w e none)
  | some fd =>
    have h := (configure_held os w.address e fd (grants.acquired _ got).1).1.terminal
    refine Route.next (.opened got ?_) (configureRoute os w e fd)
    change (configure os w.address e fd).outcome ≠ .socketFailed
    rcases h with h|h <;> rw [h] <;> intro bad <;> cases bad

theorem attemptRoute (grants : Allowed os w e) (room : w.sockets.length < 4) :
    Follows os w e (first os) (attempt os w e) := by
  unfold attempt first
  rw [if_neg (Nat.not_le.mpr room)]
  split
  · rename_i win
    refine Route.next (.startup win) ?_
    split
    · exact Route.done
    · exact acquireRoute os w e grants
  · exact acquireRoute os w e grants

end Quic.ShellUDP.Bind
