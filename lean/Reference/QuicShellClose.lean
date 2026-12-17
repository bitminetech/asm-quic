import Init

/- Synchronous shutdown of an exclusively owned UDP context.
   Native contracts and resource ownership are pinned in docs/formal/quic-shell-close.md. -/
namespace Quic.ShellClose

abbrev Word := BitVec 64

inductive OS where
  | linux | macos | windows
  deriving DecidableEq

inductive Request where
  | close (fd : Word)
  | cleanup
  deriving DecidableEq

structure Resources where
  sockets : List Word
  starts : Nat

def Permitted (os : OS) (w : Resources) :=
  w.sockets.length ≤ 4 ∧ w.sockets.Nodup ∧
  w.starts = (if os = .windows then w.sockets.length else 0) ∧
  ∀ fd ∈ w.sockets, if os = .windows then fd ≠ -1 else fd.toNat < 2^31

def requests (os : OS) (fds : List Word) : List Request :=
  fds.flatMap fun fd => if os = .windows then [.close fd,.cleanup] else [.close fd]

/-- A raw return register. For a native int only bits 0 through 31 are defined. -/
def Allowed (os : OS) (v : Word) : Prop :=
  if os = .linux then v = 0 ∨ 2^64 - 4095 ≤ v.toNat
  else v.setWidth 32 = 0 ∨ v.setWidth 32 = -1

structure Answers where
  close : Word
  cleanup : Word

def Answers.Valid (os : OS) (a : Answers) :=
  Allowed os a.close ∧ (os = .windows → Allowed os a.cleanup)

structure Record where
  fd : Word
  close : Word
  cleanup : Option (BitVec 32)
  deriving DecidableEq

def record (os : OS) (fd : Word) (a : Answers) : Record :=
  ⟨fd, if os = .linux then a.close else (a.close.setWidth 32).zeroExtend 64,
    if os = .windows then some (a.cleanup.setWidth 32) else none⟩

/-- A nonzero result requires reconciliation by the caller. It is never
    evidence that the old descriptor may be reused for another close. -/
structure Handoff where
  report : Record
  unresolvedSocket : Bool
  unresolvedStart : Bool
  deriving DecidableEq

def handoff (r : Record) : Handoff :=
  ⟨r,r.close != 0,r.cleanup.any (· != 0)⟩

structure Result where
  status : Word
  active : Resources
  retired : List Handoff

def result (os : OS) (w : Resources) (answers : List Answers) : Result :=
  ⟨0,⟨[],0⟩,List.zipWith (fun fd a => handoff (record os fd a)) w.sockets answers⟩

end Quic.ShellClose
