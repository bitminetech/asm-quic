import Init

/- Windows 10 synchronous Winsock profile, pinned in docs/formal/windows-winsock.md.
   One call lends the provider temporary storage. The provider cannot retain it. -/
namespace Quic.Winsock

inductive Service where
  | startup
  | reset
  deriving DecidableEq

/-- Observable resources of this caller. A successful startup transfers a
    cleanup obligation. An ioctl only changes knowledge of the option. -/
structure Resources where
  references : Nat
  socket : Option (BitVec 64)
  suppress : Option Bool
  deriving DecidableEq

inductive Request where
  | startup (version : BitVec 16)
  | control (socket : BitVec 64) (code input : BitVec 32)
  deriving DecidableEq

def request (op : Service) (fd : BitVec 64) : Request :=
  match op with
  | .startup => .startup 0x0202
  | .reset => .control fd 0x9800000c 0

def Permitted (op : Service) (r : Resources) (fd : BitVec 64) : Prop :=
  match op with
  | .startup => True
  | .reset => 0 < r.references ∧ r.socket = some fd ∧ fd ≠ -1

def Allowed (op : Service) (code : BitVec 32) : Prop :=
  match op with
  | .startup => True
  | .reset => code = 0 ∨ code = -1

structure Result where
  status : BitVec 64
  output : Option (BitVec 64)
  resources : Resources
  deriving DecidableEq

def result (op : Service) (before : Resources) (code : BitVec 32) : Result :=
  match op with
  | .startup =>
    ⟨code.zeroExtend 64, none,
      if code = 0 then { before with references := before.references + 1 } else before⟩
  | .reset => ⟨0, some (code.zeroExtend 64),
      { before with suppress := if code = 0 then some true else none }⟩

/-- Transition at the library API. The socket is borrowed, never closed.
    A rejected control is not evidence about the socket's current option. -/
def effect (q : Request) (before : Resources) (code : BitVec 32) : Resources :=
  match q with
  | .startup _ => { before with references := before.references + if code = 0 then 1 else 0 }
  | .control _ _ _ => { before with suppress := if code = 0 then some true else none }

end Quic.Winsock
