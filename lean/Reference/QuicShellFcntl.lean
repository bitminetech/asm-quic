import Init

namespace Quic.ShellFcntl

structure Request where
  fd : BitVec 64
  command : BitVec 64
  value : BitVec 64
  deriving DecidableEq

structure Resources where
  socket : BitVec 64
  nonblocking : Option Bool
  closeOnExec : Option Bool

def Permitted (w : Resources) (r : Request) :=
  w.socket = r.fd ∧ r.fd.toNat < 2^31 ∧
    ((r.command = 4 ∧ r.value = 4) ∨ (r.command = 2 ∧ r.value = 1))

def Allowed (code : BitVec 32) := code = 0 ∨ code = -1

/-- Only successful completion establishes the requested descriptor property. -/
def effect (r : Request) (w : Resources) (code : BitVec 32) : Resources :=
  let known := if code = 0 then some true else none
  if r.command = 4 then {w with nonblocking := known} else {w with closeOnExec := known}

structure Result where
  status : BitVec 64
  output : BitVec 64
  resources : Resources

def result (r : Request) (w : Resources) (code : BitVec 32) : Result :=
  ⟨0,code.zeroExtend 64,effect r w code⟩

end Quic.ShellFcntl
