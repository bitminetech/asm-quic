import Expected.QuicShellWaitPlan

namespace Quic.ShellTime.Wait
open Quic.Baseline
open Quic.Put24.Contract (Profile)

structure Args where
  number : Word
  a0 : Word
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word

def arrayOffset : Profile → Nat
  | .linuxRV => 112
  | .linuxArm | .macosArm | .windowsArm => 96
  | .windowsX86 => 48
  | _ => 0

def arrayBase (a : Profile) (p : Key) := plus (p.frame .wait a) (arrayOffset a)
def timeout (a : Profile) (p : Key) := plus (p.frame .wait a) (arrayOffset a + 32)
def scratch (a : Profile) (p : Key) := plus (p.frame .wait a) (arrayOffset a + 48)

def linuxTime (a : Profile) : Word := if a = .linuxX86 then 228 else 113
def linuxPoll (a : Profile) : Word := if a = .linuxX86 then 271 else 73

def Row (os : OS) (word : Address → Word) (dword : Address → BitVec 32)
    (v fd : Word) :=
  if os = .windows then word v = fd ∧ dword (v+8) = 256
  else dword v = fd.setWidth 32 ∧ dword (v+4) = 1

def stride (os : OS) := if os = .windows then 16 else 8

def Rows (os : OS) (word : Address → Word) (dword : Address → BitVec 32)
    (base : Address) (fds : List Word) :=
  ∀ i (h : i < fds.length), Row os word dword (plus base (stride os*i)) fds[i]

def Arguments (a : Profile) (p : Key) (gate : Port) (x : Args)
    (word : Address → Word) (dword : Address → BitVec 32) : Query → Prop
  | .monotonic => match platform a with
    | .linux => gate = .kernel ∧ x.number = linuxTime a ∧ x.a0 = 1 ∧ x.a1 = scratch a p
    | .macos => gate = .first ∧ x.a0 = 6
    | .windows => False
  | .ppoll fds sec ns =>
    platform a = .linux ∧ gate = .kernel ∧ x.number = linuxPoll a ∧
    x.a0 = arrayBase a p ∧ x.a1 = BitVec.ofNat 64 fds.length ∧
    x.a2 = timeout a p ∧ x.a3 = 0 ∧ x.a4 = 8 ∧
    word x.a2 = BitVec.ofNat 64 sec ∧ word (x.a2+8) = BitVec.ofNat 64 ns ∧
    Rows .linux word dword x.a0 fds
  | .poll fds ms =>
    platform a = .macos ∧ gate = .second ∧
    x.a0 = arrayBase a p ∧ x.a1 = BitVec.ofNat 64 fds.length ∧
    x.a2 = BitVec.ofNat 64 ms ∧ Rows .macos word dword x.a0 fds
  | .wsaPoll fds ms =>
    platform a = .windows ∧ gate = .first ∧ fds ≠ [] ∧
    x.a0 = arrayBase a p ∧ x.a1 = BitVec.ofNat 64 fds.length ∧
    x.a2 = BitVec.ofNat 64 ms ∧ Rows .windows word dword x.a0 fds
  | .sleep ms => platform a = .windows ∧ gate = .second ∧ x.a0 = BitVec.ofNat 64 ms
  | _ => False

/-- A raw ppoll may also write the remaining timeout. Poll descriptors
    are private scratch and no reply bytes escape the call. -/
def array (a : Profile) (gate : Port) (x : Args) : Region :=
  match platform a with
  | .linux => if x.number = linuxTime a then ⟨x.a1,16⟩ else ⟨x.a0,8*x.a1.toNat⟩
  | .macos => if gate = .second then ⟨x.a0,8*x.a1.toNat⟩ else ⟨0,0⟩
  | .windows => if gate = .first then ⟨x.a0,16*x.a1.toNat⟩ else ⟨0,0⟩

def interval (a : Profile) (x : Args) : Region :=
  if platform a = .linux ∧ x.number = linuxPoll a then ⟨x.a2,16⟩ else ⟨0,0⟩

def touched (a : Profile) (gate : Port) (x : Args) (v : Address) :=
  (array a gate x).Contains v ∨ (interval a x).Contains v

def returned (os : OS) (v : Word) : Answer → Prop
  | .time _ => v = 0
  | .word value => if os = .windows then v.setWidth 32 = value.setWidth 32 else v = value
  | .failure code => v = code
  | .unit => True
  | _ => False

def Written (x : Args) (word : Address → Word) : Answer → Prop
  | .time t => word x.a1 = t.seconds ∧ word (x.a1+8) = BitVec.ofNat 64 t.nanos.val
  | _ => True

def resume (a : Profile) (q : Query) : Nat :=
  let i := match q with | .monotonic => 0 | .sleep _ => 2 | _ => 1
  ((image .wait a).transfers[i]?).map Transfer.resume |>.getD 0

end Quic.ShellTime.Wait
