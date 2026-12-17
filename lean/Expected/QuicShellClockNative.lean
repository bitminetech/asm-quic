import Expected.QuicShellTimePlan

namespace Quic.ShellTime.Clock
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def scratch (a : Profile) (p : Key) : Address :=
  plus (p.frame .clock a) (match a with
    | .linuxRV => 112
    | .linuxArm | .windowsArm => 96
    | .windowsX86 => 32
    | _ => 0)

def linuxTime : Profile → Word
  | .linuxX86 => 228
  | _ => 113

def linuxEntropy : Profile → Word
  | .linuxX86 => 318
  | _ => 278

structure Args where
  number : Word
  a0 : Word
  a1 : Word
  a2 : Word
  a3 : Word

def timeArgs (a : Profile) (p : Key) (gate : Port) (x : Args) (mono : Bool) : Prop :=
  match platform a with
  | .linux => gate = .kernel ∧ x.number = linuxTime a ∧
    x.a0 = (if mono then 1 else 0) ∧ x.a1 = scratch a p
  | .macos => gate = .first ∧ x.a0 = (if mono then 6 else 0)
  | .windows => mono = false ∧ gate = .first ∧ x.a0 = scratch a p

def entropyArgs (a : Profile) (p : Key) (gate : Port) (x : Args) (off n : Nat) :=
  off + n = 32 ∧ 0 < n ∧ match platform a with
  | .linux => gate = .kernel ∧ x.number = linuxEntropy a ∧
    x.a0 = plus p.arg (16+off) ∧ x.a1 = BitVec.ofNat 64 n ∧ x.a2 = 0
  | .macos => gate = .second ∧ off = 0 ∧ x.a0 = p.arg+16 ∧ x.a1 = 32
  | .windows => gate = .second ∧ off = 0 ∧ x.a0 = 0 ∧ x.a1 = p.arg+16 ∧
    x.a2 = 32 ∧ x.a3 = 2

def Arguments (a : Profile) (p : Key) (gate : Port) (x : Args) : Query → Prop
  | .monotonic => timeArgs a p gate x true
  | .wall => timeArgs a p gate x false
  | .entropy off n => entropyArgs a p gate x off n
  | _ => False

/-- The provider may touch only the buffer actually passed to it. -/
def destination (a : Profile) (gate : Port) (x : Args) : Region :=
  match platform a with
  | .linux => if x.number = linuxTime a then ⟨x.a1,16⟩ else ⟨x.a0,x.a1.toNat⟩
  | .macos => if gate = .first then ⟨0,0⟩ else ⟨x.a0,x.a1.toNat⟩
  | .windows => if gate = .first then ⟨x.a0,8⟩ else ⟨x.a1,x.a2.toNat⟩

def returned (os : OS) (v : Word) : Answer → Prop
  | .time _ => v = 0
  | .word value => os = .windows ∨ v = value
  | .delivered bytes => if os = .linux then v = BitVec.ofNat 64 bytes.length
      else v.setWidth 32 = 0
  | .failure code => if os = .linux then v = code else v.setWidth 32 = code.setWidth 32
  | _ => False

def Written (os : OS) (dst : Region) (word : Address → Word) (byte : Address → BitVec 8) :
    Answer → Prop
  | .time t => word dst.base = t.seconds ∧ word (dst.base+8) = BitVec.ofNat 64 t.nanos.val
  | .word v => os = .windows → word dst.base = v
  | .delivered bytes => bytes.length ≤ dst.size ∧
      ∀ i (hi : i < bytes.length), byte (plus dst.base i) = bytes[i]
  | .failure _ => True
  | _ => False

def touched (dst : Region) (answer : Answer) (v : Address) :=
  match answer with
  | .delivered bytes => (Region.mk dst.base bytes.length).Contains v
  | _ => dst.Contains v

def resume (a : Profile) (q : Query) : Nat :=
  let i := match q with | .monotonic => 0 | .wall => 1 | _ => 2
  ((image .clock a).transfers[i]?).map Transfer.resume |>.getD 0

end Quic.ShellTime.Clock
