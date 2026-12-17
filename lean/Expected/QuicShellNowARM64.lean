import Expected.QuicShellNowARM64Engine

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.Winsock (plus)
open Quic.Winsock.ARM64 (reg Preserved ABI Executable)
open Arm64

structure Loaded (l : Load .windowsArm) (p : Key) (s : State) : Prop where
  geometry : Geometry .arm p
  linked : Linked (a := .arm) l p s.mem.read8
  sp : s.sp = p.sp
  live : s.status = .Running
  pc : s.pc = p.entry
  ret : reg s 30 = p.ret
  retAligned : p.ret.toNat % 4 = 0
  apiAligned : ∀ q, (p.api q).toNat % 4 = 0
  program : Executable s.mem p.entry (image .arm).code
  stub : ∀ q, Executable s.mem (p.stub q) ((image .arm).native q).stub
  binding : ∀ q, s.mem.read64 (p.slot q) = p.api q
  slot : ∀ q, s.mem.canRead (p.slot q) 8 = true
  output : reg s 0 = p.output
  writable : s.mem.canWrite p.output 8 = true
  stackRead : ∀ v n, inside (p.stack .arm) v n → s.mem.canRead v n = true
  stackWrite : ∀ v n, inside (p.stack .arm) v n → s.mem.canWrite v n = true

def buffer (q : Query) (p : Key) : Address :=
  match q with
  | .counter => p.frame .arm
  | .frequency => p.frame .arm + 8

def Native (q : Query) (p : Key) (s : State) : Prop :=
  s.status = .Running ∧ s.sp = p.frame .arm ∧ s.sp.toNat % 16 = 0 ∧
  reg s 30 = plus p.entry ((image .arm).native q).resume ∧
  reg s 0 = buffer q p ∧ inside (p.stack .arm) (reg s 0) 8 ∧
  s.mem.canWrite (reg s 0) 8 = true

def area (q : Query) (p : Key) (v : Address) :=
  (p.stack .arm).Contains v ∧
    (v.toNat < (p.frame .arm).toNat ∨
      (Region.mk (buffer q p) 8).Contains v)

structure Reply (q : Query) (p : Key) (s : State) (value : Address) (t : State) : Prop where
  pc : t.pc = reg s 30
  live : t.status = .Running
  sp : t.sp = s.sp
  keep : Preserved s t
  result : (reg t 0).setWidth 32 ≠ 0
  written : t.mem.read64 (reg s 0) = value
  outside : ∀ v, ¬ area q p v → t.mem.read8 v = s.mem.read8 v
  perm : t.mem.perm = s.mem.perm
  readable : ∀ v n, s.mem.canRead v n = true → t.mem.canRead v n = true

def model : Model .arm where
  CPU := State
  engine := engine
  loaded := Loaded
  ready := Native
  reply := Reply
  abi := ABI
  status := fun s => reg s 0
  output := fun p s => s.mem.read64 p.output
  read := fun s => s.mem.read8
  lead := fun p => leadPlan p .arm
  middle := fun p => middlePlan p .arm
  tail := fun p => tailPlan p .arm

def Expected : Prop := Equal model.requirements

end Quic.ShellNow.ARM64
