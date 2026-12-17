import Expected.QuicShellFcntlARM64Engine

namespace Quic.ShellFcntl.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Arm64

def Preserved (s t : State) :=
  (∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → reg t j = reg s j) ∧
  (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)) ∧
  t.tpidrEl0 = s.tpidrEl0

def ABI (s t : State) :=
  t.status = .Running ∧ t.pc = reg s 30 ∧ t.sp = s.sp ∧ t.mem.perm = s.mem.perm ∧ Preserved s t

def Executable (m : Memory) (base : Address) (bs : List UInt8) :=
  ∀ i : Fin (words bs).length, let pc := plus base (4*i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (words bs)[i.val]

structure Loaded (l : Load .macosArm) (p : Key) (s : State) : Prop where
  geometry : Geometry .arm p
  linked : Linked (a := .arm) l p s.mem.read8
  sp : s.sp = p.sp
  live : s.status = .Running
  pc : s.pc = p.entry
  ret : reg s 30 = p.ret
  retAligned : p.ret.toNat % 4 = 0
  apiAligned : p.api.toNat % 4 = 0
  program : Executable s.mem p.entry (image .arm).code
  stub : Executable s.mem p.stub (image .arm).stub
  binding : s.mem.read64 p.slot = p.api
  slot : s.mem.canRead p.slot 8 = true
  inputs : reg s 0 = p.input ∧ reg s 1 = p.output ∧
    (∀ v, inside p.inSlot v 8 → s.mem.canRead v 8 = true) ∧ s.mem.canWrite p.output 8 = true
  stackRead : ∀ v n, inside (p.stack .arm) v n → s.mem.canRead v n = true
  stackWrite : ∀ v n, inside (p.stack .arm) v n → s.mem.canWrite v n = true

def requestAt (p : Key) (s : State) : Request :=
  let read := s.mem.read64
  ⟨read p.input,read (p.input+8),read (p.input+16)⟩

def args (s : State) : Request := ⟨reg s 0,reg s 1,s.mem.read64 s.sp⟩

def Native (p : Key) (s : State) : Prop :=
  s.status = .Running ∧ s.sp = p.frame .arm ∧ s.sp.toNat % 16 = 0 ∧
  reg s 30 = plus p.entry (image .arm).resume ∧ s.mem.canRead s.sp 8 = true

def area (p : Key) (v : Address) :=
  ((p.stack .arm).Contains v ∧ v.toNat < (p.frame .arm).toNat+8) ∨
    p.slotRegion.Contains v

structure Reply (p : Key) (s : State) (code : BitVec 32) (t : State) : Prop where
  pc : t.pc = reg s 30
  live : t.status = .Running
  sp : t.sp = s.sp
  keep : Preserved s t
  result : (reg t 0).setWidth 32 = code
  outside : ∀ v, ¬ area p v → t.mem.read8 v = s.mem.read8 v
  perm : t.mem.perm = s.mem.perm
  readable : ∀ v n, s.mem.canRead v n = true → t.mem.canRead v n = true

def model : Model .arm where
  CPU := State
  engine := engine
  loaded := Loaded
  descriptor := requestAt
  arguments := args
  ready := Native
  reply := Reply
  abi := ABI
  status := fun s => reg s 0
  output := fun p s => s.mem.read64 p.output
  read := fun s => s.mem.read8
  lead := fun p => leadPlan p .arm
  tail := fun p => tailPlan p .arm

def Expected := Equal model.requirements

end Quic.ShellFcntl.ARM64
