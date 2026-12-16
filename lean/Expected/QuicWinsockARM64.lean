import Expected.QuicWinsockARM64Engine

namespace Quic.Winsock.ARM64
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

structure Loaded (k : Service) (l : Load .windowsArm) (p : Key) (s : State) : Prop where
  geometry : Geometry .arm k p
  linked : Linked (a := .arm) k l p s.mem.read8
  sp : s.sp = p.sp
  live : s.status = .Running
  pc : s.pc = p.entry
  ret : reg s 30 = p.ret
  retAligned : p.ret.toNat % 4 = 0
  apiAligned : p.api.toNat % 4 = 0
  program : Executable s.mem p.entry (image .arm k).code
  stub : Executable s.mem p.stub (image .arm k).stub
  binding : s.mem.read64 p.slot = p.api
  slot : s.mem.canRead p.slot 8 = true
  inputs : k = .reset → reg s 0 = p.input ∧ reg s 1 = p.output ∧
    s.mem.canRead p.input 8 = true ∧ s.mem.canWrite p.output 8 = true
  stackRead : ∀ v n, inside (p.stack .arm k) v n → s.mem.canRead v n = true
  stackWrite : ∀ v n, inside (p.stack .arm k) v n → s.mem.canWrite v n = true

def args (k : Service) (s : State) : Request :=
  match k with
  | .startup => .startup ((reg s 0).setWidth 16)
  | .reset => .control (reg s 0) ((reg s 1).setWidth 32) (s.mem.read32 (reg s 2))

def Native (k : Service) (p : Key) (s : State) : Prop :=
  let f := p.frame .arm k
  s.status = .Running ∧ s.sp = f ∧ s.sp.toNat % 16 = 0 ∧
  reg s 30 = plus p.entry (image .arm k).resume ∧
    match k with
    | .startup => reg s 1 = f ∧ s.mem.canWrite f 408 = true
    | .reset => reg s 2 = f+16 ∧ reg s 3 = 4 ∧ reg s 4 = 0 ∧ reg s 5 = 0 ∧
        reg s 6 = f+20 ∧ reg s 7 = 0 ∧ s.mem.read64 f = 0 ∧
        s.mem.canRead f 8 = true ∧ s.mem.canRead (f+16) 4 = true ∧
        s.mem.canWrite (f+20) 4 = true

def area (k : Service) (p : Key) (v : Address) :=
  let f := (p.frame .arm k).toNat
  (p.stack .arm k).Contains v ∧
    (v.toNat < f ∨ match k with
      | .startup => f ≤ v.toNat ∧ v.toNat < f+408
      | .reset => f+20 ≤ v.toNat ∧ v.toNat < f+24)

structure Reply (k : Service) (p : Key) (s : State) (code : BitVec 32) (t : State) : Prop where
  pc : t.pc = reg s 30
  live : t.status = .Running
  sp : t.sp = s.sp
  keep : Preserved s t
  result : (reg t 0).setWidth 32 = code
  outside : ∀ v, ¬ area k p v → t.mem.read8 v = s.mem.read8 v
  perm : t.mem.perm = s.mem.perm
  readable : ∀ v n, s.mem.canRead v n = true → t.mem.canRead v n = true

def model (k : Service) : Model .arm k where
  CPU := State
  engine := engine k
  loaded := Loaded k
  descriptor := fun p s => if k = .startup then 0 else s.mem.read64 p.input
  arguments := args k
  ready := Native k
  reply := Reply k
  abi := ABI
  status := fun s => reg s 0
  output := fun p s => if k = .startup then none else some (s.mem.read64 p.output)
  read := fun s => s.mem.read8
  lead := fun p => leadPlan p .arm k
  tail := fun p => tailPlan p .arm k

def StartupExpected : Prop := Equal (model .startup).requirements
def ResetExpected : Prop := Equal (model .reset).requirements

end Quic.Winsock.ARM64
