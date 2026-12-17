import Expected.QuicShellCloseARM64Engine

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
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


def profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def binding (p : Key) (index : Nat) :=
  if index = 0 then p.closeAPI else p.cleanupAPI


structure Loaded (os : OS) (l : Load (profile os)) (p : Key) (s : State) : Prop where
  geometry : Geometry (profile os) p
  linked : Linked l p s.mem.read8
  sp : s.sp = p.sp
  live : s.status = .Running
  pc : s.pc = p.entry
  ret : reg s 30 = p.ret
  retAligned : p.ret.toNat % 4 = 0
  ctx : reg s 0 = p.ctx
  program : Executable s.mem p.entry (image (profile os)).code
  stubs : ∀ t ∈ (image (profile os)).imports, Executable s.mem (t.thunk+p.slide) t.code
  slots : ∀ j (h : j < (image (profile os)).imports.length),
    let t := (image (profile os)).imports[j]
    s.mem.canRead (t.slot+p.slide) 8 = true ∧
    s.mem.read64 (t.slot+p.slide) = binding p j ∧ (binding p j).toNat % 4 = 0
  contextRead : ∀ v n, inside p.context v n → s.mem.canRead v n = true
  contextWrite : ∀ v n, inside p.context v n → s.mem.canWrite v n = true
  stackRead : ∀ v n, inside (p.stack (profile os)) v n → s.mem.canRead v n = true
  stackWrite : ∀ v n, inside (p.stack (profile os)) v n → s.mem.canWrite v n = true

def resumeOffset : Request → Nat
  | .close _ => 52
  | .cleanup => 60

def Ready (os : OS) (p : Key) (s : State) (q : Request) :=
  s.status = .Running ∧ s.sp = p.frame (profile os) ∧ s.sp.toNat % 16 = 0 ∧
  (if os = .linux then s.pc = plus p.entry 52 ∧ reg s 8 = 57
   else reg s 30 = plus p.entry (resumeOffset q)) ∧
  match q with
  | .close fd => reg s 0 = fd ∧ (if os = .windows then fd ≠ -1 else fd.toNat < 2^31)
  | .cleanup => os = .windows

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ ((p.stack (profile os)).Contains v ∧ v.toNat < (p.frame (profile os)).toNat)

structure Reply (os : OS) (p : Key) (s : State) (v : Word) (t : State) : Prop where
  pc : t.pc = (if os = .linux then s.pc+4 else reg s 30)
  live : t.status = .Running
  sp : t.sp = s.sp
  keep : Preserved s t
  result : reg t 0 = v
  outside : ∀ x, ¬ area os p x → t.mem.read8 x = s.mem.read8 x
  perm : t.mem.perm = s.mem.perm
  readable : ∀ x n, s.mem.canRead x n = true → t.mem.canRead x n = true

def engine (os : OS) (p : Key) : Engine State where
  pc := fun s => some s.pc
  step := advance (profile os) p
  ready := Ready os p
  reply := fun s _ v t => Reply os p s v t

def model (os : OS) : Model (profile os) where
  CPU := State
  engine := engine os
  loaded := Loaded os
  abi := ABI
  status := fun s => some (reg s 0)
  wordAt := fun p s off => some (s.mem.read64 (plus p.ctx off))
  frame := fun p n s t => ∀ x, ¬ p.changed (profile os) n x →
    t.mem.read8 x = s.mem.read8 x
  plan := plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end Quic.ShellClose.ARM64
