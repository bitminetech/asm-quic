import Expected.QuicShellUDPARM64Engine
import Expected.QuicShellSendNative
import Expected.QuicShellSockaddrARM64Baseline

namespace Quic.ShellUDP.ARM64
open Quic.ShellSockaddr (OS)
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


abbrev profile := Quic.ShellSockaddr.ARM64.profile

def binding (p : Key) (index : Nat) := p.api index

structure Loaded (r : Routine) (os : OS) (l : Load (profile os)) (p : Key) (s : State) : Prop where
  geometry : Geometry r (profile os) p
  linked : Linked r l p s.mem.read8
  sp : s.sp = p.sp
  live : s.status = .Running
  pc : s.pc = p.entry
  ret : reg s 30 = p.ret
  retAligned : p.ret.toNat % 4 = 0
  arg : reg s 0 = p.arg
  program : Executable s.mem p.entry (image r (profile os)).code
  stubs : ∀ t ∈ (image r (profile os)).imports, Executable s.mem (t.thunk+p.slide) t.code
  slots : ∀ j (h : j < (image r (profile os)).imports.length),
    let t := (image r (profile os)).imports[j]
    s.mem.canRead (t.slot+p.slide) 8 = true ∧
    s.mem.read64 (t.slot+p.slide) = binding p j ∧ (binding p j).toNat % 4 = 0
  contextRead : ∀ v n, inside (p.buffer r) v n → s.mem.canRead v n = true
  stackRead : ∀ v n, inside (p.stack r (profile os)) v n → s.mem.canRead v n = true
  stackWrite : ∀ v n, inside (p.stack r (profile os)) v n → s.mem.canWrite v n = true
  list : reg s 1 = p.list
  listRead : ∀ v n, inside p.part v n → s.mem.canRead v n = true
  child : Send.Child (profile os) p (4 * (Quic.ShellSockaddr.ARM64.words os).length)
  adapter : Quic.ShellSockaddr.ARM64.image os ((image .send (profile os)).adapter + p.slide) s.mem

def args (s : State) : Send.Args := ⟨reg s 8,reg s 0,reg s 1,reg s 2,reg s 3,reg s 4,reg s 5⟩

namespace SendProof

def Admitted (os : OS) (p : Key) (s : State) : Query → Prop
  | .encode off family =>
    Quic.ShellSockaddr.ARM64.buffers s = Send.buffers (profile os) p off ∧
    ∃ l, Send.Binding l p ∧ Quic.ShellSockaddr.ARM64.Admitted os l ⟨s,family⟩
  | _ => False

def ChildRun (os : OS) (p : Key) (s : State) (q : Query) (t : State) :=
  match q with
  | .encode _ family => ∃ l es, Send.Binding l p ∧
      (Quic.ShellSockaddr.ARM64.registered os).Complete l ⟨s,family⟩ es t
  | _ => False

def Ready (os : OS) (p : Key) (s : State) (port : Port) (q : Query) :=
  if port = .adapter then Admitted os p s q
  else
    let a := profile os
    let f := p.frame .send a
    s.status = .Running ∧ s.sp = f ∧ f.toNat % 16 = 0 ∧
    (if os = .linux then s.pc+4 = plus p.entry (Send.resume a)
     else reg s 30 = plus p.entry (Send.resume a)) ∧
    s.mem.canRead (args s).dest (args s).size.toNat = true ∧
    s.mem.canRead (args s).data (args s).length.toNat = true ∧
    Send.Arguments a p port (args s) s.mem.read8 q

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ ((p.stack .send (profile os)).Contains v ∧ v.toNat < (p.frame .send (profile os)).toNat)

structure Reply (os : OS) (p : Key) (s : State) (t : State) : Prop where
  pc : t.pc = (if os = .linux then s.pc+4 else reg s 30)
  live : t.status = .Running
  sp : t.sp = s.sp
  keep : Preserved s t
  outside : ∀ x, ¬ area os p x → t.mem.read8 x = s.mem.read8 x
  perm : t.mem.perm = s.mem.perm
  readable : ∀ x n, s.mem.canRead x n = true → t.mem.canRead x n = true

def engine (os : OS) (p : Key) : Engine State where
  pc := fun s => some s.pc
  step := advance .send (profile os) p
  ready := Ready os p
  reply := fun s port q t =>
    if port = .adapter then ChildRun os p s q t else Reply os p s t

def model (os : OS) : Send.Model (profile os) where
  CPU := State
  engine := engine os
  loaded := Loaded .send os
  abi := ABI
  status := fun s => some (reg s 0)
  reader := fun s => ⟨fun v => some (s.mem.read64 v),s.mem.read8⟩
  frame := fun p s t => ∀ x, ¬ p.changed .send (profile os) x →
    t.mem.read8 x = s.mem.read8 x
  plan := Send.plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end SendProof
end Quic.ShellUDP.ARM64
