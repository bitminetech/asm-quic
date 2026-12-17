import Expected.QuicShellBindARM64Engine
import Expected.QuicShellBindAdapters
import Expected.QuicShellFcntlARM64
import Expected.QuicWinsockARM64
import Expected.QuicShellSockaddrARM64Baseline
import Expected.QuicShellAddressARM64Baseline

namespace Quic.ShellUDP.Bind.ARM64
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


abbrev profile := Quic.ShellAddress.ARM64.profile

def binding (p : Key) (index : Nat) := p.api index

def WinMapping (p : Key) (k : Winsock.Service) (m : Memory) :=
  let b := winsockKey .arm k p
  WinImage .arm p k m.read8 ∧
  m.read64 b.slot = b.api ∧
  b.ret.toNat % 4 = 0 ∧ b.api.toNat % 4 = 0 ∧ m.canRead b.slot 8 = true ∧
  Winsock.ARM64.Executable m b.entry (Winsock.image .arm k).code ∧
  Winsock.ARM64.Executable m b.stub (Winsock.image .arm k).stub

def MacMapping (p : Key) (c : ShellFcntl.Caller) (m : Memory) :=
  let b := fcntlKey .arm p c
  FcntlImage .arm p c m.read8 ∧
  m.read64 b.slot = b.api ∧
  b.ret.toNat % 4 = 0 ∧ b.api.toNat % 4 = 0 ∧ m.canRead b.slot 8 = true ∧
  ShellFcntl.ARM64.Executable m b.entry (ShellFcntl.image .arm).code ∧
  ShellFcntl.ARM64.Executable m b.stub (ShellFcntl.image .arm).stub

/-- Only bytes outside the borrowed writable ranges are used to
    identify helpers, continuation bytes and resolved imports. -/
def Static (a : Profile) (p : Key) (m n : Memory) :=
  n.perm = m.perm ∧ ∀ v, ¬ p.changed .bind a v → n.read8 v = m.read8 v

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
  input : reg s 1 = p.input
  list : reg s 2 = p.list
  inputRead : ∀ v n, inside p.request v n → s.mem.canRead v n = true
  contextWrite : ∀ v n, inside (p.buffer r) v n → s.mem.canWrite v n = true
  listWrite : ∀ v n, inside p.part v n → s.mem.canWrite v n = true
  mac : os = .macos → ∀ c n, Static (profile os) p s.mem n → MacMapping p c n
  win : os = .windows → ∀ k n, Static (profile os) p s.mem n → WinMapping p k n
  encodeText : ChildText (profile os) p .encode (ShellSockaddr.Registered.linkedEntry (profile os)) (4 * (ShellSockaddr.ARM64.words os).length)
  encodeImage : ShellSockaddr.ARM64.image os (ShellSockaddr.Registered.linkedEntry (profile os) + p.slide) s.mem
  encodeLoad : ∀ (peer : ShellSend.Peer), ∃ l : Load (profile os), Binding l p (.encode peer) .encode
  decodeText : ChildText (profile os) p .decode (ShellAddress.Registered.linkedEntry (profile os)) (4 * (ShellAddress.ARM64.words os).length)
  decodeImage : ShellAddress.ARM64.image os (ShellAddress.Registered.linkedEntry (profile os) + p.slide) s.mem
  decodeLoad : ∀ (f : ShellSockaddr.Family) (i : Option Nat), ∃ l : Load (profile os), Binding l p (.decode f i) .decode

def args (s : State) : Bind.Args := ⟨reg s 8,reg s 0,reg s 1,reg s 2,reg s 3,reg s 4⟩

namespace BindProof

def Admitted (os : OS) (p : Key) (s : State) : Child → Query → Prop
  | .encode, .encode peer =>
    ShellSockaddr.ARM64.buffers s = encodeBuffers (profile os) p ∧
    ∃ l, Binding l p (.encode peer) .encode ∧
      ShellSockaddr.ARM64.Admitted os l ⟨s,peer.family⟩
  | .decode, .decode f i =>
    ShellAddress.ARM64.buffers s = decodeBuffers (profile os) p i ∧
    ∃ l, Binding l p (.decode f i) .decode ∧
      ShellAddress.ARM64.Admitted os l ⟨s,f⟩
  | .fcntl, .provider (.fcntl r) => os = .macos ∧ FcntlEntry ShellFcntl.ARM64.model p s r
  | .startup, .provider (.startup r) =>
    os = .windows ∧ r = Winsock.request .startup 0 ∧ WinEntry (Winsock.ARM64.model .startup) p s 0
  | .reset, .provider (.reset (.control fd cmd value)) =>
    os = .windows ∧ Winsock.Request.control fd cmd value = Winsock.request .reset fd ∧
      WinEntry (Winsock.ARM64.model .reset) p s fd
  | _, _ => False

def ChildRun (os : OS) (p : Key) (env : ShellBind.Replies) (s : State) (fn : Child)
    (q : Query) (t : State) :=
  match fn,q with
  | .encode, .encode peer => ∃ l es, Binding l p q .encode ∧
      (ShellSockaddr.ARM64.registered os).Complete l ⟨s,peer.family⟩ es t
  | .decode, .decode f _ => ∃ l es, Binding l p q .decode ∧
      (ShellAddress.ARM64.registered os).Complete l ⟨s,f⟩ es t
  | .fcntl, .provider (.fcntl r) => FcntlRun ShellFcntl.ARM64.model p env s r t
  | .startup, .provider (.startup _) => WinRun (Winsock.ARM64.model .startup) p env s 0 t
  | .reset, .provider (.reset (.control fd _ _)) => WinRun (Winsock.ARM64.model .reset) p env s fd t
  | _, _ => False

def Ready (os : OS) (p : Key) (s : State) (port : Port) (q : Query) : Prop :=
  match port with
  | .child fn => Admitted os p s fn q
  | _ =>
    let a := profile os
    let f := p.frame .bind a
    (transfer a q).dest = port ∧
    s.status = .Running ∧ s.sp = f ∧ f.toNat % 16 = 0 ∧
    (if os = .linux then s.pc+4 = resume a p q else reg s 30 = resume a p q) ∧
    (∀ v n, inside (p.stack .bind a) v n → s.mem.canRead v n = true) ∧
    (∀ v n, inside (p.stack .bind a) v n → s.mem.canWrite v n = true) ∧
    Arguments a p port (args s) s.mem.read8 (s.mem.readSized .W32 false) q

def familyWord (os : OS) (m : Memory) (v : Address) :=
  m.readSized (if os = .macos then .B8 else .H16) false
    (v + BitVec.ofNat 64 (ShellAddress.familyOffset os))

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ ((p.stack .bind (profile os)).Contains v ∧ v.toNat < (p.frame .bind (profile os)).toNat)

structure Reply (os : OS) (p : Key) (env : ShellBind.Replies) (q : Query) (s : State) (t : State) : Prop where
  pc : t.pc = (if os = .linux then s.pc+4 else reg s 30)
  live : t.status = .Running
  sp : t.sp = s.sp
  keep : Preserved s t
  outside : ∀ x, ¬ (area os p x ∨ supplied (profile os) p q x) → t.mem.read8 x = s.mem.read8 x
  returned : Returned (profile os) p env (reg t 0) t.mem.read8 (familyWord os t.mem) (t.mem.readSized .W32 false) q
  perm : t.mem.perm = s.mem.perm
  readable : ∀ x n, s.mem.canRead x n = true → t.mem.canRead x n = true

def engine (os : OS) (p : Key) (env : ShellBind.Replies) : Engine State where
  pc := fun s => some s.pc
  step := advance .bind (profile os) p
  ready := Ready os p
  reply := fun s port q t =>
    match port with
    | .child fn => ChildRun os p env s fn q t
    | _ => Reply os p env q s t

def model (os : OS) : Bind.Model (profile os) where
  CPU := State
  engine := engine os
  loaded := Loaded .bind os
  abi := ABI
  status := fun s => some (reg s 0)
  reader := fun s => ⟨fun v => some (s.mem.read64 v),s.mem.read8⟩
  frame := fun p s t => ∀ x, ¬ p.changed .bind (profile os) x →
    t.mem.read8 x = s.mem.read8 x
  plan := Bind.plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end BindProof
end Quic.ShellUDP.Bind.ARM64
