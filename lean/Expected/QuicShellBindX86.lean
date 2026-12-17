import Expected.QuicShellBindX86Engine
import Expected.QuicShellBindAdapters
import Expected.QuicShellFcntlX86
import Expected.QuicWinsockX86
import Expected.QuicShellSockaddrX86_64Baseline
import Expected.QuicShellAddressX86_64Baseline

namespace Quic.ShellUDP.Bind.X86_64
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open X86

def CoreKeep (s t : Cpu) :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.flags.df = false ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

def ABI (s t : Cpu) :=
  t.ms = none ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
  t.regs.rsp = s.regs.rsp+8 ∧ CoreKeep s t


abbrev profile := Quic.ShellAddress.X86_64.profile

def binding (p : Key) (index : Nat) := p.api index

def WinMapping (p : Key) (k : Winsock.Service) (m : Mem) :=
  let b := winsockKey .x86 k p
  WinImage .x86 p k m.read ∧
  m.readSize .q b.slot = b.api ∧
  canonical b.ret = true ∧ canonical b.api = true ∧
  (∀ v, b.localCode .x86 k v → canonical v = true) ∧
  (∀ v, (b.stack .x86 k).Contains v ∨ (b.saved .x86).Contains v ∨
    b.slotRegion.Contains v ∨ (k = .reset ∧ (b.inSlot.Contains v ∨ b.outSlot.Contains v)) →
    canonical v = true)

def MacMapping (p : Key) (c : ShellFcntl.Caller) (m : Mem) :=
  let b := fcntlKey .x86 p c
  FcntlImage .x86 p c m.read ∧
  m.readSize .q b.slot = b.api ∧
  canonical b.ret = true ∧ canonical b.api = true ∧
  (∀ v, b.localCode .x86 v → canonical v = true) ∧
  (∀ v, (b.stack .x86).Contains v ∨ (b.saved .x86).Contains v ∨
    b.slotRegion.Contains v ∨ b.inSlot.Contains v ∨ b.outSlot.Contains v →
    canonical v = true)

/-- Only bytes outside the borrowed writable ranges are used to
    identify helpers, continuation bytes and resolved imports. -/
def Static (a : Profile) (p : Key) (m n : Mem) :=
  ∀ v, ¬ p.changed .bind a v → n.read v = m.read v

structure Loaded (r : Routine) (os : OS) (l : Load (profile os)) (p : Key) (s : Cpu) : Prop where
  geometry : Geometry r (profile os) p
  linked : Linked r l p s.mem.read
  sp : s.regs.rsp = p.sp
  live : s.ms = none
  pc : s.rip = p.entry
  df : s.flags.df = false
  ret : s.mem.readSize .q p.sp = p.ret
  arg : s.regs.rdi = p.arg
  slots : ∀ j (h : j < (image r (profile os)).imports.length),
    let t := (image r (profile os)).imports[j]
    s.mem.readSize .q (t.slot+p.slide) = binding p j ∧ canonical (binding p j) = true
  canonicalReturn : canonical p.ret = true
  canonicalExit : canonical (p.sp+8) = true
  exitRoom : p.sp.toNat+8 < 2^64
  canonicalCode : ∀ v, p.localCode r (profile os) v → canonical v = true
  canonicalData : ∀ v, (p.stack r (profile os)).Contains v ∨ (p.saved (profile os)).Contains v ∨
    p.loader r (profile os) v ∨ (p.buffer r).Contains v → canonical v = true
  input : s.regs.rsi = p.input
  list : s.regs.rdx = p.list
  inputCanonical : ∀ v, p.request.Contains v → canonical v = true
  listCanonical : ∀ v, p.part.Contains v → canonical v = true
  mac : os = .macos → ∀ c n, Static (profile os) p s.mem n → MacMapping p c n
  win : os = .windows → ∀ k n, Static (profile os) p s.mem n → WinMapping p k n
  encodeText : ChildText (profile os) p .encode (ShellSockaddr.Registered.linkedEntry (profile os)) (ShellSockaddr.X86_64.bytes os).length
  encodeImage : ShellSockaddr.X86_64.image os (ShellSockaddr.Registered.linkedEntry (profile os) + p.slide) s.mem = ShellSockaddr.X86_64.bytes os
  encodeCanonical : ∀ v, (Region.mk (ShellSockaddr.Registered.linkedEntry (profile os) + p.slide) (ShellSockaddr.X86_64.bytes os).length).Contains v → canonical v = true
  encodeLoad : ∀ (peer : ShellSend.Peer), ∃ l : Load (profile os), Binding l p (.encode peer) .encode
  decodeText : ChildText (profile os) p .decode (ShellAddress.Registered.linkedEntry (profile os)) (ShellAddress.X86_64.bytes os).length
  decodeImage : ShellAddress.X86_64.image os (ShellAddress.Registered.linkedEntry (profile os) + p.slide) s.mem = ShellAddress.X86_64.bytes os
  decodeCanonical : ∀ v, (Region.mk (ShellAddress.Registered.linkedEntry (profile os) + p.slide) (ShellAddress.X86_64.bytes os).length).Contains v → canonical v = true
  decodeLoad : ∀ (f : ShellSockaddr.Family) (i : Option Nat), ∃ l : Load (profile os), Binding l p (.decode f i) .decode

def args (os : OS) (s : Cpu) : Bind.Args :=
  if os = .windows then
    ⟨s.regs.rax,s.regs.rcx,s.regs.rdx,s.regs.r8,s.regs.r9,
      s.mem.readSize .q (s.regs.rsp+40)⟩
  else
    ⟨s.regs.rax,s.regs.rdi,s.regs.rsi,s.regs.rdx,
      if os = .linux then s.regs.r10 else s.regs.rcx,s.regs.r8⟩

namespace BindProof

def Admitted (os : OS) (p : Key) (s : Cpu) : Child → Query → Prop
  | .encode, .encode peer =>
    ShellSockaddr.X86_64.buffers s = encodeBuffers (profile os) p ∧
    ∃ l, Binding l p (.encode peer) .encode ∧
      ShellSockaddr.X86_64.Admitted os l ⟨s,peer.family⟩
  | .decode, .decode f i =>
    ShellAddress.X86_64.buffers s = decodeBuffers (profile os) p i ∧
    ∃ l, Binding l p (.decode f i) .decode ∧
      ShellAddress.X86_64.Admitted os l ⟨s,f⟩
  | .fcntl, .provider (.fcntl r) => os = .macos ∧ FcntlEntry ShellFcntl.X86_64.model p s r
  | .startup, .provider (.startup r) =>
    os = .windows ∧ r = Winsock.request .startup 0 ∧ WinEntry (Winsock.X86_64.model .startup) p s 0
  | .reset, .provider (.reset (.control fd cmd value)) =>
    os = .windows ∧ Winsock.Request.control fd cmd value = Winsock.request .reset fd ∧
      WinEntry (Winsock.X86_64.model .reset) p s fd
  | _, _ => False

def ChildRun (os : OS) (p : Key) (env : ShellBind.Replies) (s : Cpu) (fn : Child)
    (q : Query) (t : Cpu) :=
  match fn,q with
  | .encode, .encode peer => ∃ l es, Binding l p q .encode ∧
      (ShellSockaddr.X86_64.registered os).Complete l ⟨s,peer.family⟩ es t
  | .decode, .decode f _ => ∃ l es, Binding l p q .decode ∧
      (ShellAddress.X86_64.registered os).Complete l ⟨s,f⟩ es t
  | .fcntl, .provider (.fcntl r) => FcntlRun ShellFcntl.X86_64.model p env s r t
  | .startup, .provider (.startup _) => WinRun (Winsock.X86_64.model .startup) p env s 0 t
  | .reset, .provider (.reset (.control fd _ _)) => WinRun (Winsock.X86_64.model .reset) p env s fd t
  | _, _ => False

def Ready (os : OS) (p : Key) (s : Cpu) (port : Port) (q : Query) : Prop :=
  match port with
  | .child fn => Admitted os p s fn q
  | _ =>
    let a := profile os
    let f := p.frame .bind a
    (transfer a q).dest = port ∧
    s.ms = none ∧ s.flags.df = false ∧ f.toNat % 16 = 0 ∧
    (if os = .linux then s.rip+2 = resume a p q ∧ s.regs.rsp = f
     else s.regs.rsp = f-8 ∧ s.mem.readSize .q (f-8) = resume a p q) ∧
    (os = .windows → inside (p.stack .bind a) f 40) ∧
    Arguments a p port (args os s) s.mem.read (s.mem.readSize .d) q

def familyWord (os : OS) (m : Mem) (v : Address) :=
  m.readSize (if os = .macos then .b else .w)
    (v + BitVec.ofNat 64 (ShellAddress.familyOffset os))

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ (p.stack .bind (profile os)).Contains v ∧
    v.toNat < (p.frame .bind (profile os)).toNat + (if os = .windows then 40 else 0)

structure Reply (os : OS) (p : Key) (env : ShellBind.Replies) (q : Query) (s : Cpu) (t : Cpu) : Prop where
  pc : t.rip = (if os = .linux then s.rip+2 else s.mem.readSize .q s.regs.rsp)
  live : t.ms = none
  sp : t.regs.rsp = (if os = .linux then s.regs.rsp else s.regs.rsp+8)
  keep : CoreKeep s t
  windows : os = .windows → t.regs.rsi = s.regs.rsi ∧ t.regs.rdi = s.regs.rdi ∧
    ∀ r : XmmReg, 6 ≤ r.index.val → t.xmm.get r = s.xmm.get r
  returned : Returned (profile os) p env t.regs.rax t.mem.read (familyWord os t.mem) (t.mem.readSize .d) q
  outside : ∀ x, ¬ (area os p x ∨ supplied (profile os) p q x) → t.mem.read x = s.mem.read x

def engine (os : OS) (p : Key) (env : ShellBind.Replies) : Engine Cpu where
  pc := fun s => some s.rip
  step := advance .bind (profile os) p
  ready := Ready os p
  reply := fun s port q t =>
    match port with
    | .child fn => ChildRun os p env s fn q t
    | _ => Reply os p env q s t

def model (os : OS) : Bind.Model (profile os) where
  CPU := Cpu
  engine := engine os
  loaded := Loaded .bind os
  abi := ABI
  status := fun s => some (s.regs.rax)
  reader := fun s => ⟨fun v => some (s.mem.readSize .q v),s.mem.read⟩
  frame := fun p s t => ∀ x, ¬ p.changed .bind (profile os) x →
    t.mem.read x = s.mem.read x
  plan := Bind.plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end BindProof
end Quic.ShellUDP.Bind.X86_64
