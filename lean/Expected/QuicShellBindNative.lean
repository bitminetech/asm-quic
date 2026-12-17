import Expected.QuicShellBindPlan
import Expected.QuicShellAddressContract
import Expected.QuicShellSockaddrContract

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.ShellSockaddr (Family OS nativeLength nativeFamily)
open Quic.ShellBind (Request Replies)
open Quic.HeapFree.Registered (inside)

def addrOffset : Profile → Nat
  | .windowsX86 => 48
  | .linuxX86 | .macosX86 => 0
  | .linuxRV => 112
  | _ => 96

def lenOffset (a : Profile) := addrOffset a + 32
def optOffset (a : Profile) := if a = .windowsX86 then 84 else addrOffset a + 40

def addr (a : Profile) (p : Key) := plus (p.frame .bind a) (addrOffset a)
def lenPtr (a : Profile) (p : Key) := plus (p.frame .bind a) (lenOffset a)
def optPtr (a : Profile) (p : Key) := plus (p.frame .bind a) (optOffset a)

def encodeBuffers (a : Profile) (p : Key) : ShellSockaddr.Buffers :=
  ⟨p.input,addr a p,lenPtr a p⟩

def decodeBuffers (a : Profile) (p : Key) (index : Option Nat) : ShellAddress.Buffers :=
  ⟨addr a p,match index with
  | some i => plus p.arg (16+40*i) + 8
  | none => p.list+8⟩

/-- Position among transfers in the linked body. Repeated calls to
    setsockopt, fcntl and the address decoder have distinct continuations. -/
def ordinal (os : OS) (q : Query) : Nat :=
  let start := match os with
    | .linux => 1
    | .macos => 3
    | .windows => 4
  match q with
  | .encode .. => start+3
  | .decode _ (some _) => start+6
  | .decode _ none => start+7
  | .provider r => match r with
    | .startup _ => 0
    | .socket .. => if os = .windows then 1 else 0
    | .fcntl v => if v.command = 4 then 1 else 2
    | .ioctl .. => 2
    | .reset .. => 3
    | .option _ level key _ =>
      if level = 41 then start else if key = 8 ∨ key = 0x1002 then start+1 else start+2
    | .bind .. => start+4
    | .name .. => start+5
    | .close .. => start+8
    | .cleanup => start+9

def transfer (a : Profile) (q : Query) : Transfer :=
  (image .bind a).transfers[ordinal (platform a) q]?.getD default

def resume (a : Profile) (p : Key) (q : Query) :=
  plus p.entry (transfer a q).resume

structure Binding {a : Profile} (l : Load a) (p : Key) (q : Query) (fn : Child) : Prop where
  dest : (transfer a q).dest = .child fn
  entry : (fn,l.linkedEntry) ∈ (image .bind a).children
  site : l.linkedCall = plus (image .bind a).entry (transfer a q).off
  slide : l.slide = p.slide
  actual : l.actualCall = plus p.entry (transfer a q).off
  target : l.actualEntry = l.linkedEntry + p.slide
  next : plus l.actualCall a.callLength = resume a p q

structure ChildText (a : Profile) (p : Key) (fn : Child) (base : Address) (n : Nat) : Prop where
  entry : (fn,base) ∈ (image .bind a).children
  code : (Region.mk (base + p.slide) n).Valid
  apart : ∀ v, (Region.mk (base+p.slide) n).Contains v →
    ¬ p.changed .bind a v ∧ ¬ p.localCode .bind a v ∧ p.ret ≠ v

structure Args where
  number : Word
  x0 : Word
  x1 : Word
  x2 : Word
  x3 : Word
  x4 : Word

def Service (a : Profile) (port : Port) (number linuxX86 linuxOther : Word) (index : Nat) :=
  if platform a = .linux then
    port = .kernel ∧ number = (if a = .linuxX86 then linuxX86 else linuxOther)
  else port = .api index

def ArgWord (a : Profile) (p : Key) (ptr value : Word)
    (readInt : Address → Word) :=
  ptr = optPtr a p ∧ inside (p.stack .bind a) ptr 4 ∧ readInt ptr = value

def Arguments (a : Profile) (p : Key) (port : Port) (v : Args)
    (read : Address → BitVec 8) (readInt : Address → Word) : Query → Prop
  | .provider (.socket domain kind proto) =>
    Service a port v.number 41 198 0 ∧ v.x0 = domain ∧ v.x1 = kind ∧ v.x2 = proto
  | .provider (.ioctl fd cmd value) =>
    platform a = .windows ∧ port = .api 6 ∧ v.x0 = fd ∧ v.x1 = cmd ∧
    ArgWord a p v.x2 value readInt
  | .provider (.option fd level key value) =>
    Service a port v.number 54 208 1 ∧ v.x0 = fd ∧ v.x1 = level ∧ v.x2 = key ∧
    ArgWord a p v.x3 value readInt ∧ v.x4 = 4
  | .provider (.bind fd data) =>
    Service a port v.number 49 200 2 ∧ v.x0 = fd ∧ v.x1 = addr a p ∧
    v.x2 = BitVec.ofNat 64 data.length ∧ (data.length = 16 ∨ data.length = 28) ∧
    inside (p.stack .bind a) v.x1 data.length ∧ reads read v.x1 data
  | .provider (.name fd _ room) =>
    Service a port v.number 51 204 3 ∧ v.x0 = fd ∧ v.x1 = addr a p ∧
    v.x2 = lenPtr a p ∧ room = 32 ∧ readInt v.x2 = 32 ∧
    inside (p.stack .bind a) v.x1 room ∧ inside (p.stack .bind a) v.x2 4
  | .provider (.close fd) => Service a port v.number 3 57 4 ∧ v.x0 = fd
  | .provider .cleanup => platform a = .windows ∧ port = .api 5
  | _ => False

def supplied (a : Profile) (p : Key) (q : Query) (x : Address) :=
  match q with
  | .provider (.name ..) =>
    ShellSockaddr.Within (addr a p) 32 x ∨ ShellSockaddr.Within (lenPtr a p) 4 x
  | _ => False

def socketReturned (os : OS) (v : Word) : Option Word → Prop
  | none => match os with
    | .linux => 2^64 - 4095 ≤ v.toNat
    | .macos => v.setWidth 32 = -1
    | .windows => v = -1
  | some fd => if os = .macos then (v.setWidth 32).zeroExtend 64 = fd else v = fd

def nativeInt (os : OS) (v code : Word) :=
  if os = .linux then v = code else v.setWidth 32 = code.setWidth 32

structure Delivered (a : Profile) (p : Key) (f : Family) (e : Replies)
    (read : Address → BitVec 8) (family readInt : Address → Word) : Prop where
  length : readInt (lenPtr a p) = BitVec.ofNat 64 (nativeLength f)
  header : family (addr a p) = BitVec.ofNat 64 (nativeFamily (platform a) f)
  source : ∀ i, 2 ≤ i → i < nativeLength f → read (plus (addr a p) i) = e.source i

def Returned (a : Profile) (p : Key) (e : Replies) (v : Word)
    (read : Address → BitVec 8) (family readInt : Address → Word) : Query → Prop
  | .provider (.socket ..) => socketReturned (platform a) v e.socket
  | .provider (.ioctl ..) => v.setWidth 32 = e.nonblock
  | .provider (.option _ level key _) =>
    nativeInt (platform a) v (if level = 41 then e.only
      else if key = 8 ∨ key = 0x1002 then e.receiveBuffer else e.sendBuffer)
  | .provider (.bind ..) => nativeInt (platform a) v e.bind
  | .provider (.name _ f _) => nativeInt (platform a) v e.name ∧
      (e.name.setWidth 32 = 0 → Delivered a p f e read family readInt)
  | .provider (.close ..) => nativeInt (platform a) v e.release.close
  | .provider .cleanup => v.setWidth 32 = e.release.cleanup.setWidth 32
  | _ => False

end Quic.ShellUDP.Bind
