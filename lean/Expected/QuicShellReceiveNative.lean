import Expected.QuicShellReceivePlan
import Expected.QuicShellAddressContract

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.ShellSockaddr (Family nativeLength nativeFamily OS)
open Quic.ShellAddress (Buffers)
open Quic.ShellReceive (Datagram Replies)
open Quic.HeapFree.Registered (inside)

def addrOffset : Profile → Nat
  | .windowsX86 => 48
  | .linuxX86 | .macosX86 => 0
  | .linuxRV => 112
  | _ => 96

def lenOffset (a : Profile) := addrOffset a + 32

def buffers (a : Profile) (p : Key) (off : Nat) : Buffers :=
  ⟨plus (p.frame .receive a) (addrOffset a),plus p.list off + 24⟩

def lenPtr (a : Profile) (p : Key) := plus (p.frame .receive a) (lenOffset a)

def adapterSite (a : Profile) := ((image .receive a).transfers[1]?.map Transfer.off).getD 0
def adapterRet (a : Profile) := ((image .receive a).transfers[1]?.map Transfer.resume).getD 0
def resume (a : Profile) := ((image .receive a).transfers[0]?.map Transfer.resume).getD 0

structure Binding {a : Profile} (l : Load a) (p : Key) : Prop where
  entry : l.linkedEntry = (image .receive a).adapter
  site : l.linkedCall = plus (image .receive a).entry (adapterSite a)
  slide : l.slide = p.slide
  actual : l.actualCall = plus p.entry (adapterSite a)
  target : l.actualEntry = (image .receive a).adapter + p.slide

def childText (a : Profile) (p : Key) (n : Nat) : Region :=
  ⟨(image .receive a).adapter + p.slide,n⟩

structure Child (a : Profile) (p : Key) (n : Nat) : Prop where
  load : ∃ l : Load a, Binding l p
  code : (childText a p n).Valid
  apart : ∀ v, (childText a p n).Contains v →
    ¬ p.changed .receive a v ∧ ¬ p.localCode .receive a v ∧ p.ret ≠ v

structure Args where
  number : Word
  fd : Word
  data : Word
  length : Word
  flags : Word
  source : Word
  addrlen : Word

def Arguments (a : Profile) (p : Key) (port : Port) (args : Args)
    (readLen : Address → Word) : Query → Prop
  | .decode .. => False
  | .recvfrom _ off q =>
    (if platform a = .linux then
      port = .kernel ∧ args.number = (if a = .linuxX86 then 45 else 207)
     else port = .first) ∧
    args.fd = q.fd ∧ args.data = plus p.list off + 64 ∧
    args.length = BitVec.ofNat 64 q.capacity ∧ q.capacity = 2048 ∧
    args.flags = q.flags ∧ args.source = (buffers a p off).input ∧
    args.addrlen = lenPtr a p ∧ readLen args.addrlen = BitVec.ofNat 64 q.addressRoom ∧
    q.addressRoom = 32 ∧ inside p.part args.data 2048 ∧
    inside (p.stack .receive a) args.source 32 ∧ inside (p.stack .receive a) args.addrlen 4

def osWrites (a : Profile) (p : Key) (off : Nat) (x : Address) :=
  ShellSockaddr.Within (plus p.list off + 64) 2048 x ∨
  ShellSockaddr.Within (buffers a p off).input 32 x ∨
  ShellSockaddr.Within (lenPtr a p) 4 x

def failed (os : OS) (v : Word) :=
  match os with
  | .linux => 2^64 - 4095 ≤ v.toNat
  | .macos => v = -1
  | .windows => v.setWidth 32 = -1

def succeeded (os : OS) (v : Word) (n : Nat) :=
  if os = .windows then v.setWidth 32 = BitVec.ofNat 32 n else v = BitVec.ofNat 64 n

structure Delivered (a : Profile) (p : Key) (off : Nat) (d : Datagram)
    (read : Address → BitVec 8) (family : Address → Word) : Prop where
  header : family (buffers a p off).input = BitVec.ofNat 64 (nativeFamily (platform a) d.family)
  source : ∀ i, 2 ≤ i → i < nativeLength d.family →
    read (plus (buffers a p off).input i) = d.source i
  payload : ∀ i (hi : i < d.payload.length), read (plus (plus p.list off + 64) i) = d.payload[i]

def Returned (a : Profile) (p : Key) (env : Replies) (v : Word)
    (read : Address → BitVec 8) (family : Address → Word) : Query → Prop
  | .decode .. => False
  | .recvfrom k off _ =>
    match env k with
    | .error => failed (platform a) v
    | .received d => succeeded (platform a) v d.payload.length ∧ Delivered a p off d read family

def supplied (a : Profile) (p : Key) (q : Query) (x : Address) :=
  match q with
  | .recvfrom _ off _ => osWrites a p off x
  | _ => False

end Quic.ShellUDP.Receive
