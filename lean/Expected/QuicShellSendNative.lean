import Expected.QuicShellSendPlan
import Expected.QuicShellSockaddrContract

namespace Quic.ShellUDP.Send
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.ShellSockaddr (Family Buffers)
open Quic.HeapFree.Registered (inside)

def addrOffset : Profile → Nat
  | .windowsX86 => 48
  | .linuxX86 | .macosX86 => 0
  | .linuxRV => 112
  | _ => 96

def lenOffset (a : Profile) := if a = .windowsX86 then 40 else addrOffset a + 32

def buffers (a : Profile) (p : Key) (off : Nat) : Buffers :=
  ⟨plus p.list off + 24,plus (p.frame .send a) (addrOffset a),plus (p.frame .send a) (lenOffset a)⟩

def adapterSite (a : Profile) := ((image .send a).transfers[0]?.map Transfer.off).getD 0
def adapterRet (a : Profile) := ((image .send a).transfers[0]?.map Transfer.resume).getD 0
def resume (a : Profile) := ((image .send a).transfers[1]?.map Transfer.resume).getD 0

structure Binding {a : Profile} (l : Load a) (p : Key) : Prop where
  entry : l.linkedEntry = (image .send a).adapter
  site : l.linkedCall = plus (image .send a).entry (adapterSite a)
  slide : l.slide = p.slide
  actual : l.actualCall = plus p.entry (adapterSite a)
  target : l.actualEntry = (image .send a).adapter + p.slide

def childText (a : Profile) (p : Key) (n : Nat) : Region :=
  ⟨(image .send a).adapter + p.slide,n⟩

structure Child (a : Profile) (p : Key) (n : Nat) : Prop where
  load : ∃ l : Load a, Binding l p
  code : (childText a p n).Valid
  apart : ∀ v, (childText a p n).Contains v →
    ¬ p.nativeArea .send a v ∧ ¬ p.localCode .send a v ∧ p.ret ≠ v

structure Args where
  number : Word
  fd : Word
  data : Word
  length : Word
  flags : Word
  dest : Word
  size : Word

def Arguments (a : Profile) (p : Key) (port : Port) (args : Args)
    (load : Address → BitVec 8) : Query → Prop
  | .encode .. => False
  | .sendto off q =>
    (if platform a = .linux then
      port = .kernel ∧ args.number = (if a = .linuxX86 then 44 else 206)
     else port = .first) ∧
    args.fd = q.fd ∧ args.data = plus p.list off + 64 ∧
    args.length = BitVec.ofNat 64 q.data.length ∧ q.data.length < 2^31 ∧
    args.flags = q.options ∧ args.dest = (buffers a p off).output ∧
    args.size = BitVec.ofNat 64 q.destination.length ∧
    inside p.part args.data q.data.length ∧ inside (p.stack .send a) args.dest q.destination.length ∧
    (∀ i (h : i < q.data.length), load (plus args.data i) = q.data[i]) ∧
    reads load args.dest q.destination

end Quic.ShellUDP.Send
