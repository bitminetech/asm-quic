import Expected.QuicFrameCloseLinked
import Expected.QuicStreamFreeContract
import Expected.QuicV3Baseline
import Expected.QuicConnDrainBaseline

namespace Quic.FrameClose.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)


def timerProfile : Profile → PTOPeriod.Linked.Profile
  | .linuxArm => .linuxArm
  | .linuxX86 => .linuxX86
  | .linuxRV => .linuxRV
  | .macosArm => .macosArm
  | .macosX86 => .macosX86
  | .windowsArm => .windowsArm
  | .windowsX86 => .windowsX86

structure Calls (p : Profile) where
  decoder : Load p
  drain : ConnDrain.Linked.Load (timerProfile p)

inductive Callee where
  | decoder | drain
  deriving DecidableEq

structure Buffers where
  entry : Address
  decoder : Address
  drain : Address
  timer : Address
  period : Address
  packet : Address
  request : Address
  state : Address
  now : Address
  sp : Address
  ret : Address
  first : Nat
  stop : Nat
  app : Bool
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 160
  | _ => 72

def writable (p : Profile) := frame p + p.stack + 48

namespace Buffers
variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.request,24⟩
def arena : Region := ⟨b.state,2520⟩
def clock : Region := ⟨b.now,8⟩
def wire : Region := ⟨b.packet,b.stop⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def output := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 64
  | .linuxRV => 112
  | _ => 0)
def peer := b.output p + (if b.app then 8 else 0)
def child : Callee → Address
  | .decoder => b.decoder
  | .drain => b.drain

def decoderRet := b.entry + BitVec.ofNat 64 (if p.stack = 8 then 27 else 40)
def drainRet := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 108
  | .linuxRV => 86
  | _ => 84)
def args : V3.Args :=
  ⟨b.decoder, b.decoderRet p, b.childSP p, b.packet, b.request, b.output p, b.first, b.stop⟩

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def decoderCode : Region := ⟨b.decoder, (V3.Linked.text p).length⟩
def drainCode : Region := ⟨b.drain,96⟩
def timerCode : Region := ⟨b.timer,144⟩
def periodCode : Region := ⟨b.period,128⟩
def images : List Region :=
  [b.code p, b.decoderCode p, b.drainCode, b.timerCode, b.periodCode]

end Buffers

structure Resolved {p : Profile} (l : Load p) (c : Calls p) : Prop where
  decoder : Child l c.decoder (linkMap p).decoderEntry (linkMap p).decoder
  drain : (linkMap p).drainEntry = (ConnDrain.Linked.sites (timerProfile p)).drain
  site : c.drain.incoming.callPC = (linkMap p).drain.site
  slide : c.drain.slide = l.slide

structure Geometry (p : Profile) (b : Buffers) : Prop where
  packetAlign : b.packet.toNat % 8 = 0
  clockAlign : b.now.toNat % 8 = 0
  ordered : b.first ≤ b.stop
  cap : b.stop < 2^64
  clockValid : b.clock.Valid
  packetValid : b.wire.Valid
  inputs : ∀ r ∈ [b.wire,b.clock], ∀ s ∈ b.arena :: b.stack p :: b.images p, r.Disjoint s
  requestAlign : b.request.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.input :: b.arena :: b.stack p :: b.images p, r.Valid
  apart : (b.input :: b.arena :: b.stack p :: b.images p).Pairwise Region.Disjoint
  returns : ∀ r ∈ b.input :: b.arena :: b.stack p :: b.images p, ¬ r.Contains b.ret

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.input a n ∨ inside b.arena a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.arena a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.FrameClose.Registered
