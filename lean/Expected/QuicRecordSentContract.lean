import Expected.QuicRecordSentLinked
import Expected.QuicStreamFreeContract
import Expected.QuicRecordAtContract
import Expected.QuicCopyBaseline
import Expected.QuicSpaceContract
import Expected.QuicSetLossTimerRFCBaseline
import Requirements.QuicRecordSent

namespace Quic.RecordSent.Registered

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
  record : Load p
  copy : Load p
  space : Load p
  timer : SetLossTimer.RFC9002.Registered.Load (timerProfile p)

inductive Callee where
  | record | copy | space | timer
  deriving DecidableEq

structure Buffers where
  entry : Address
  record : Address
  copy : Address
  space : Address
  timer : Address
  period : Address
  state : Address
  request : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 128
  | _ => 72

def writable (p : Profile) := frame p + p.stack +
  SetLossTimer.RFC9002.Registered.stackDepth (timerProfile p)

namespace Buffers
variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.request, 144⟩
def arena : Region := ⟨b.state, b.extent⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def locator := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 64
  | .linuxRV => 112
  | _ => 8)
def length := b.locator p + 8
def conn (x : Input) := b.state + BitVec.ofNat 64 x.conn
def slot (x : Input) := b.state + BitVec.ofNat 64 x.record
def selected (x : Input) := b.state + BitVec.ofNat 64 x.base

def child : Callee → Address
  | .record => b.record
  | .copy => b.copy
  | .space => b.space
  | .timer => b.timer

def recordBuffers (x : Input) : RecordAt.Registered.Public :=
  ⟨b.record, b.conn x, b.conn x + 2216, b.locator p, b.childSP p,
    b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 52
    | .linuxRV => 56
    | _ => 44)⟩

def copyBuffers (x : Input) : Copy.Registered.Public :=
  ⟨b.copy, b.slot x + 24, b.request + 48, b.length p, b.childSP p,
    b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 148
    | .linuxRV => 152
    | _ => 159), x.refBytes⟩

def spaceBuffers : Space.Registered.Public :=
  ⟨b.space, b.request + 16, b.locator p, b.childSP p,
    b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 192
    | .linuxRV => 200
    | _ => 211)⟩

def timerRet := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 232
  | .linuxRV => 234
  | _ => 263)

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def recordCode : Region := ⟨b.record, RecordAt.Registered.fetchExtent p⟩
def copyCode : Region := ⟨b.copy, Copy.Registered.imageSize p + if p = .linuxRV then 2 else 0⟩
def spaceCode : Region := ⟨b.space,64⟩
def timerCode : Region := ⟨b.timer, (SetLossTimer.RFC9002.Registered.fetchImage (timerProfile p)).length⟩
def periodCode : Region := ⟨b.period,192⟩
def images : List Region :=
  [b.code p, b.recordCode p, b.copyCode p, b.spaceCode, b.timerCode p, b.periodCode]

end Buffers

structure Resolved {p : Profile} (l : Load p) (c : Calls p) : Prop where
  record : Child l c.record (linkMap p).recordEntry (linkMap p).record
  copy : Child l c.copy (linkMap p).copyEntry (linkMap p).copy
  space : Child l c.space (linkMap p).spaceEntry (linkMap p).space
  timer : (linkMap p).timerEntry = SetLossTimer.RFC9002.Artifact.entry (timerProfile p)
  caller : c.timer.site.symbol = "quic_record_sent"
  site : SetLossTimer.RFC9002.Artifact.callPC (timerProfile p) 0 c.timer.site = (linkMap p).timer.site
  slide : c.timer.slide = l.slide
  nested : c.space.actualEntry = c.timer.space

structure Geometry (p : Profile) (b : Buffers) : Prop where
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

end Quic.RecordSent.Registered
