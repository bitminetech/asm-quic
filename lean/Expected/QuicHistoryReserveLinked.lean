import Expected.QuicHistoryReserveResources
import Expected.QuicHeapAllocLinked
import Expected.QuicHeapFreeLinked

namespace Quic.HistoryReserve.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
set_option maxRecDepth 16000

def platform : Profile → Linked.Profile
  | .linuxArm => .linuxArm
  | .linuxX86 => .linuxX86
  | .linuxRV => .linuxRV
  | .windowsX86 => .windowsX86
  | .windowsArm => .windowsArm
  | .macosArm => .macosArm
  | .macosX86 => .macosX86

def body (p : Profile) := Linked.image (platform p)
def text (p : Profile) := body p ++ Linked.fetchPadding (platform p)
def site (p : Profile) := Linked.incoming (platform p)
def entry (p : Profile) := Linked.entry (platform p)
def setup (p : Profile) := (site p).setup.flatMap Prod.snd
def invocation (p : Profile) := setup p ++ (site p).encoding ++ (site p).continuation

inductive Child
  | alloc | free
  deriving DecidableEq, Repr

def branch (p : Profile) : Child → Linked.NestedCall
  | .alloc => (Linked.nested (platform p))[0]'(by cases p <;> decide)
  | .free => (Linked.nested (platform p))[1]'(by cases p <;> decide)

def callPC (p : Profile) (c : Child) := entry p + BitVec.ofNat 64 (branch p c).offset

def target (p : Profile) (c : Child) := (branch p c).destination

def allocEdge (p : Profile) : HeapAlloc.Registered.Edge :=
  let c := branch p .alloc
  ⟨c.destination,callPC p .alloc,c.instruction,c.continuation⟩

def freeEdge (p : Profile) : HeapFree.Registered.Edge :=
  let c := branch p .free
  ⟨c.destination,callPC p .free,c.instruction,c.continuation⟩

def SameImage {p : Profile} (l : Load p) (c : Child) (child : Load p) : Prop :=
  child.linkedCall = callPC p c ∧ child.linkedEntry = target p c ∧ child.slide = l.slide

def callWord (bs : List UInt8) :=
  bs[0]!.toNat + 256 * bs[1]!.toNat + 65536 * bs[2]!.toNat + 16777216 * bs[3]!.toNat

/-- Decode a direct BL, CALL rel32 or JAL ra and its signed displacement. -/
def displacement (p : Profile) (bs : List UInt8) : Option Address :=
  let w := callWord bs
  match p with
  | .linuxArm | .windowsArm | .macosArm =>
    if bs.length = 4 ∧ w / 2^26 = 37 then some ((BitVec.ofNat 28 (4*w)).signExtend 64) else none
  | .linuxRV =>
    if bs.length = 4 ∧ w % 4096 = 239 then
      some ((BitVec.ofNat 21 ((w / 2^31)*2^20 + (w / 4096 % 256)*4096 +
        (w / 2^20 % 2)*2048 + (w / 2^21 % 1024)*2)).signExtend 64)
    else none
  | _ => if bs.length = 5 ∧ bs[0]! = 0xe8 then
      some (5 + (BitVec.ofNat 32 (callWord bs.tail)).signExtend 64) else none

def contiguous : Nat → List (Nat × List UInt8) → Nat → Bool
  | start, [], stop => start == stop
  | start, (pc,op)::rest, stop =>
    start == pc && !op.isEmpty && contiguous (start+op.length) rest stop

def branchMatch (p : Profile) (c : Child) : Bool :=
  let a := branch p c
  let bytes := a.instruction ++ a.continuation
  (body p |>.drop a.offset |>.take bytes.length) == bytes &&
    displacement p a.instruction == some (target p c - callPC p c) &&
    a.instruction.length == p.callLength && !a.continuation.isEmpty

def bound (p : Profile) : Bool :=
  let s := site p
  contiguous (s.site - (setup p).length) s.setup s.site && s.setup.length == 8 &&
    displacement p s.encoding == some (entry p - BitVec.ofNat 64 s.site) &&
    s.encoding.length == p.callLength && !s.continuation.isEmpty &&
    (Linked.nested (platform p)).length == 2 && branchMatch p .alloc && branchMatch p .free

end Quic.HistoryReserve.Registered
