import Proofs.QuicStreamDropRISCV64
import Proofs.QuicStreamDropChild
import Proofs.QuicStreamResetLocalRISCV64Call
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}


variable {d : D.Links .linuxRV}

def childArgs (a : Invocation) (s : RAMMachine) :
    StreamDrop.Registered.Buffers :=
  ⟨a.callee.actualEntry,a.heapLoad.actualEntry,reg s .x10, reg s .x11, reg s .x2, reg s .x1,(buffers a).extent⟩

def childCall (a : Invocation) (s : RAMMachine)
    (input : D.Input (bytes a s) (childArgs a s)) : StreamDrop.RISCV64.Invocation :=
  ⟨s,a.callee,a.heapLoad,(buffers a).extent,a.physical,a.footprint,input⟩

theorem keptRead (m : MemoryFrame (allowed (buffers a)) (bytes a a.initial) (bytes a s))
    (v : Address) (out : ¬ allowed (buffers a) v) : mappedRead a.physical s v = mappedRead a.physical a.initial v := by
  have eq := m v out
  unfold bytes mappedBytesView at eq
  simpa [v.isLt] using congrArg UInt8.toBitVec eq

theorem childCoordinates (e : Loaded l a) (atD : AtDrop a s) :
    childArgs a s = (buffers a).drop .linuxRV := by
  have ret := (e.link.targets e.incoming.1).2
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := atD.ctl.sp
  have st : s.regs.get? .x10 = some (buffers a).state := atD.ctl.state
  have off : s.regs.get? .x11 = some (buffers a).offset := atD.ctl.offset
  unfold childArgs reg
  rw [sp,st,off,atD.link,ret,← e.link.drop,← e.link.release]
  rfl

theorem aligned (e : Loaded l a) : (buffers a).frame.toNat % 16 = 0 := by
  rw [e.geometry.frameMod]
  exact e.stackAligned

theorem establish (e : Loaded l a) (access : Access a d) (atD : AtDrop a s)
    (input : D.Input (bytes a s) (childArgs a s)) :
    StreamDrop.RISCV64.Ready a.callee (childCall a s input) := by
  let p := buffers a
  let q := p.drop .linuxRV
  let c := childCall a s input
  have g : Geometry .linuxRV p := e.geometry
  have coords : StreamDrop.RISCV64.buffers c = q := childCoordinates e atD
  have memory := atD.ctl.memory
  have same := keptRead memory
  obtain ⟨incoming,setup⟩ := Site.transfer e.geometry access.site same
  have dispatch := transferDispatch e.geometry access.dispatch same
  have receiver : d.receiver.actualEntry = (p.receiver .linuxRV).entry :=
    (access.dispatch.resolved.targets e.link.drop access.site.1).1
  have dropSafe : ∀ i < (q.code .linuxRV).size, ¬ allowed p (a.callee.actualEntry + BitVec.ofNat 64 i) := by
    intro i hi
    rw [← e.link.drop]
    exact g.imageSafe (r := (q.code .linuxRV)) (by simp [q,images]) _ (within g.child.codeValid hi)
  have heapSafe : ∀ i < (q.callee .linuxRV).size, ¬ allowed p (a.heapLoad.actualEntry + BitVec.ofNat 64 i) := by
    intro i hi
    rw [← e.link.release]
    exact g.imageSafe (r := (q.callee .linuxRV)) (by simp [q,images]) _ (within g.child.heapCodeValid hi)
  have rxSafe : ∀ i < ((p.receiver .linuxRV).code .linuxRV).size,
      ¬ allowed p (d.receiver.actualEntry + BitVec.ofNat 64 i) := by
    intro i hi
    rw [receiver]
    exact g.imageSafe (r := ((p.receiver .linuxRV).code .linuxRV)) (by simp [images]) _
      (within g.room.child.codeValid hi)
  change StreamDrop.RISCV64.Ready a.callee c
  refine ⟨?_,⟨d,?_⟩,?_⟩
  · have carry (u : RAMMachine) (h : StreamDrop.RISCV64.CallFrame c u) : CallFrame a u :=
      atD.frame.transport (fun r keep n1 n2 => h.keep r (fun k => keep (.inl k)) n1 n2)
        h.2 h.retains h.present.1 h.present.2
    refine ⟨rfl,atD.pc,atD.link,?_,e.link.linked,?_,?_,?_,access.codeAligned,access.returnAligned,
      ?_,?_,?_,fun u h => e.live _ (carry u h),fun u h => e.translation _ (carry u h),
      fun u h => access.wrapperFetch _ (carry u h),fun u h => access.calleeFetch _ (carry u h),
      ?_,?_,?_,?_,?_⟩
    · intro r hit
      change (s.regs.get? r).isSome
      have sp : s.regs.get? .x2 = some (frame p) := atD.ctl.sp
      have st : s.regs.get? .x10 = some p.state := atD.ctl.state
      have off : s.regs.get? .x11 = some p.offset := atD.ctl.offset
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl|rfl|rfl <;> simp [sp,st,off]
    · rw [coords]; exact incoming
    · rw [coords]; exact g.child
    · rw [coords]; exact aligned e
    · exact fun i hi => (same _ (dropSafe i hi)).trans (access.wrapperCode i hi)
    · exact fun i hi => (same _ (heapSafe i hi)).trans (access.calleeCode i hi)
    · intro v h; rw [coords] at h; exact access.codeProtected v h
    · intro v w n h; rw [coords] at h; exact access.writeInjective v w n h
    · intro v n h; rw [coords] at h; exact access.writeLinear v n h
    · intro v n h; rw [coords] at h; exact access.writesApart v n h
    · intro u f v n h; rw [coords] at h; exact access.loads _ (carry u f) v n h
    · intro u f v n h; rw [coords] at h; exact access.stores _ (carry u f) v n h
  · have carry (u : RAMMachine) (h : StreamDrop.RISCV64.CallFrame c u) : CallFrame a u :=
      atD.frame.transport (fun r keep n1 n2 => h.keep r (fun k => keep (.inl k)) n1 n2)
        h.2 h.retains h.present.1 h.present.2
    refine ⟨?_,access.rxCodeAligned,access.rxReturnAligned,?_,?_,
      fun u h => access.rxReceiverFetch _ (carry u h),?_,?_,?_,?_,?_⟩
    · rw [coords]; exact dispatch
    · exact fun i hi => (same _ (rxSafe i hi)).trans (access.rxReceiverCode i hi)
    · intro v h; rw [coords] at h; exact access.rxProtectedCode v h
    · intro v w n h; rw [coords] at h; exact access.rxWriteInjective v w n h
    · intro v n h; rw [coords] at h; exact access.rxWriteLinear v n h
    · intro v n h; rw [coords] at h; exact access.rxWritesApart v n h
    · intro u f v n h; rw [coords] at h; exact access.rxLoads _ (carry u f) v n h
    · intro u f v n h; rw [coords] at h; exact access.rxStores _ (carry u f) v n h
  · rw [coords]; exact setup

end Quic.StreamResetLocal.RISCV64
