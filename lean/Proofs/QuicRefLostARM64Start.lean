import Proofs.QuicRefLostARM64Find
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




structure Launched (a : Invocation os) (k : Site) (s : State) : Prop where
  pc : s.pc = childEntry (buffers a) k
  running : s.status = .Running
  sp : s.sp = frame (buffers a)
  link : reg s 30 = linkPC (buffers a) k
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

theorem launch_site (e : Loaded l a) (h : Control a s)
    (k : Site) (pc : AtSite a s (callOffset k)) :
    let t := launch (buffers a) k s
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ Launched a k t ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  refine ⟨launch_run e h k pc,⟨rfl,h.running,h.sp,rfl,?_,h.saved,h.writes⟩,fun _ _ => rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  change (s.regs.write 30 (linkPC p k)).read j = _
  rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
  simp [RegFile.read,RegFile.write,n30]


structure FindStart (a : Invocation os) (s : State) : Prop extends Launched a .find s where
  state : reg s 0 = (buffers a).state
  arg : reg s 1 = (buffers a).request
  base : reg s 19 = (buffers a).state
  refPtr : reg s 20 = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  out : reg s 2 = (buffers a).arg os.profile

theorem find_start (e : Loaded l a) (h : FindReady a s) :
    let t := launch (buffers a) .find s
    Steps (buffers a).entry [callEvent (buffers a) .find] s t ∧ FindStart a t := by
  obtain ⟨run,entered,_⟩ := launch_site e h.toControl _ h.pc
  exact ⟨run,entered,h.state, h.arg, h.base, h.refPtr, h.stack, h.out⟩

def prefixTrace (p : Buffers) (ref : Address) (k : UInt8) :=
  openTrace p ref k ++ [findSetup p] ++ [callEvent p .find]

theorem prefix_run (e : Loaded l a)
    {mask : Address} (tracked : route (tag a) = .lookup mask) :
    ∃ t, Steps (buffers a).entry (prefixTrace (buffers a) (frameRef a) (tag a)) a.initial t ∧
      FindStart a t ∧ reg t 22 = mask := by
  obtain ⟨s,run,arrived⟩ := dispatch tracked e
  change Testing a s 212 ∧ reg s 22 = mask at arrived
  obtain ⟨h,bits⟩ := arrived
  obtain ⟨u,step,ready,held⟩ := find_ready e h.toGate bits h.pc
  obtain ⟨call,start⟩ := find_start e ready
  exact ⟨_,(run.append step).append call,start,held⟩

end Quic.RefLost.ARM64
