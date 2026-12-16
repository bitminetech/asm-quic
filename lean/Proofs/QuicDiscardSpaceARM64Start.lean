import Proofs.QuicDiscardSpaceLoans
import Proofs.QuicDiscardSpaceARM64Boot
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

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
  refine ⟨launch_run a s (h.image e) h.running k pc,⟨rfl,h.running,h.sp,rfl,?_,h.saved,h.writes⟩,fun _ _ => rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
  change (s.regs.write 30 (linkPC p k)).read j = _
  rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
  simp [RegFile.read,RegFile.write,n30]

theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,by simp only [buffers,e.caller],e.geometry.codeValid⟩

end Quic.DiscardSpace.Machine.ARM64
