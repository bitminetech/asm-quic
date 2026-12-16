import Proofs.QuicDiscardSpaceARM64Call
import Proofs.QuicDiscardSpaceView
import Proofs.QuicDiscardSpaceARM64First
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


open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def Fixed (a : Invocation os) (s : State) : Prop :=
  s.vregs = a.initial.vregs ∧
  ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 →
    j ≠ 23#5 → j ≠ 24#5 → j ≠ 25#5 → j ≠ 26#5 → j ≠ 27#5 → j ≠ 28#5 →
    j ≠ 29#5 → j ≠ 30#5 → s.regs.read j = a.initial.regs.read j

structure Control (a : Invocation os) (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = frame (buffers a)
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

theorem Control.image (h : Control a s) (e : Loaded l a) :
    HasImage (buffers a).entry s.mem := by
  apply keep_image h.writes
  · simpa only [buffers,e.caller] using e.wrapperImage
  intro i lt
  apply e.geometry.protect_code
  apply address_inside _ e.geometry.codeValid
  change i < ((buffers a).code os.profile).size
  rw [code_size]
  exact lt

end Quic.DiscardSpace.Machine.ARM64
