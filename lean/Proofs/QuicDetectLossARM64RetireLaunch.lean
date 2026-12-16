import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RetireWords
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

structure RetireStart (a : Invocation os) (s : State) (i : Nat) (item : Expected.Slot) : Prop extends Launched a .retire s where
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  ptr : reg s 21 = spacePtr a
  number : reg s 25 = largest a
  delay : reg s 22 = delayW a.input.x
  cutoff : reg s 23 = cutoffW a.input.x
  latest : reg s 26 = (latestLossW a.input.x (i+1))
  cursor : reg s 24 = (BitVec.ofNat 64 (i+1))
  first : getLocal (buffers a) s.mem 32 = (earliestW (prefixCursor a.input.x (i+1)).2)
  last : getLocal (buffers a) s.mem 40 = (lastW (prefixCursor a.input.x (i+1)).2)
  span : getLocal (buffers a) s.mem 48 = (bestW (prefixCursor a.input.x (i+1)).2)
  history : getLocal (buffers a) s.mem 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x (i+1)).1
  remaining : getLocal (buffers a) s.mem 24 = BitVec.ofNat 64 (prefixCursor a.input.x (i+1)).1.length

  stateArg : reg s 0 = (buffers a).state
  arg : reg s 1 = workWord (buffers a) 0
  words : RetireWords (buffers a) s.mem a.input.c item

def retireLaunchTrace (p : Buffers) : List Event :=
  [⟨p.entry+524,4,[]⟩,⟨p.entry+528,4,[]⟩]

theorem retireLaunch_run (e : Loaded l a)
    (h : RetireFrame a s i item 524) (words : RetireWords (buffers a) s.mem a.input.c item) :
    ∃ t, Steps (buffers a).entry (retireLaunchTrace (buffers a) ++ [callEvent (buffers a) .retire]) s t ∧
      RetireStart a t i item := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 0 (reg s 27),pc := s.pc+4}
  let t : State := {u with regs := u.regs.write 1 (u.sp+96),pc := u.pc+4}
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 528 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 532 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨131,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨132,by decide⟩ image h.running pcu trivial (.stop t))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ hi)
    have n1 : j ≠ 1#5 := fun hj => (by decide : ¬18 ≤ (1#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 0 _).write 1 _).read j = _
    simp [RegFile.read,RegFile.write,n0,n1]

  have ct : Control a t := ⟨h.running,h.sp,fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,_⟩ := launch_site e ct .retire pct
  refine ⟨_,path.append call,entered,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,h.base,?_,words⟩
  change s.sp+96 = _
  rw [h.sp];rfl

def retireSetup (p : Buffers) : List Event :=
  offsetTrace p ++ requestTrace p ++ retireLaunchTrace p ++ [callEvent p .retire]

theorem retire_start (e : Loaded l a)
    (h : Tracking a s i item 508 (prefixCursor a.input.x (i+1))) :
    ∃ t, Steps (buffers a).entry (retireSetup (buffers a)) s t ∧ RetireStart a t i item := by
  obtain ⟨u,one,hu,c,r⟩ := offsets_run e h
  obtain ⟨v,two,hv,words⟩ := request_run e hu c r
  obtain ⟨t,three,ht⟩ := retireLaunch_run e hv words
  exact ⟨t,by simpa only [retireSetup,List.append_assoc] using one.append (two.append three),ht⟩

end Quic.DetectLoss.Machine.ARM64
