import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireWords
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

structure RetireStart (a : Invocation os) (s : Cpu) (i : Nat) (item : Expected.Slot) : Prop extends Launched a .retire s where
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  ptr : s.regs.r12 = spacePtr a
  number : s.mem.readSize .q (slot (buffers a) 16) = largest a
  delay : s.regs.r13 = delayW a.input.x
  cutoff : s.mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : s.mem.readSize .q (slot (buffers a) 24) = (latestLossW a.input.x (i+1))
  cursor : s.mem.readSize .q (slot (buffers a) 8) = (BitVec.ofNat 64 (i+1))
  first : s.mem.readSize .q (slot (buffers a) 80) = (earliestW (prefixCursor a.input.x (i+1)).2)
  last : s.mem.readSize .q (slot (buffers a) 88) = (lastW (prefixCursor a.input.x (i+1)).2)
  span : s.mem.readSize .q (slot (buffers a) 96) = (bestW (prefixCursor a.input.x (i+1)).2)
  history : s.mem.readSize .q (slot (buffers a) 64) = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x (i+1)).1
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 (prefixCursor a.input.x (i+1)).1.length

  stateArg : s.regs.rdi = (buffers a).state
  arg : s.regs.rsi = workWord (buffers a) 0
  words : RetireWords (buffers a) s.mem a.input.c item

def retireLaunchTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 618,3,[]⟩,⟨addr p.entry 621,5,[]⟩]

theorem retireLaunch_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : RetireFrame a s i item 618) (words : RetireWords (buffers a) s.mem a.input.c item) :
    ∃ t, Steps (buffers a).entry (retireLaunchTrace (buffers a) ++ [callEvent (buffers a) .retire]) s t ∧
      RetireStart a t i item := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with rdi := s.regs.r15},rip := addr p.entry 621}
  let t : Cpu := {u with regs := {u.regs with rsi := u.regs.rsp+32},rip := addr p.entry 626}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (retireLaunchTrace p) s t :=
    scalarStep (s := s) 618 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 618 ≠ 708) h))
      (scalarStep (s := u) 621 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 621 ≠ 708) h)) (.stop t))
  have ct : Control a t := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,view⟩ := launch_site e targets ct .retire rfl
  have keep (i : Nat) (fit : i+8 ≤ 176) :
      (launch p .retire t).mem.readSize .q (slot p i) = s.mem.readSize .q (slot p i) :=
    pushed_keep p s.mem (linkPC p .retire) fit
  refine ⟨_,path.append call,entered,h.atSlot,h.progress.reframe view,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (keep 16 (by decide)).trans h.number,
    h.delay,
    (keep 0 (by decide)).trans h.cutoff,
    (keep 24 (by decide)).trans h.latest,
    (keep 8 (by decide)).trans h.cursor,
    (keep 80 (by decide)).trans h.first,
    (keep 88 (by decide)).trans h.last,
    (keep 96 (by decide)).trans h.span,
    (keep 64 (by decide)).trans h.history,
    (keep 72 (by decide)).trans h.remaining,h.base,?_,
    ⟨(keep 32 (by decide)).trans words.connection,(keep 40 (by decide)).trans words.packet,
      (keep 48 (by decide)).trans words.lost⟩⟩
  change s.regs.rsp+32 = _
  rw [h.sp];rfl

def retireSetup (p : Buffers) : List Event :=
  offsetTrace p ++ requestTrace p ++ retireLaunchTrace p ++ [callEvent p .retire]

theorem retire_start (e : Loaded l a) (targets : Targets (buffers a))
    (h : Tracking a s i item 590 (prefixCursor a.input.x (i+1))) :
    ∃ t, Steps (buffers a).entry (retireSetup (buffers a)) s t ∧ RetireStart a t i item := by
  obtain ⟨u,one,hu,c,r⟩ := offsets_run e targets h
  obtain ⟨v,two,hv,words⟩ := request_run e targets hu c r
  obtain ⟨t,three,ht⟩ := retireLaunch_run e targets hv words
  exact ⟨t,by simpa only [retireSetup,List.append_assoc] using one.append (two.append three),ht⟩

end Quic.DetectLoss.Machine.X86_64
