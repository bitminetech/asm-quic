import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RetireWords
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

structure RetireStart (a : Invocation) (s : RAMMachine) (i : Nat) (item : Expected.Slot) : Prop extends Launched a .retire s where
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  ptr : HasWord s 19 (spacePtr a)
  number : HasWord s 23 (largest a)
  delay : HasWord s 20 (delayW a.input.x)
  cutoff : HasWord s 21 (cutoffW a.input.x)
  latest : HasWord s 24 (latestLossW a.input.x (i+1))
  cursor : HasWord s 22 (BitVec.ofNat 64 (i+1))
  first : getLocal (buffers a) (bytes a s) 32 = (earliestW (prefixCursor a.input.x (i+1)).2)
  last : getLocal (buffers a) (bytes a s) 40 = (lastW (prefixCursor a.input.x (i+1)).2)
  span : getLocal (buffers a) (bytes a s) 48 = (bestW (prefixCursor a.input.x (i+1)).2)
  history : getLocal (buffers a) (bytes a s) 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x (i+1)).1
  remaining : getLocal (buffers a) (bytes a s) 24 = BitVec.ofNat 64 (prefixCursor a.input.x (i+1)).1.length

  stateArg : HasWord s 10 ((buffers a).state)
  arg : HasWord s 11 (workWord (buffers a) 0)
  words : RetireWords (buffers a) (bytes a s) a.input.c item

def retireLaunchTrace (p : Buffers) := [event p 438,event p 440]

theorem retireLaunch_run (e : Loaded l a)
    (h : RetireFrame a s i item 438) (words : RetireWords (buffers a) (bytes a s) a.input.c item) :
    ∃ t, Steps (buffers a).entry (retireLaunchTrace (buffers a) ++ [callEvent (buffers a) .retire]) s t ∧
      RetireStart a t i item := by
  let p := buffers a
  have pc : At (a := a) l s 438 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 438 s 10 ((buffers a).state)
  have move := move_reg (src := 25) (dst := 10) e pc (by decide) (by decide) (by decide)
    ((buffers a).state) h.base rfl
  have cu : At (a := a) l u 440 := move.2
  let t := regStep l.actualEntry 440 u 11 (frame p + 112)
  have arg := one_addi (src := 2) (dst := 11) e cu (by decide) (by decide) (by decide)
    (frame p) (regStep_keeps h.sp (by decide) (by decide) (by decide)) 112 rfl
  have ct : Control a t := ⟨regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),arg.2.frame,h.saved,h.writes⟩
  have pct : AtSite a t (callOffset .retire) := by unfold AtSite;rw [buffer_entry e];exact arg.2.pc
  obtain ⟨call,entered,_⟩ := launch_site e ct .retire pct h.scratch.regStep.regStep
  have path : Steps p.entry (retireLaunchTrace p) s t := by
    unfold retireLaunchTrace event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    exact move.1.append arg.1
  have conn : HasWord u 10 ((buffers a).state) := word_set (by decide) _
  have inp : HasWord t 11 (frame p+112) := word_set (by decide) _
  refine ⟨_,path.append call,entered,h.atSlot,h.progress,
    launch_word p .retire (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    launch_word p .retire (regStep_keeps conn (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    launch_word p .retire inp (by decide) (by decide) (by decide),words⟩

def retireSetup (p : Buffers) : List Event :=
  offsetTrace p ++ requestTrace p ++ retireLaunchTrace p ++ [callEvent p .retire]

theorem retire_start (e : Loaded l a)
    (h : Tracking a s i item 424 (prefixCursor a.input.x (i+1))) :
    ∃ t, Steps (buffers a).entry (retireSetup (buffers a)) s t ∧ RetireStart a t i item := by
  obtain ⟨u,one,hu,c,r⟩ := offsets_run e h
  obtain ⟨v,two,hv,words⟩ := request_run e hu c r
  obtain ⟨t,three,ht⟩ := retireLaunch_run e hv words
  exact ⟨t,by simpa only [retireSetup,List.append_assoc] using one.append (two.append three),ht⟩

end Quic.DetectLoss.Machine.RISCV64
