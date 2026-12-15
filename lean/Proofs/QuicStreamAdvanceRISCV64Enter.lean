import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Prepare
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

def callTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 62]

theorem callTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ callTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [callTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 62 (by decide)
    simp

theorem enter (e : Loaded l a) (srv : Services a d) (ctl : Control a s) (pc : Located a s 62)
    (scratch : Scratch s) {u : Bytes} (mem : bytes a s = request (buffers a) u)
    (arg : HasWord s 10 (listAddress a)) (req : HasWord s 11 (slot (buffers a) 16))
    (view : View (buffers a) (arena a s) m) :
    ∃ t, Segment a d (callTrace (buffers a) (streamKey a)) s t ∧
      RemovalReady a d t (RangesRemove.count m (ranges (streamKey a))) ∧ View (buffers a) (arena a t) m := by
  let p := buffers a
  let t := removeStep l.actualEntry d.actualEntry s
  have pos := removalAddress e srv
  have target : address l.actualEntry 62 + sign_extend (m := 64) (578 : BitVec 21) = d.actualEntry := by
    rw [pos.1,buffer_entry e];exact pc_relative _ _ (dest := 640) (by decide +kernel)
  have step := one_remove e (locate e ctl pc) target
  have obs : observe (address l.actualEntry 62) 62 s = event p 62 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  simp only [obs] at step
  have same : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
  have vt : View p (arena a t) m := by unfold arena;rw [same];exact view
  have ct : Control a t := ctl.same step.2.2 (removal_keeps ctl.sp (by decide) (by decide) (by decide)) same
  have words := requestData (d := d) e t (same.trans mem)
  have link : t.regs.get? .x1 = some (Remove.returnPC d) := by
    rw [pos.2,buffer_entry e]
    exact (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)
  have pa : HasWord t 10 (listAddress a) := removal_keeps arg (by decide) (by decide) (by decide)
  have pr : HasWord t 11 (slot p 16) := removal_keeps req (by decide) (by decide) (by decide)
  have av : Scratch t := (((scratch.putReg _ _).putReg _ _).putReg _ _).putReg _ _
  refine ⟨t,Segment.straight (rawPath e step.1) (callTraceSafe e.geometry (tableFit a)),
    ⟨ct,step.2.1,link,pa,pr,av,words.1,words.2,?_⟩,vt⟩
  change ((mappedBytes (mapping a t) (listAddress a) 1).zeroExtend 64).toNat = _
  rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  exact countRead e vt

end Quic.StreamAdvance.RISCV64
