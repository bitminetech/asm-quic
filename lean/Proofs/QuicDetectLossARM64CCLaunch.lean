import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CCStage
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


variable {d : Children l} {off : Nat}

structure CCStart (a : Invocation os) (s : State) : Prop extends Launched a .congestion s where
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) a.input.x.occupied.length (arena a s)
  connPtr : reg s 19 = (connection a)
  span : getLocal (buffers a) s.mem 48 = (spanWord a.input.x)
  conn : reg s 0 = connection a
  arg : reg s 1 = workWord (buffers a) 0
  now : reg s 2 = (buffers a).state+208
  word : getWork (buffers a) s.mem 0 = lossWord a.input.x

def ccLaunchTrace (p : Buffers) : List Event :=
  [⟨p.entry+548,4,[]⟩,⟨p.entry+552,4,[]⟩,⟨p.entry+556,4,[]⟩]

theorem ccLaunch_run (e : Loaded l a)
    (h : CCFrame a s 548) (idx : getWork (buffers a) s.mem 0 = lossWord a.input.x) :
    ∃ t, Steps (buffers a).entry (ccLaunchTrace (buffers a) ++ [callEvent (buffers a) .congestion]) s t ∧
      CCStart a t := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}
  let v : State := {u with regs := u.regs.write 1 (u.sp+96),pc := u.pc+4}
  let t : State := {v with regs := v.regs.write 2 (reg v 27+208),pc := v.pc+4}
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 552 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 556 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 560 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have tail : Steps p.entry [observe p.entry 138 u, observe p.entry 139 v] u t :=
    scalarStep (s := u) ⟨138,by decide⟩ image h.running pcu trivial
      (scalarStep (s := v) ⟨139,by decide⟩ image h.running pcv trivial (.stop t))
  have path := scalarStep (s := s) ⟨137,by decide⟩ image h.running h.pc trivial tail
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ hi)
    have n1 : j ≠ 1#5 := fun hj => (by decide : ¬18 ≤ (1#5).toNat) (hj ▸ hi)
    have n2 : j ≠ 2#5 := fun hj => (by decide : ¬18 ≤ (2#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 0 _).write 1 _).write 2 _).read j = _
    simp [RegFile.read,RegFile.write,n0,n1,n2]
  have ct : Control a t := ⟨h.running,h.sp,fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,_⟩ := launch_site e ct .congestion pct
  refine ⟨_,path.append call,entered,h.progress,h.connPtr,h.span,h.connPtr,?_,?_,idx⟩
  · change s.sp+96 = _
    rw [h.sp];rfl
  · change reg s 27+208 = _
    rw [h.base]

def ccSetup (p : Buffers) := ccStageTrace p ++ ccLaunchTrace p ++ [callEvent p .congestion]

theorem cc_start (e : Loaded l a) (h : CCFrame a s 544) :
    ∃ t, Steps (buffers a).entry (ccSetup (buffers a)) s t ∧ CCStart a t := by
  obtain ⟨u,store,hu,idx⟩ := cc_stage e h
  obtain ⟨t,call,ht⟩ := ccLaunch_run e hu idx
  exact ⟨t,by simpa only [ccSetup,List.append_assoc] using store.append call,ht⟩

end Quic.DetectLoss.Machine.ARM64
