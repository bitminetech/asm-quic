import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64PCGate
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

structure PCStart (a : Invocation os) (s : State) : Prop extends Launched a .persistent s where
  reduced : Reduced a.input (arena a s)
  span : getLocal (buffers a) s.mem 48 = (spanWord a.input.x)
  conn : reg s 0 = connection a
  arg : reg s 1 = slot (buffers a) 160

def pcSetup (p : Buffers) : List Event :=
  [⟨p.entry+572,4,[]⟩,⟨p.entry+576,4,[]⟩] ++ [callEvent p .persistent]

theorem pc_start (e : Loaded l a) (h : PCFrame a s 572) :
    ∃ t, Steps (buffers a).entry (pcSetup (buffers a)) s t ∧ PCStart a t := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 0 (reg s 19),pc := s.pc+4}
  let t : State := {u with regs := u.regs.write 1 (u.sp+160),pc := u.pc+4}
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 576 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 580 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨143,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨144,by decide⟩ image h.running pcu trivial (.stop t))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n0 : j ≠ 0#5 := fun hj => (by decide : ¬18 ≤ (0#5).toNat) (hj ▸ hi)
    have n1 : j ≠ 1#5 := fun hj => (by decide : ¬18 ≤ (1#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 0 _).write 1 _).read j = _
    simp [RegFile.read,RegFile.write,n0,n1]
  have ct : Control a t := ⟨h.running,h.sp,fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,_⟩ := launch_site e ct .persistent pct
  refine ⟨_,path.append call,entered,h.reduced,h.span,h.connPtr,?_⟩
  change s.sp+160 = _
  rw [h.sp];rfl

end Quic.DetectLoss.Machine.ARM64
