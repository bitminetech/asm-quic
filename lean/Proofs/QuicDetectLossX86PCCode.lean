import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCPath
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


variable {d : Children l} {off : Nat}

theorem PCStart.wrapper (h : PCStart a s) (e : Loaded l a) (z : PCEnv a d) :
    readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
  let p := buffers a
  apply h.writes.image
  · have same : fetchImage os.profile = x86Image := by cases os <;> rfl
    rw [same]
    simpa only [buffers,e.caller] using e.wrapperImage
  intro i hi
  exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)

theorem PCStart.child (h : PCStart a s) (z : PCEnv a d) :
    PersistentCongestion.X86_64.memoryImage (d.load .persistent).actualEntry s.mem = PersistentCongestion.X86_64.bytes := by
  rw [← z.image]
  unfold PersistentCongestion.X86_64.memoryImage
  apply List.map_congr_left
  intro i member
  have fit : i < 108 := List.mem_range.mp member
  have hit := offset_in z.installed.valid
    (show inside (pcCode (d.load .persistent)) (d.load .persistent).actualEntry 108 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) fit
  have safe : ¬ mutable os.profile (buffers a)
      (CCLost.relativeAddress (d.load .persistent).actualEntry i) := by
    rintro (st|sp)
    · exact z.installed.arena _ st hit
    · exact z.installed.stack _ (stack_in sp) hit
  exact congrArg UInt8.ofBitVec (h.writes _ safe)

theorem PCStart.stack_align (h : PCStart a s) (e : Loaded l a) :
    s.regs.rsp.toNat % 16 = 8 := by
  have align := e.geometry.child_align (initial_align e)
  rw [child_sp,show os.profile.stack = 8 by cases os <;> rfl] at align
  rw [h.sp]
  exact align


theorem PCStart.span_ptr (h : PCStart a s) :
    PersistentCongestion.X86_64.spanPtr s = stackArg (buffers a) os.profile (spanOff os.profile) := by
  cases os <;> exact h.arg

theorem PCStart.linked (h : PCStart a s) (e : Loaded l a) (z : PCEnv a d) :
    PersistentCongestion.Linked.CallerImage (d.load .persistent) s.mem.read (connection a) :=
  (bound_calls e d).persistent_linked e.geometry (h.wrapper e z) (a.input.connArea e.geometry)

theorem pc_return (l : Load os.profile) :
    PersistentCongestion.Linked.returnPC l = continuation l := by
  cases os <;> rfl

end Quic.DetectLoss.Machine.X86_64
