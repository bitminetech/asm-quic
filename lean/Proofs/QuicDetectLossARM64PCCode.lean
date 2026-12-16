import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64PCPath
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

theorem PCStart.wrapper (h : PCStart a s) (e : Loaded l a) (z : PCEnv a d) :
    readsImage s.mem.read8 (buffers a).entry (fetchImage os.profile) := by
  let p := buffers a
  intro i hi
  rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
  exact z.wrapper i hi

theorem PCStart.child (h : PCStart a s) (z : PCEnv a d) :
    PersistentCongestion.ARM64.HasImage (d.load .persistent).actualEntry s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.image i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj hit
  unfold CCLost.relativeAddress at hit
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at hit
  have bound : i.val < 27 := i.isLt
  have there := address_inside _ z.installed.valid (show 4*i.val+j < 108 by omega)
  rcases hit with hit|hit
  · exact z.installed.arena _ hit there
  exact z.installed.stack _ (stack_in hit) there

theorem PCStart.return_align (h : PCStart a s) (e : Loaded l a) :
    (s.readReg64 (.gpr 30)).toNat % 4 = 0 := by
  have pc : reg s 30 = linkPC (buffers a) .persistent := h.link
  change (reg s 30).toNat % 4 = 0
  rw [pc,linkPC]
  have al := (e.wrapperImage ⟨146,by decide⟩).1
  simp only [buffers,e.caller]
  exact al

theorem PCStart.stack_align (h : PCStart a s) (e : Loaded l a) :
    s.sp.toNat % 16 = 0 := by
  have align := e.geometry.child_align (initial_align e)
  rw [child_sp,show os.profile.stack = 0 by cases os <;> rfl] at align
  rw [h.sp]
  exact align


theorem PCStart.span_ptr (h : PCStart a s) :
    PersistentCongestion.ARM64.spanPtr s = stackArg (buffers a) os.profile (spanOff os.profile) := by
  cases os <;> exact h.arg

theorem PCStart.linked (h : PCStart a s) (e : Loaded l a) (z : PCEnv a d) :
    PersistentCongestion.Linked.CallerImage (d.load .persistent) s.mem.read8 (connection a) :=
  (bound_calls e d).persistent_linked e.geometry (h.wrapper e z) (a.input.connArea e.geometry)

theorem pc_return (l : Load os.profile) :
    PersistentCongestion.Linked.returnPC l = continuation l := by
  cases os <;> rfl

end Quic.DetectLoss.Machine.ARM64
