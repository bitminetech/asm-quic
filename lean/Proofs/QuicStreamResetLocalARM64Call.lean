import Proofs.QuicStreamResetLocalWindow
import Expected.QuicStreamResetLocalARM64Access
import Proofs.QuicStreamResetLocalARM64Prepare
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}


structure AtDrop {os : OS} (a : Invocation os) (t : State) : Prop where
  pc : t.pc = a.callee.actualEntry
  link : reg t 30 = continuation a.callee
  ctl : Control a t

def callEvent (p : Buffers) : Event := (⟨p.entry + 68,4,[]⟩ : Event)

theorem invoke (e : Loaded l a) (ctl : Control a s) (pc : s.pc = (buffers a).entry + 68) :
    let p := buffers a
    ∃ t, Steps p.entry [callEvent p] s t ∧ AtDrop a t ∧
      ∀ i < p.extent, current a t i = current a s i := by
  let p := buffers a
  obtain ⟨dest,ret⟩ := e.link.targets e.incoming.1
  let t := scalar s 17
  have run := scalarStep (s := s) ⟨17,by decide⟩ (ctl.image e) ctl.live pc trivial (.stop t)
  refine ⟨t,run,⟨?_,?_,ctl.keep e rfl rfl rfl ?_ rfl rfl
    (StreamDrop.ARM64.MemoryFrame.refl _ _)⟩,fun _ _ => rfl⟩
  · change s.pc + 44 = _
    rw [pc,dest,BitVec.add_assoc]
    cases os <;> rfl
  · change s.pc + 4 = _
    rw [pc,ret,BitVec.add_assoc]
    cases os <;> rfl
  · intro j _ _ diff
    change (s.regs.write 30 _).read j = _
    simp [RegFile.write,RegFile.read,diff]

end Quic.StreamResetLocal.ARM64
