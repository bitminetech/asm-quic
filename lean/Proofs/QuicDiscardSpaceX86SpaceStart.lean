import Proofs.QuicDiscardSpaceX86PN
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def spaceSetup (p : Buffers) : List Event := [⟨addr p.entry 26,4,[]⟩,⟨addr p.entry 30,5,[]⟩]

theorem space_start (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have bound : (space a).toNat < 3 := valid_space (p := buffers a) (mem := (bytes a.initial.mem)) a.input
  have code := canonical_code e
  let u := scalar p.entry s 26
  let t := scalar p.entry u 30
  have path := scalarStep (s := s) 26 (by decide) (h.image e) h.pc h.running code
    (fun bad => False.elim ((by decide : 26 ≠ 257) bad)) (scalarStep (s := u) 30 (by decide) (h.image e) rfl h.running code
      (fun bad => False.elim ((by decide : 30 ≠ 257) bad)) (.stop t))
  have c : Control a t := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,view⟩ := launch_site e targets c .space rfl
  refine ⟨_,path.append call,entered,h.base,h.request,h.connPtr,?_,?_,bound,view.trans h.view⟩
  · change s.regs.rbp + 8 = _
    rw [h.request];rfl
  · change s.regs.rsp + 32 = _
    rw [h.sp];cases os <;> rfl

end Quic.DiscardSpace.Machine.X86_64
