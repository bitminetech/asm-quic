import Proofs.QuicDiscardSpaceARM64Clear
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



structure TimerStart (a : Invocation os) (s : State) : Prop extends Launched a .timer s where
  conn : reg s 0 = connection a
  now : reg s 1 = (buffers a).state + 208

def timerSetup (p : Buffers) : List Event := [⟨p.entry + 176,4,[]⟩, ⟨p.entry + 180,4,[]⟩, callEvent p .timer]

theorem start_timer (e : Loaded l a)
    {m : Bytes} (h : ResetAt a s 176 m) :
    ∃ t, Steps (buffers a).entry (timerSetup (buffers a)) s t ∧
      TimerStart a t ∧ View (buffers a) (arena a t) m := by
  let p := buffers a

  let u := scalar s 44
  let t := scalar u 45
  have pc : s.pc = p.entry + 176 := h.pc
  have next : u.pc = p.entry + 180 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have last : AtSite a t (callOffset .timer) := by
    change u.pc + 4 = p.entry + 184
    rw [next,BitVec.add_assoc]; rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 0 (reg s 19)).write 1 (reg u 27 + 208)).read j = _
    have n1 : j ≠ 1#5 := by bv_omega
    have n0 : j ≠ 0#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n1,n0]
  have ctl : Control a t := ⟨h.running,h.sp,fixed,h.saved,h.writes⟩
  have path := scalarStep (s := s) ⟨44,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := u) ⟨45,by decide⟩ (h.image e) h.running next trivial (.stop t))
  obtain ⟨call,entered,stack⟩ := launch_site e ctl .timer last
  exact ⟨_,path.append call,⟨entered,h.connPtr,congrArg (· + 208) h.base⟩,stack.trans h.view⟩

end Quic.DiscardSpace.Machine.ARM64
