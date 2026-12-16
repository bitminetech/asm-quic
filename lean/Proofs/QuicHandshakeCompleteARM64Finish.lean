import Proofs.QuicHandshakeCompleteARM64ExitFrame

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

def finishTrace (p : Buffers) := ⟨p.entry + 104,4,[]⟩ :: returnTrace p

theorem finish_run (e : Loaded l a) (h : Control a s) (pc : AtSite a s 104) :
    ∃ t, Steps (buffers a).entry (finishTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar s 26
  have c : Control a u := by
    refine ⟨h.running,h.sp,⟨h.fixed.1,?_⟩,h.saved,h.writes⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    change (s.regs.write 0 0).read j = _
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    have n0 : j ≠ 0#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n0]
  have next : u.pc = p.entry + 108 := by
    change s.pc + 4 = _
    change s.pc = p.entry + 104 at pc
    rw [pc,BitVec.add_assoc];rfl
  obtain ⟨t,path,done,same⟩ := return_run e c next rfl
  exact ⟨t,scalarStep (s := s) ⟨26,by decide⟩ (h.image e) h.running pc trivial path,done,same⟩

end Quic.HandshakeComplete.Machine.ARM64
