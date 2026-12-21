import Proofs.QuicOnAckARM64TidyValues
import Expected.QuicOnAckARM64TidyEnv

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.ARM64 (read_word)
open Arm64
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Arm64.State}

open Quic.StreamAdvance.ARM64 (MemoryFrame)

theorem tidyHit {r : Region} (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have addr := Quic.HeapAlloc.Registered.offset_nat valid (d := i) (w := 1) hi (by decide)
  rw [Region.Contains,addr]
  omega

open Quic.RingTidy.ARM64 (ExecutionEntry metadata StoreSeparated)


theorem TidyStart.child (h : TidyStart a r n m slots s) (z : TidyEnv a) :
    Quic.RingTidy.ARM64.HasImage (a.b.child .tidy) s.mem := by
  apply z.image
  · intro v hv
    apply MemoryFrame.outside h.frame
    rintro (state|scratch)
    · exact (z.fixed v hv).1 state
    · exact (z.fixed v hv).2 scratch
  · exact MemoryFrame.perm h.frame

theorem tidySeparated (e : Loaded l a) (z : TidyEnv a) {v : Address}
    (ok : inside a.b.state v 8) : StoreSeparated (a.b.child .tidy) v := by
  intro i hi j hj same
  have entry := submem ok (tidyHit (subvalid e.geometry.state ok) (i := i) hi)
  rw [same] at entry
  exact (z.fixed _ (tidyHit z.valid (i := j) hj)).1 entry

theorem TidyStart.executionEntry (e : Loaded l a) (z : TidyEnv a) (h : TidyStart a r n m slots s) :
    ExecutionEntry (a.b.child .tidy) s := by
  have g := e.geometry
  obtain ⟨cap,hd,num⟩ := h.dimensions e
  have ptr : RingTidy.ARM64.metadata s = a.b.connection + 2200 := h.metadata
  have lo : inside a.b.state (RingTidy.ARM64.metadata s + 8) 8 := by
    rw [ptr,BitVec.add_assoc];exact g.connHit (d := 2208) (by decide) (by decide)
  have hi : inside a.b.state (RingTidy.ARM64.metadata s + 16) 8 := by
    rw [ptr,BitVec.add_assoc];exact g.connHit (d := 2216) (by decide) (by decide)
  refine ⟨h.pc,h.live,h.child z,?_,?_,?_,?_,?_,?_,h.frame.write e _ _ (.inl lo),
    h.frame.write e _ _ (.inl hi),tidySeparated e z lo,tidySeparated e z hi⟩
  · rw [h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simpa using g.fp_aligned
  · intro off hit
    apply h.frame.read e
    apply Or.inl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · rw [ptr,show ∀ x : Address, x+0 = x from fun _ => BitVec.add_zero _]
      exact g.connHit (d := 2200) (by decide) (by decide)
    · exact lo
    · exact hi
  · intro j hj
    rw [cap] at hj
    rw [h.address]
    exact h.frame.read e _ _ (.inl (h.shape.address g hj).1)
  · rw [cap];exact h.shape.limit
  · rw [hd,cap];exact (h.shape.start h.nonempty)
  · rw [num,cap];exact h.shape.bounded

end Quic.OnAck.ARM64
