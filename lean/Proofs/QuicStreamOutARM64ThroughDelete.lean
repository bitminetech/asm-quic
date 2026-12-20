import Proofs.QuicStreamOutARM64DeleteBack

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


variable {q : Quic.StreamOut.State}

def deleteJump (b : Buffers) : Event := ⟨b.entry+908,4,[]⟩

theorem returnLoss (e : Loaded l a) (src : DataAt a s 908 q) :
    ∃ t, Path engine os.profile a.b [deleteJump a.b] s t ∧
      DataAt a t 828 q ∧ Scoped os.profile a.b [deleteJump a.b] := by
  have h : Active a s 908 q.wire.length := src.1
  have path := at_inst908 (s := s) e h.frame h.live h.pc
  have pc : s.pc = a.b.entry+908 := h.pc
  have dest : s.pc+(-80) = a.b.entry+828 := by rw [pc,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [deleteJump a.b] s (inst908 s) at path
  rw [inst908,dest] at path
  let t := {s with pc := a.b.entry+828}
  have next : Active a t 828 q.wire.length :=
    ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩
  refine ⟨t,path,src.step next rfl,?_⟩
  exact .cons (e.geometry.observed (d := 908) (by rw [size os];decide) (by decide) noAccess) .empty

noncomputable def deletePath (α : Type) (p : Profile) (b : Buffers) (count : Nat) :
    List (Observation (Sum RemoveLog α)) :=
  (deleteSetupLog p b).map Observation.step ++
    ([.step (callEvent b .remove)] ++
      ([.nested .remove (.inl (deleteLog p b count))] ++ [.step (deleteJump b)]))

theorem deleteCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) {count : Nat}
    (pos : 0 < count) (fit : count ≤ 4) :
    cost (removeCharge charge) (deletePath α p b count) ≤ 57 := by
  have bound := deleteLog_bound p b pos fit
  change 1+(1+(1+(1+(1+((deleteLog p b count).length + (1+0)))))) ≤ 57
  omega

theorem throughDelete (e : Loaded l a) (z : RemoveImage a) (rest : Children Arm64.State)
    (src : DataAt a s 888 q) (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    ∃ t, Route engine os.profile a.b (removeChildren a rest)
      (deletePath rest.Log os.profile a.b q.losses.count) s t ∧ DataAt a t 828 (deleteHead q) := by
  obtain ⟨active,m,bank,data⟩ := src
  obtain ⟨v,setup,ready,scope⟩ := setupDelete e active bank
  obtain ⟨step,grant⟩ := enterDelete e ready
  obtain ⟨u,run,cert,unique,effect,back⟩ := ready.run (q := q) e z rest data.losses pos fit grant
  obtain ⟨saved,after⟩ := effect.post e.geometry grant.saved data pos fit
  obtain ⟨t,jump,endAt,bound⟩ := returnLoss (q := deleteHead q) e ⟨back,_,saved,after⟩
  have present : used os.profile .remove := by unfold used;cases os <;> decide +kernel
  refine ⟨t,?_,endAt⟩
  exact .append (.block setup scope) (.append (.block step (callScope e .remove))
    (.append (.call .remove present (congrArg some grant.pc) run cert unique) (.block jump bound)))

end Quic.StreamOut.ARM64
