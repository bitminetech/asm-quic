import Proofs.QuicStreamOutX86DeleteBack

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


variable {q : Quic.StreamOut.State}

def deleteJump (b : Buffers) : Event := ⟨b.entry+1009,2,[]⟩

theorem returnLoss (e : Loaded l a) (src : DataAt a s 1009 q) :
    ∃ t, Path engine os.profile a.b [deleteJump a.b] s t ∧
      DataAt a t 907 q ∧ Scoped os.profile a.b [deleteJump a.b] := by
  have h := src.1
  have path := at_inst1009 (s := s) e h.frame h.live h.pc
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s (inst1009 s) at path
  have pc : s.rip = a.b.entry+1009 := h.pc
  have dest : s.rip+2+(-104) = a.b.entry+907 := by rw [pc];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+907) = true :=
    (e.executable _ (e.geometry.site (d := 907) (by rw [size os];decide))).2
  rw [pc,inst1009,dest,Cpu.setRipChecked,if_pos canon] at path
  refine ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩ rfl,?_⟩
  exact .cons (e.geometry.observed (d := 1009) (by rw [size os];decide) (by decide) noAccess) .empty

noncomputable def deletePath (α : Type) (p : Profile) (b : Buffers) (count : Nat) :
    List (Observation (Sum RemoveLog α)) :=
  (deleteSetupLog p b).map Observation.step ++
    ([.step (callEvent p b .remove)] ++
      ([.nested .remove (.inl (deleteLog p b count))] ++ [.step (deleteJump b)]))

theorem deleteCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) {count : Nat}
    (pos : 0 < count) (fit : count ≤ 4) :
    cost (removeCharge charge) (deletePath α p b count) ≤ 57 := by
  have bound := deleteLog_bound p b pos fit
  change 1+(1+(1+(1+(1+((deleteLog p b count).length + (1+0)))))) ≤ 57
  omega

theorem throughDelete (e : Loaded l a) (z : RemoveImage a) (rest : Children Cpu)
    (src : DataAt a s 974 q) (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    ∃ t, Route engine os.profile a.b (removeChildren a rest)
      (deletePath rest.Log os.profile a.b q.losses.count) s t ∧ DataAt a t 907 (deleteHead q) := by
  obtain ⟨active,m,bank,data⟩ := src
  obtain ⟨v,setup,ready,scope⟩ := setupDelete e active bank
  obtain ⟨step,grant⟩ := enterDelete e z ready
  obtain ⟨u,run,cert,unique,effect,back⟩ := ready.run (q := q) e z rest data.losses pos fit grant
  obtain ⟨saved,after⟩ := effect.post e.geometry grant.saved data pos fit
  obtain ⟨t,jump,endAt,bound⟩ := returnLoss (q := deleteHead q) e ⟨back,_,saved,after⟩
  have present : used os.profile .remove := by unfold used;cases os <;> decide +kernel
  refine ⟨t,?_,endAt⟩
  exact .append (.block setup scope) (.append (.block step (callScope e .remove))
    (.append (.call .remove present (congrArg some grant.pc) run cert unique) (.block jump bound)))

end Quic.StreamOut.X86_64
