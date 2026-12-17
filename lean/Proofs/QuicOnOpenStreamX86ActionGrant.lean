import Proofs.QuicOnOpenStreamX86ActionData

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamFree.Registered (subinside)

theorem action_entry (e : Loaded load a) (k : ActionReady a s) :
    Quic.Action.X86_64.Entry (actionOS os) (actionLoad os a.calls.action) (actionInput a s) := by
  have id := e.link.identities.2.2.2.2
  have g := e.geometry
  have geo := g.actionGeo e.input.valid e.input.capacity
  have data := action_values e k
  have f := k.held.frame
  have key := action_key e k
  have ret := actionPC e
  have base := action_base e
  have retcanon : canonical (a.b.entry + 146) = true :=
    (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
      g.site (d := 146) (by rw [size];decide)⟩).2
  refine ⟨?_,k.held.live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact id
  · rw [base];exact k.pc
  · rw [key];cases os <;> exact geo
  · rw [base]
    intro i hi
    let r : Region := ⟨a.b.action,(actionImage os.profile).length⟩
    have hit : r ∈ a.b.images os.profile := by simp [Buffers.images,r]
    have sz : r.size = Action.Registered.imageX86.length := by cases os <;> rfl
    have mem := Action.Registered.addressIn (g.executable hit) (i := i) (by rw [sz];exact hi)
    exact ⟨(Framed.text e f).action i hi,e.executable _ ⟨r,hit,mem⟩⟩
  · rw [ret]
    change s.mem.readSize .q s.regs.rsp = _
    rw [k.sp];exact k.link
  · rw [ret];exact retcanon
  · change canonical (Action.Registered.address s.regs.rsp 8) = true
    have eq : Action.Registered.address s.regs.rsp 8 = frameBase a.b := by
      rw [k.sp,Action.Registered.address];bv_omega
    rw [eq]
    have first : Cell os.profile a.b (frameBase a.b) := by
      have zero : frameBase a.b = localAt a.b 0 := by rw [localAt,BitVec.add_zero]
      rw [zero];exact (temp_position e (by decide) (by decide)).1
    exact (e.readable _ (.inr (.inr (.inr (show (a.b.stack os.profile).Contains (frameBase a.b)
      from ⟨first.read.1,by have := first.read.2;omega⟩))))).2
  · change s.regs.rsp.toNat % 16 = 8
    rw [action_stack k];cases os <;> exact g.child_aligned
  · change s.mem.readSize .q (Action.Registered.address s.regs.rdi 8) = _
    rw [k.actions];exact data.offset
  · change (s.mem.readSize .q s.regs.rdi).toNat = _
    rw [k.actions];exact data.capacity
  · rw [key]
    intro r hr v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact e.readable v (.inr (.inr (.inl hv)))
    · exact e.readable v (.inr (.inr (.inr (submem (Geometry.inStack g.arg.1) hv))))
    · have profile : (actionOS os).profile.stack = os.profile.stack := by cases os <;> rfl
      unfold Action.Registered.Public.stackRegion at hv
      rw [profile] at hv
      exact e.readable v (.inr (.inr (.inr (submem (Geometry.inStack g.nested) hv))))
  · rw [key]
    intro r hr v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact e.writable v (.inr (.inl hv))
    · exact e.writable v (.inr (.inr (submem g.output.1 hv)))

end Quic.OnOpenStream.X86_64
