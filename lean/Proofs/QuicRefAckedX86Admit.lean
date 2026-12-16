import Proofs.QuicRefAckedX86Cert
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l}

theorem FindStart.admit (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    Nonempty (RefStream.X86_64.Entry (findOS os) (findLoad (d.load .find)) s) := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp]; exact h.sp
  have bytes : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.child_valid
  rw [bytes] at stack
  have can (i : Nat) (hi : i < 63) :
      canonical ((d.load .find).actualEntry + BitVec.ofNat 64 i) = true :=
    (z.executable _ (address_inside _ z.valid hi)).2
  have head : 1480 ≤ p.extent := a.input.header
  refine ⟨⟨a.readable,a.writable,a.executable,h.running,?_,?_,h.layout e,?_,?_,?_,?_,?_,
    ?_,?_,h.arg_align e,h.stack_align e,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    h.outCode e z,h.site e z⟩⟩
  · rw [find_entry]
    have im : (findOS os).profile = os.profile := by cases os <;> rfl
    rw [im]
    exact h.child z
  · rw [find_entry,destination bound];exact h.pc
  · rw [h.out,h.state,h.size e];exact g.output_data
  · rw [find_entry];exact can 54 (by decide)
  · rw [find_entry];exact can 57 (by decide)
  · rw [find_link,continuation_eq bound];exact h.link
  · rw [h.link];exact canonical_code e 37 (by decide)
  · rw [h.state];exact g.aligned.1
  · rw [h.arg];exact g.aligned.2
  · exact (congrArg Prod.fst h.fixed.1).trans e.directionClear
  · rw [h.state]
    exact Nat.le_trans (Nat.add_le_add_left (show 8 ≤ p.extent by omega) _) g.stateValid
  · rw [h.arg];exact g.inputValid
  · rw [h.out];exact g.output_valid
  · rw [sp];exact stack
  · rw [find_entry];exact z.valid
  · rw [h.size e,h.state]
    exact fun _ hi => (e.readable _ (.inl (address_inside _ g.stateValid hi))).1
  · rw [h.arg]
    exact fun _ hi => (e.readable _ (.inr (.inl (address_inside _ g.inputValid hi)))).1
  · rw [h.out]
    exact fun _ hi => (e.writable _ (.inr (g.in_stack (g.output_byte hi)))).1
  · rw [sp]
    have area := g.child_area
    rw [bytes] at area
    exact fun _ hi => (e.readable _ (.inr (.inr (stack_in (offset_in g.write_valid area hi))))).1
  · rw [find_entry]
    exact fun _ hi => (z.executable _ (address_inside _ z.valid hi)).1
  · rw [h.out,h.arg];exact g.output_input
  · rw [sp,h.out]
    intro i j hi hj eq
    have hit := address_inside _ stack hi
    rw [eq] at hit
    have dis := g.output_child
    rw [bytes] at dis
    exact dis _ (g.output_byte hj) hit

end Quic.RefAcked.X86_64
