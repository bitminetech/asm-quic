import Proofs.QuicRefAckedARM64Cert
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l}

theorem FindStart.admit (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    RefStream.ARM64.Entry (findOS os) (findLoad (d.load .find)) s := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have eq := h.matchesKey e
  have st : RefStream.ARM64.state s = p.state := h.state
  have arg : RefStream.ARM64.refWord s = p.request := h.arg
  have out : RefStream.ARM64.output s = p.arg os.profile := h.out
  have off : RefStream.ARM64.refOffset s = input a := eq.offset
  have ref : RefStream.ARM64.refAddr s = frameRef a := by
    rw [RefStream.ARM64.refAddr,st,off]; rfl
  have slot : RefStream.ARM64.slotAddr s = p.state + a.input.key.slotOffset := by
    unfold RefStream.ARM64.slotAddr
    rw [st]
    exact congrArg (p.state + ·) eq.slot
  have ok : (RefStream.ARM64.index s).toNat < (RefStream.ARM64.count s).toNat →
      a.input.key.index.toNat < a.input.key.count.toNat := by
    rw [← eq.index,← eq.count]
    exact id
  have head : 1480 ≤ p.extent := a.input.header
  have read (v : Address) (n : Nat) (insideRam : inside p.ram v n) :
      s.mem.canRead v n = true :=
    h.stack.readable v n (e.readable _ _ (Or.inl insideRam))
  refine ⟨h.running,?_,?_,h.layout e,?_,?_,h.arg_align e,h.stack_align e,?_,?_,?_,?_,?_,
    h.outCode e z,?_,?_,?_,?_,?_,?_,?_,?_,h.site e z⟩
  · rw [find_entry];exact h.child z
  · rw [find_entry,destination bound];exact h.pc
  · rw [find_link,continuation_eq bound];exact h.link
  · rw [arg];exact g.aligned.2
  · rw [arg];exact g.inputValid
  · rw [out];exact g.output_valid
  · rw [find_entry];exact z.valid
  · rw [out,st,h.size e];exact g.output_data
  · rw [out,arg];exact g.output_input
  · rw [arg]
    exact h.stack.readable _ _ (e.readable _ _ (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  · rw [st]
    exact read _ _ (inside_offset g.stateValid (d := 936) (by change 936+8 ≤ p.extent; omega) (by decide))
  · intro _
    rw [st]
    exact read _ _ (inside_offset g.stateValid (d := 928) (by change 928+8 ≤ p.extent; omega) (by decide))
  · rw [ref]
    exact read _ _ (ref_scope e 4 4 (by decide) (by decide))
  · intro valid
    rw [slot]
    exact read _ _ (g.slot_scope a.input (ok valid) 4 4 (by decide) (by decide))
  · intro valid _
    rw [slot]
    have lease := g.slot_scope a.input (ok valid) 0 2 (by decide) (by decide)
    rw [BitVec.add_zero] at lease
    exact read _ _ lease
  · intro _ _
    rw [ref]
    exact read _ _ (ref_scope e 2 2 (by decide) (by decide))
  · rw [out,h.stack.writeable]
    exact e.writable _ _ (Or.inr g.output_area)

end Quic.RefAcked.ARM64
