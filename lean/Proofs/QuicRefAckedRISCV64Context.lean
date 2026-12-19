import Proofs.QuicRefAckedRISCV64Admit
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}

theorem FindStart.context (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    ∃ c : RefStream.RISCV64.Context, c.p = findCall a s ∧ c.mapping = mapping a s ∧
      c.stack = frame (buffers a) := by
  let p := buffers a
  let o := findCall a s
  let x := RefStream.RISCV64.inputFrom o (mapping a s)
  have g := e.geometry
  have head : 1480 ≤ p.extent := a.input.header
  have align : p.state.toNat % 8 = 0 := g.aligned.1
  have ref : (input a).toNat % 8 = 0 := a.input.layout.refAligned
  have eq : Corresponds x a.input.key := h.matchesKey e
  have ok : x.index.toNat < x.count.toNat → a.input.key.index.toNat < a.input.key.count.toNat := by
    rw [← eq.index,← eq.count]; exact id
  have pc : o.pc = (d.load .find).actualEntry := (destination (bound_calls e d) .find).symm
  have w := h.writeGrant e
  refine ⟨⟨o,mapping a s,z.footprint,findScope p (d.load .find),
    z.ordinary s h.fixed,z.words s h.fixed,h.outputSeparate e z,h.pc,h.state,h.arg,h.out,h.link,
    frame p,h.sp,g.frame_align e.stackAligned,?_,?_,?_,?_,w.user,w.mstatus,w.translationMode,
    ?_,g.inputValid,g.output_valid,h.arg_align e,g.output_input,g.output_data,?_,?_,
    fun _ member => fetch_scope e z member,?_,?_,?_,?_,?_,?_,?_,?_,w⟩,rfl,rfl,rfl⟩
  · change Sail.BitVec.access (linkPC (buffers a) .find) 0 = 0#1
    unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · exact (h.fixed.1 .misa (by unfold volatileReg; decide)).symm.trans z.misa
  · exact (h.fixed.1 .senvcfg (by unfold volatileReg; decide)).symm.trans z.supervisor
  · exact (h.fixed.1 .menvcfg (by unfold volatileReg; decide)).symm.trans z.machine
  · rw [pc];exact z.valid
  · rw [pc];exact g.output_separate z.stack
  · intro i member
    have step := (fetch_room member).1
    have entry : o.pc.toNat % 4 = 0 := find_aligned e
    apply halfword_aligned_of_toNat
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [pc];exact z.fetch _ h.fixed
  · exact h.lease e d _ _ (by decide) g.aligned.2 (.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  · apply h.lease e d _ _ (by decide) _ (.inl (inside_offset g.stateValid
      (d := 936) (by change 936+8 ≤ p.extent;omega) (by decide)))
    change (p.state + 936#64).toNat % 8 = 0
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro _
    apply h.lease e d _ _ (by decide) _ (.inl (inside_offset g.stateValid
      (d := 928) (by change 928+8 ≤ p.extent;omega) (by decide)))
    change (p.state + 928#64).toNat % 8 = 0
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [eq.offset]
    apply h.lease e d _ _ (by decide) _ (.inl (ref_scope e 4 4 (by decide) (by decide)))
    change (p.state + input a + 4#64).toNat % 4 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro valid
    rw [eq.slot]
    have al := (a.input.slot (ok valid)).2.2
    apply h.lease e d _ _ (by decide) _ (.inl (g.slot_scope a.input (ok valid) 4 4 (by decide) (by decide)))
    change (p.state + a.input.key.slotOffset + 4#64).toNat % 4 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro valid _
    rw [eq.slot]
    have al := (a.input.slot (ok valid)).2.2
    have lease := g.slot_scope a.input (ok valid) 0 2 (by decide) (by decide)
    rw [BitVec.add_zero] at lease
    apply h.lease e d _ _ (by decide) _ (.inl lease)
    change (p.state + a.input.key.slotOffset).toNat % 2 = 0
    rw [BitVec.toNat_add]
    omega
  · intro _ _
    rw [eq.offset]
    apply h.lease e d _ _ (by decide) _ (.inl (ref_scope e 2 2 (by decide) (by decide)))
    change (p.state + input a + 2#64).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem FindStart.admit (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    ∃ c : RefStream.RISCV64.Context, c.p = findCall a s ∧ c.mapping = mapping a s ∧
      c.stack = frame (buffers a) ∧ RefStream.RISCV64.Entry (d.load .find) (lookupState c s) := by
  obtain ⟨c,call,map,stack⟩ := h.context e z
  refine ⟨c,call,map,stack,?_⟩
  constructor <;> simp only [lookupState,RefStream.RISCV64.Context.input,call,map]
  · rfl
  · exact (destination (bound_calls e d) .find).symm
  · exact find_aligned e
  · rw [call,map]
    exact h.layout e
  · exact (continuation_eq (bound_calls e d) .find).symm
  · exact h.linked e

end Quic.RefAcked.RISCV64
