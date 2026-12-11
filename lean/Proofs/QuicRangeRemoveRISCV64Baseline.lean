import Expected.QuicRangeRemoveRISCV64Baseline
import Proofs.QuicRangeRemoveRISCV64Call
import Proofs.QuicRangeRemoveRISCV64Bytes
import Proofs.QuicRangeRemoveBaseline

noncomputable section
namespace Quic.RangeRemove.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangeRemove.Registered
open Quic.Put24.Contract (Load)

private theorem trace_det {c : RunContext} {events : List Event} {s t u : RAMMachine}
    (run : Traced c events s t) (other : Traced c events s u) : t = u := by
  have eq := (traced_steps run).symm.trans (traced_steps other)
  exact (EStateM.Result.ok.inj eq).2

private theorem trace_ordinary {c : RunContext} {events : List Event} {s t : RAMMachine}
    (run : Traced c events s t) (e : Event) (h : e ∈ events) : e.pc ∈ ordinary c.base := by
  induction run with
  | nil => exact False.elim (List.not_mem_nil h)
  | next site _ observed _ _ ih =>
    rcases List.mem_cons.mp h with rfl | later
    · rw [← observed]
      change _ ∈ ordinary c.base
      exact List.mem_map_of_mem (f := fun off => c.base + BitVec.ofNat 64 off) site
    · exact ih later

private theorem registered_post (load : Load .linuxRV) (a : Invocation) (t : RAMMachine)
    (entry : LoadedEntry load a) (run : Traced a.context (callTrace a.context) a.context.initial t) :
    (registered.statusWord t) = (Quic.RangeRemove.status (count a.context).toNat (index a.context).toNat).toBitVec ∧
    bytes t = memoryAfter (bytes a.context.initial) (physicalSpace a.context)
      (count a.context).toNat (index a.context).toNat ∧ registered.returned load a t := by
  obtain ⟨u, actual, ret, memory⟩ := call_traced a.context a.inputs entry.core
  cases trace_det run actual
  refine ⟨?_, ?_, ?_⟩
  · change (t.regs.get? .x10).getD 0 = _
    rw [ret.code]
    rfl
  · have bytesEq : bytes t = bytes (callRAM a.context) := by
      funext address
      simp only [bytes, memory]
    exact bytesEq.trans (byte_bridge a.context entry.extent)
  · change t.regs.get? .PC = _ ∧ t.regs.get? .x1 = _ ∧ _
    rw [ret.pc, ret.link, entry.continuation]
    exact ⟨rfl, rfl, ret.live⟩

private theorem same_trace : PublicTrace registered := by
  intro load other a b ea eb eq
  have base := congrArg Public.base eq
  have space := congrArg Public.state eq
  have indexPtr := congrArg Public.indexPtr eq
  have n := congrArg Public.count eq
  have i := congrArg Public.index eq
  dsimp [registered] at base space indexPtr n i
  exact callTrace_public a.context b.context (ea.base.trans (base.trans eb.base.symm)) space indexPtr
    (BitVec.eq_of_toNat_eq n) (BitVec.eq_of_toNat_eq i)

private def data (e : Event) : Option Data :=
  e.data.map fun
    | .read a => .read a
    | .write a => .write a

private theorem loopTrace_data (c : RunContext) (key : Public) (cursor fuel : Nat)
    (space : key.state = c.space)
    (fits : (Quic.Baseline.Region.mk key.state spaceSize).Valid)
    (stop : cursor + fuel < 12)
    (e : Event) (member : e ∈ loopTrace c cursor fuel) :
    permitted key false (data e) := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ fuel ih =>
    change e ∈ iterationTrace c cursor ++ loopTrace c (cursor+1) fuel at member
    rcases List.mem_append.mp member with member | member
    · have readNext (half : Nat) (h : half ≤ 8) :
          permitted key false (some (.read (iterationSource c cursor + BitVec.ofNat 64 half))) := by
        unfold iterationSource slotAddr
        rw [← space]
        exact Or.inl (word_slot fits (by omega) h)
      have writeCurrent (half : Nat) (h : half ≤ 8) :
          permitted key false (some (.write (slotAddr c.space cursor + BitVec.ofNat 64 half))) := by
        unfold slotAddr
        rw [← space]
        exact word_slot fits (by omega) h
      simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · trivial
      · simpa [data, event, BitVec.add_zero] using readNext 0 (by decide)
      · exact readNext 8 (by decide)
      · simpa [data, event, BitVec.add_zero] using writeCurrent 0 (by decide)
      · exact writeCurrent 8 (by decide)
      · trivial
      · trivial
    · exact ih _ (by omega) member

private theorem callTrace_data (load : Load .linuxRV) (a : Invocation)
    (en : LoadedEntry load a) (e : Event) (member : e ∈ callTrace a.context) :
    permitted (registered.publicKey load a) false (data e) := by
  let c := a.context
  let key := registered.publicKey load a
  have extent : (Quic.Baseline.Region.mk key.state spaceSize).Valid := en.extent.virtualFits
  have readCount : permitted key false (some (.read (c.space+72))) := Or.inl (word_counter extent)
  have writeCount : permitted key false (some (.write (c.space+72))) := word_counter extent
  have readIndex : permitted key false (some (.read c.indexPtr)) :=
    Or.inr (Or.inl (word_base en.indexExtent (by change 8 ≤ 8; decide)))
  have exiting : ∀ e ∈ exitTrace c, permitted key false (data e) := by
    intro e h
    simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · exact writeCount
    · trivial
    · trivial
  have reject : ∀ e ∈ rejectTrace c, permitted key false (data e) := by
    intro e h
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> trivial
  have enter : ∀ e ∈ entryTrace c, permitted key false (data e) := by
    intro e h
    unfold entryTrace at h
    rcases List.mem_append.mp h with head | tail
    · simp only [entryPrefix, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl
      · exact readCount
      · exact readIndex
      · trivial
      · trivial
    · split at tail
      · exact reject e tail
      · split at tail
        · rcases List.mem_cons.mp tail with rfl | tail
          · trivial
          · exact reject e tail
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
          rcases tail with rfl | rfl <;> trivial
  unfold callTrace at member
  dsimp only at member
  split at member
  · rename_i valid
    simp only [List.mem_append] at member
    rcases member with (head | loop) | tail
    · exact enter e head
    · apply loopTrace_data c key _ _ rfl extent _ e loop
      omega
    · exact exiting e tail
  · exact enter e member

theorem linux_equal : LinuxExpected := by
  refine Registered.baseline registered ?_ ?_ ?_ ?_ same_trace ?_ ?_
  · intro load s t en run
    exact (registered_post load s t en run).1
  · intro load s t en run
    exact (registered_post load s t en run).2.1
  · intro load s t en run
    exact (registered_post load s t en run).2.2
  · constructor
    · intro load a en
      obtain ⟨t, trace, _⟩ := call_traced a.context a.inputs en.core
      exact ⟨t, trace⟩
    · intro load a _ en _
      obtain ⟨_, _, bound, _⟩ := call a.context a.inputs en.core
      change (callTrace a.context).length ≤ 122
      rw [callTrace_length]
      exact bound
  · intro load a t en run
    apply actions_none
    intro e member
    change e.pc ∈ ordinary load.actualEntry
    rw [← en.base]
    exact trace_ordinary run e member
  · intro load a _ en _ e member
    exact callTrace_data load a en e member

end Quic.RangeRemove.RISCV64
