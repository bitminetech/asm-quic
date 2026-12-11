import Models.QuicAppPending

namespace Quic.AppPending
open Quic.Reference.AppPending
open Quic.Expected.AppPending
open Quic.AppPending.Model
set_option maxHeartbeats 2000000

private abbrev bitPattern (mask want : Word) (bits : List (Fin 64 × Bool)) : Prop :=
  ∀ i : Fin 64, ∀ b : Bool,
    ((b && mask.getLsbD i.val) == want.getLsbD i.val) =
      bits.all (fun (p, v) => if p = i then b == v else true)

private theorem mask_bits (word mask want : Word) (bits : List (Fin 64 × Bool))
    (pattern : bitPattern mask want bits) :
    (word &&& mask == want) = bits.all (fun (p, v) => word.getLsbD p.val == v) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, List.all_eq_true]
  constructor
  · intro eq ⟨i, b⟩ inList
    have bitEq := congrArg (·.getLsbD i.val) eq
    change (word &&& mask).getLsbD i.val = want.getLsbD i.val at bitEq
    rw [BitVec.getLsbD_and] at bitEq
    have position := pattern i (word.getLsbD i.val)
    have all : bits.all (fun (p, v) => if p = i then word.getLsbD i.val == v else true) = true :=
      position.symm.trans (beq_iff_eq.mpr bitEq)
    simpa using List.all_eq_true.mp all (i, b) inList
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    rw [BitVec.getLsbD_and, ← beq_iff_eq]
    rw [pattern ⟨i, bound⟩ (word.getLsbD i)]
    apply List.all_eq_true.mpr
    intro ⟨p, b⟩ inList
    by_cases pEq : p = ⟨i, bound⟩
    · subst p
      simpa using all (⟨i, bound⟩, b) inList
    · simp [pEq]

private theorem mask_controls (x : Word) :
    (x &&& 0x61c0 != 0) = (x.getLsbD 6 || x.getLsbD 7 || x.getLsbD 8 ||
      x.getLsbD 13 || x.getLsbD 14) := by
  rw [bne, mask_bits x 0x61c0 0 [(6,false),(7,false),(8,false),(13,false),(14,false)] (by decide +kernel)]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  change (!((x.getLsbD 6 == false) && ((x.getLsbD 7 == false) &&
    ((x.getLsbD 8 == false) && ((x.getLsbD 13 == false) && (x.getLsbD 14 == false)))))) = _
  generalize x.getLsbD 6 = a
  generalize x.getLsbD 7 = b
  generalize x.getLsbD 8 = c
  generalize x.getLsbD 13 = d
  generalize x.getLsbD 14 = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem control_agrees (c : Connection) : controlMask c = Quic.Reference.AppPending.control c := by
  unfold controlMask
  rw [mask_controls]
  simp only [Quic.Reference.AppPending.control, List.any_cons, List.any_nil, Bool.or_false, flag]
  ac_rfl

private theorem key_gate_agrees (c : Connection) :
    (c.state != 2 || c.keys &&& 6 != 2) = !established c := by
  unfold established flag
  simp only [bne]
  rw [mask_bits c.keys 6 2 [(1,true),(2,false)] (by decide +kernel)]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  change (!(c.state == 2) || !((c.keys.getLsbD 1 == true) && (c.keys.getLsbD 2 == false))) = _
  generalize (c.state == 2) = active
  generalize c.keys.getLsbD 1 = tx
  generalize c.keys.getLsbD 2 = discarded
  cases active <;> cases tx <;> cases discarded <;> rfl

private theorem stream_agrees (mode : Word) (c : Connection) (s : Stream) :
    streamDecision mode c s = if mode == 0 then piggyback s else ready c s := by
  simp only [streamDecision, finMask, piggyback, ready, streamControl, retransmit,
    finWanted, newBytes, flag, bne, BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]
  rw [mask_bits s.flags 0x600 0 [(9,false),(10,false)] (by decide +kernel),
    mask_bits s.flags 0x1080 0 [(12,false),(7,false)] (by decide +kernel),
    mask_bits s.flags 0x1000 0 [(12,false)] (by decide +kernel),
    mask_bits s.flags 0x100 0 [(8,false)] (by decide +kernel),
    mask_bits s.flags 0x800 0 [(11,false)] (by decide +kernel),
    mask_bits s.flags 0x80 0 [(7,false)] (by decide +kernel),
    mask_bits s.flags 0x30 0x10 [(4,true),(5,false)] (by decide +kernel)]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    show ((4 : Fin 64) : Nat) = 4 from rfl,
    show ((5 : Fin 64) : Nat) = 5 from rfl,
    show ((7 : Fin 64) : Nat) = 7 from rfl,
    show ((8 : Fin 64) : Nat) = 8 from rfl,
    show ((9 : Fin 64) : Nat) = 9 from rfl,
    show ((10 : Fin 64) : Nat) = 10 from rfl,
    show ((11 : Fin 64) : Nat) = 11 from rfl,
    show ((12 : Fin 64) : Nat) = 12 from rfl,
    Bool.beq_eq_decide_eq]
  by_cases id : s.id = noSlot
  · simp [id]
  by_cases pig : mode = 0
  · simp only [id, pig, decide_true, decide_false, if_true, Bool.not_false,
      Bool.true_and]
    repeat split <;> simp_all [Bool.or_assoc]
  by_cases before : s.sent < s.written
  · have unequal : s.sent ≠ s.written := by bv_omega
    have after : ¬ s.written < s.sent := by bv_omega
    by_cases credit : s.sent < s.limit
    · have other : ¬ s.limit ≤ s.sent := by bv_omega
      repeat split <;> simp_all [Bool.or_assoc]
    · have other : s.limit ≤ s.sent := by bv_omega
      rw [show decide (s.sent < s.limit) = false from decide_eq_false credit]
      repeat split <;> simp_all [Bool.or_assoc]
  · by_cases equal : s.sent = s.written
    · repeat split <;> simp_all [Bool.or_assoc]
    · have after : s.written < s.sent := by bv_omega
      rw [show decide (s.sent < s.written) = false from decide_eq_false before]
      repeat split <;> simp_all [Bool.or_assoc]

private theorem walk_agrees {mem : ByteMemory} {table : Word} (mode : Word) (c : Connection)
    {index : Word} {slots : List Word} (linked : Slots mem table index slots) :
    walk mem table mode c slots.length index =
      (slots.map (stream mem ∘ slotAddress table)).any
        (if mode == 0 then piggyback else ready c) := by
  induction linked with
  | «end» => rfl
  | @next index tail valid _ ih =>
    simp only [List.length_cons, walk, beq_iff_eq, valid, if_false, List.map_cons,
      List.any_cons, Function.comp_apply, ih, stream_agrees]
    split <;> rfl

theorem transition_agrees (mem : ByteMemory) (state offset mode output : Word) (slots : List Word)
    (linked : Slots mem (tableAddress mem state)
      (read64 mem (connectionAddress mem state offset + 2184)) slots) :
    Outcome mem (run mem state offset mode output slots.length).2 state offset mode output
      (run mem state offset mode output slots.length).1 slots := by
  simp only [Outcome, run, true_and, expected, pending]
  rw [key_gate_agrees, control_agrees, walk_agrees _ _ linked]
  generalize read64 mem mode = selector
  generalize connection mem (connectionAddress mem state offset) = c
  generalize List.map (stream mem ∘ slotAddress (tableAddress mem state)) slots = streams
  have decision (m e f p r : Bool) :
      (if !m && !e then false else if f then true else if m then p else r) =
        (if m then f || p else e && (f || r)) := by
    cases m <;> cases e <;> cases f <;> rfl
  have equal := decision (selector == 0) (established c) (control c)
    (streams.any piggyback) (streams.any (ready c))
  rw [show (streams.any (if selector == 0 then piggyback else ready c)) =
      (if selector == 0 then streams.any piggyback else streams.any (ready c)) by split <;> rfl]
  rw [show (selector != 0) = !(selector == 0) from rfl, equal]
  rfl

#print axioms transition_agrees

end Quic.AppPending
