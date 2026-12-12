import Proofs.QuicHeapAllocARM64Entry

namespace Quic.HeapAlloc.ARM64

open Arm64 Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def emptyTail (p : Buffers) : List Event :=
  [plain p.entry 54, ⟨pcAt p.entry 55, 4, some (.write, p.payload, 8)⟩,
   plain p.entry 56, plain p.entry 57]

def emptyState (p : Buffers) (s : State) : State :=
  let t := putReg s 1 0
  let u := t.setMem (t.mem.write64 p.payload 0)
  (putReg u 0 0).setPC (reg s 30)

private theorem empty_steps (p : Buffers) (s : State)
    (image : HasImage p.entry s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt p.entry 54) (payload : reg s 2 = p.payload)
    (writable : s.mem.canWrite p.payload 8 = true)
    (apart : CodeApart p.entry p.payload 8) :
    Steps p.entry (emptyTail p) s (emptyState p s) := by
  let a := (putReg s 1 0).advancePC
  let b := (a.setMem (a.mem.write64 p.payload 0)).advancePC
  let c := (putReg b 0 0).advancePC
  have aPC : a.pc = pcAt p.entry 55 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus p.entry 54 1
  have bPC : b.pc = pcAt p.entry 56 := by
    change a.pc + 4#64 = _
    rw [aPC]
    exact pc_plus p.entry 55 1
  have cPC : c.pc = pcAt p.entry 57 := by
    change b.pc + 4#64 = _
    rw [bPC]
    exact pc_plus p.entry 56 1
  have a2 : reg a 2 = p.payload := (putReg_other s 1 2 0 (by decide)).trans payload
  have a1 : reg a 1 = 0 := putReg_same s 1 0 (by decide)
  have stepB : run p.entry 55 a = b := by
    rw [effect55 _ _ (by rw [a2]; exact writable), a2, a1]
  have stepD : run p.entry 57 c = emptyState p s := by
    rw [effect57]
    have link : reg c 30 = reg s 30 := by
      change reg (putReg (a.setMem (a.mem.write64 p.payload 0)) 0 0) 30 = _
      rw [putReg_other _ _ _ _ (by decide)]
      exact putReg_other s 1 30 0 (by decide)
    rw [link]
    rfl
  have imageB := image_write64 image apart 0
  have r0 := one (s := s) ⟨54, by decide⟩ image live pc (effect54 p.entry s)
  have r1 := one (s := a) ⟨55, by decide⟩ image live aPC stepB
  have r2 := one (s := b) ⟨56, by decide⟩ imageB live bPC (effect56 p.entry b)
  have r3 := one (s := c) ⟨57, by decide⟩ imageB live cPC stepD
  have all := steps_append r0 (steps_append r1 (steps_append r2 r3))
  change Steps p.entry
    [plain p.entry 54, ⟨pcAt p.entry 55, 4, some (.write, reg a 2, 8)⟩,
      plain p.entry 56, plain p.entry 57] s (emptyState p s) at all
  simpa only [a2, emptyTail] using all

private theorem encode_zero (j : Nat) (bound : j < 8) :
    (EthLib.Base.ByteOrder.toLE 8 0).getD j 0 = 0 := by
  have all : ∀ k : Fin 8, (EthLib.Base.ByteOrder.toLE 8 0).getD k.val 0 = 0 := by decide +kernel
  exact all ⟨j, bound⟩

set_option maxHeartbeats 1500000 in
theorem oversize_reference {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    ∀ h : Heap (stateBytes (bytes a.initial.mem) p) p.extent,
    blockBytes h.top < requestWord (bytes a.initial.mem) p + 16 →
      let events := entryTrace p ++ emptyTail p
      ∃ t, Steps p.entry events a.initial t ∧ t.pc = returnPC load ∧ reg t 0 = 0 ∧
        bytes t.mem = outputBytes (bytes a.initial.mem) p ∧
        (∀ event ∈ events, permitted p image.length 0 event) ∧
        t.status = a.initial.status ∧ t.sp = a.initial.sp ∧ t.vregs = a.initial.vregs ∧
        ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = a.initial.regs.read r := by
  dsimp only
  intro h oversize
  let p := buffers load.actualEntry a
  have pdef : p = buffers load.actualEntry a := rfl
  let s := entryState a p
  let t := emptyState p s
  have ptr := (input_words e h)
  have size := block_min h.minimum
  have sizNat : (a.initial.mem.read64 (p.state + 952)).toNat = blockBytes h.top := ptr.1
  have reqNat : (a.initial.mem.read64 p.requested).toNat = requestWord (bytes a.initial.mem) p := ptr.2
  have large : (a.initial.mem.read64 (p.state + 952) - 16#64).toNat <
      (a.initial.mem.read64 p.requested).toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, sizNat]; simpa using Nat.le_trans (by decide : 16 ≤ 64) size),
      sizNat, reqNat]
    change blockBytes h.top - 16 < _
    change blockBytes h.top < requestWord (bytes a.initial.mem) p + 16 at oversize
    omega
  have pc : s.pc = pcAt p.entry 54 := by
    change (if (a.initial.mem.read64 (p.state + 952) - 16#64).toNat <
      (a.initial.mem.read64 p.requested).toNat then pcAt p.entry 54 else _) = _
    rw [if_pos large]
  have sOther (r : BitVec 5) (a8 : r ≠ 8) (a1 : r ≠ 1) (a9 : r ≠ 9) : reg s r = reg a.initial r := by
    change reg (putReg (putReg (putReg a.initial 8 _) 1 _) 9 _) r = _
    rw [putReg_other _ _ _ _ a9, putReg_other _ _ _ _ a1, putReg_other _ _ _ _ a8]
  have out : reg s 2 = p.payload := sOther 2 (by decide) (by decide) (by decide)
  have outInside : inside p.payloadRegion p.payload 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have outWrite : s.mem.canWrite p.payload 8 = true :=
    e.writable _ _ (Or.inr outInside)
  have apart : CodeApart p.entry p.payload 8 := leases_no_code e.leases (Or.inr outInside)
  have runEmpty : Steps p.entry (emptyTail p) s t := empty_steps p s e.image e.live pc out outWrite apart
  have full := steps_append (prefix_steps e) runEmpty
  have linked := e.linked
  obtain ⟨_, _, _, _, ret, _, _, _, _⟩ := linked
  have returnAddress : t.pc = returnPC load := by
    change reg s 30 = _
    exact (sOther 30 (by decide) (by decide) (by decide)).trans ret
  have exactStatus : reg t 0 = 0 := putReg_same _ _ _ (by decide)
  have eqSelect := requestedOrder_oversize (top := h.top) (n := requestWord (bytes a.initial.mem) p)
    (by exact oversize) (stateBytes (bytes a.initial.mem) p)
  have noRoom : expected (bytes a.initial.mem) p = ⟨0, []⟩ := by
    unfold expected result
    rw [h.size, eqSelect]
  have sizeOut : p.payload.toNat + 8 ≤ 2^64 := e.leases.valid p.payloadRegion (by simp [p])
  have writeResult : bytes t.mem =
      fun q => if p.payload.toNat ≤ q ∧ q < p.payload.toNat + 8 then 0 else bytes a.initial.mem q := by
    change bytes (a.initial.mem.write64 p.payload 0) = _
    have word := write64_bytes a.initial.mem p.payload.toNat 0 sizeOut
    simpa using word
  have bytesEq : bytes t.mem = outputBytes (bytes a.initial.mem) p := by
    rw [writeResult]
    funext q
    unfold outputBytes
    rw [noRoom]
    by_cases hq : p.payload.toNat ≤ q ∧ q < p.payload.toNat + 8
    · simp only [if_pos hq]
      exact (encode_zero _ (by omega)).symm
    · simp only [if_neg hq]
      split
      · rename_i stateAddr
        unfold Result.after stateBytes
        simp only [List.foldl_nil, Nat.add_sub_of_le stateAddr.1]
      · rfl
  have fitsSize : inside p.stateRegion (p.state + 952) 8 := by
    have room : fixedBytes ≤ h.start ∧ h.start + blockBytes h.top ≤ p.extent := h.containsHeap
    unfold fixedBytes at room
    exact stateFits e.leases (show 952 + 8 ≤ p.extent by omega) (by decide)
  have canEvent (i : Fin words.length) (d : Option (Access × Word × Nat))
    (scope : (match d with
      | none => True
      | some (.read, v, n) => inside p.stateRegion v n ∨ inside p.requestRegion v n ∨ inside ⟨p.stack, 0⟩ v n
      | some (.write, v, n) => inside p.stateRegion v n ∨ inside p.payloadRegion v n)) :
      permitted p image.length 0 ⟨pcAt p.entry i.val, 4, d⟩ := ⟨codeFits e.leases i, scope⟩
  refine ⟨t, full, returnAddress, exactStatus, bytesEq, ?_, rfl, rfl, rfl, ?_⟩
  · intro event memEvent
    simp only [entryTrace, emptyTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at memEvent
    rcases memEvent with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact canEvent ⟨0, by decide⟩ _ (Or.inl fitsSize)
    · exact canEvent ⟨1, by decide⟩ _ (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
    · exact canEvent ⟨2, by decide⟩ _ trivial
    · exact canEvent ⟨3, by decide⟩ _ trivial
    · exact canEvent ⟨4, by decide⟩ _ trivial
    · exact canEvent ⟨54, by decide⟩ _ trivial
    · exact canEvent ⟨55, by decide⟩ _ (Or.inr outInside)
    · exact canEvent ⟨56, by decide⟩ _ trivial
    · exact canEvent ⟨57, by decide⟩ _ trivial
  · intro r r18
    have diff (j : BitVec 5) (small : j.toNat < 18) : r ≠ j := by intro q; subst r; omega
    have tOther (q : BitVec 5) (nz : q ≠ 0) (no : q ≠ 1) : reg t q = reg s q := by
      change reg (putReg ((putReg s 1 _).setMem _) 0 _) q = _
      rw [putReg_other _ _ _ _ nz]
      exact putReg_other _ _ _ _ no
    have regEq := (tOther r (diff 0 (by decide)) (diff 1 (by decide))).trans
      (sOther r (diff 8 (by decide)) (diff 1 (by decide)) (diff 9 (by decide)))
    by_cases zero : r = 31#5
    · subst r
      rfl
    · simpa [reg, State.readReg64, zero] using regEq

end Quic.HeapAlloc.ARM64
