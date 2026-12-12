import Proofs.QuicHeapAllocARM64Scope

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def regularPrefix (p : Buffers) (want : Nat) : List Event :=
  entryTrace p ++ [plain p.entry 5, plain p.entry 6, plain p.entry 7] ++
    orderTrace p.entry (want - 6) ++ [plain p.entry 13, plain p.entry 14, plain p.entry 15]

def exhaustedTrace (p : Buffers) (want top : Nat) : List Event :=
  regularPrefix p want ++ (scanTo p want top ++ [plain p.entry 19, plain p.entry 20]) ++ emptyTail p

set_option maxHeartbeats 1000000 in
theorem exhausted_reference {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    ∀ h : Heap (stateBytes (bytes a.initial.mem) p) p.extent,
    requestWord (bytes a.initial.mem) p + 16 ≤ blockBytes h.top →
    select (stateBytes (bytes a.initial.mem) p) (blockBytes h.top)
      (requestWord (bytes a.initial.mem) p) = none →
    ∃ want, requestedOrder (requestWord (bytes a.initial.mem) p) = some want ∧
    let events := exhaustedTrace p want h.top
    ∃ t, Steps p.entry events a.initial t ∧ t.pc = returnPC load ∧ reg t 0 = 0 ∧
      bytes t.mem = outputBytes (bytes a.initial.mem) p ∧
      (∀ event ∈ events, permitted p image.length 0 event) ∧ events.length ≤ 1400 ∧
      t.status = a.initial.status ∧ t.sp = a.initial.sp ∧ t.vregs = a.initial.vregs ∧
      ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = a.initial.regs.read r := by
  dsimp only
  intro h fits absent
  let p := buffers load.actualEntry a
  obtain ⟨want, hi, request, s, entryRun, head, _, _, payload, link, stack, vectors, saved, raw⟩ :=
    entry_request_regular e h fits
  have read : ∀ v w, inside p.stateRegion v w → a.initial.mem.canRead v w = true :=
    fun v w loc => e.readable v w (Or.inl loc)
  have scanned := @find_head p a.initial.mem s h (requestWord (bytes a.initial.mem) p)
    want request hi head e.leases read none absent
  dsimp only at scanned
  obtain ⟨u, scan, stop, frame⟩ := scanned
  have uMem : u.mem = a.initial.mem := frame.1.trans head.bytes
  have uLive : u.status = .Running := frame.2.1.trans head.live
  have uPayload : reg u 2 = p.payload := (frame.2.2.2.2.1 _ (by decide) (by decide) (by decide)).trans payload
  have uLink : reg u 30 = p.continuation := (frame.2.2.2.2.1 _ (by decide) (by decide) (by decide)).trans link
  have outInside : inside p.payloadRegion p.payload 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have last := empty_steps p u (by rw [uMem]; exact e.image) uLive stop uPayload
    (by rw [uMem]; exact e.writable _ _ (Or.inr outInside))
    (leases_no_code e.leases (Or.inr outInside))
  let t := emptyState p u
  obtain ⟨_, _, _, _, ret, _, _, _, _⟩ := e.linked
  have returnAddress : t.pc = returnPC load := uLink.trans ret
  have noRoom : expected (bytes a.initial.mem) p = ⟨0, []⟩ := by
    unfold expected result
    rw [h.size, absent]
  have bytesEq : bytes t.mem = outputBytes (bytes a.initial.mem) p := by
    change bytes (u.mem.write64 p.payload 0) = _
    rw [uMem]
    have raw := write64_bytes a.initial.mem p.payload.toNat 0
      (e.leases.valid p.payloadRegion (by simp [p]))
    have writeResult : bytes (a.initial.mem.write64 p.payload 0) =
      fun q => if p.payload.toNat ≤ q ∧ q < p.payload.toNat + 8 then 0 else bytes a.initial.mem q := by
      simpa using raw
    rw [writeResult]
    funext q
    unfold outputBytes
    rw [noRoom]
    by_cases within : p.payload.toNat ≤ q ∧ q < p.payload.toNat + 8
    · simp only [if_pos within]
      exact (encode_zero _ (by omega)).symm
    · simp only [if_neg within]
      split
      · rename_i stateAddr
        unfold Result.after stateBytes
        simp only [List.foldl_nil, Nat.add_sub_of_le stateAddr.1]
      · rfl
  refine ⟨want, request, t, steps_append (steps_append entryRun scan) last, returnAddress,
    putReg_same _ _ _ (by decide), bytesEq, ?_, ?_, frame.2.1.trans (head.live.trans e.live.symm),
    frame.2.2.1.trans stack, frame.2.2.2.1.trans vectors, ?_⟩
  · intro event mem
    have extent : fixedBytes ≤ p.extent := by have span := h.containsHeap; change fixedBytes ≤ (buffers load.actualEntry a).extent; omega
    simp only [exhaustedTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (regular | marched | rfl | rfl) | tail
    · exact regular_trace_permitted e.leases extent want event regular
    · exact scan_to_permitted e.leases h.maximum extent event marched
    · exact plain_permitted e.leases ⟨19, by decide⟩
    · exact plain_permitted e.leases ⟨20, by decide⟩
    · exact empty_tail_permitted e.leases event tail
  · simp only [exhaustedTrace, regularPrefix, List.length_append, order_trace_length, scan_to_length,
      entryTrace, emptyTail, List.length_cons, List.length_nil]
    have top := h.maximum
    omega
  · intro r high
    have diff (j : BitVec 5) (small : j.toNat < 18) : r ≠ j := by intro q; subst r; omega
    have tOther : reg t r = reg u r := by
      change reg (putReg ((putReg u 1 _).setMem _) 0 _) r = _
      rw [putReg_other _ _ _ _ (diff 0 (by decide))]
      exact putReg_other _ _ _ _ (diff 1 (by decide))
    have regEq := tOther.trans ((frame.2.2.2.2.1 r (diff 9 (by decide))
      (diff 10 (by decide)) (diff 14 (by decide))).trans (saved r high))
    by_cases zero : r = 31#5
    · subst r
      exact frame.2.2.2.2.2.trans raw
    · simpa [reg, State.readReg64, zero] using regEq

end Quic.HeapAlloc.ARM64
