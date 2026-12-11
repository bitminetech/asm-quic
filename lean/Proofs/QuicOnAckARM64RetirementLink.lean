import Expected.QuicOnAckARM64RetirementLink
import Proofs.QuicOnAckARM64RetirementRequest
import Proofs.QuicOnAckARM64Removal

namespace Quic.OnAck.ARM64.Rebound

open Arm64
open Portable (retirementReturn retirementAccounting removalAck eligibleRetirement)

private theorem one {base : Word} {s t : Arm64.State} {site : Nat} {i : Instr}
    (ready : s.status = .Running) (pc : s.pc = addr base site)
    (image : code base s.mem site) (decoded : decode (word site) = some i)
    (effect : (program base).evalInst i s = t) :
    Fetched (program base) s [observe s i] t := by
  obtain ⟨aligned, enabled, word⟩ := image
  refine .next ready ?_ effect (.done _)
  rw [pc]
  simp only [Program.fetchMem, aligned, enabled, word, decoded, Bool.not_true]
  rfl

private theorem appendFetched {p : Program} {s t u : Arm64.State}
    {left right : List Event} (l : Fetched p s left t) (r : Fetched p t right u) :
    Fetched p s (left ++ right) u := by
  induction l with
  | done => exact r
  | next ready fetch step _ ih => exact .next ready fetch step (ih r)


private theorem request_preserves_word (s : Arm64.State) (address : Word)
    (apart : separateRequestWord s address) :
    (recordGoneMemory s).read64 address = s.mem.read64 address := by
  have separated (off : Nat) (limit : off + 8 ≤ 24) (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
      address + BitVec.ofNat 64 k ≠ recordGoneRequest s + BitVec.ofNat 64 off + BitVec.ofNat 64 l := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact apart k hk (off + l) (by omega)
  unfold recordGoneMemory recordGoneHead
  rw [Portable.read64Outside _ _ _ _ (separated 16 (by decide)),
    Portable.read64Outside _ _ _ _ (separated 8 (by decide))]
  apply Portable.read64Outside
  intro k hk l hl
  simpa using separated 0 (by decide) k hk l hl

private theorem sameAck (s t : Arm64.State)
    (regs : ∀ r : BitVec 5, 20 ≤ r.toNat → r.toNat ≤ 23 → reg t r = reg s r)
    (readWords : ∀ i < (reg s 22#5).toNat, ∀ j : Fin 2,
      let a := rangeAddress (reg s 21#5) i + BitVec.ofNat 64 (8 * j.val)
      t.mem.read64 a = s.mem.read64 a) :
    removalAck t = removalAck s := by
  unfold removalAck Portable.removalRanges
  rw [regs 20#5 (by decide) (by decide), regs 21#5 (by decide) (by decide),
    regs 22#5 (by decide) (by decide), regs 23#5 (by decide) (by decide)]
  congr 1
  apply List.map_congr_left
  intro i index
  have reads := readWords i (List.mem_range.mp index)
  have lo := reads ⟨0, by decide⟩
  have hi := reads ⟨1, by decide⟩
  let a := rangeAddress (reg s 21#5) i
  change t.mem.read64 (a + 0#64) = s.mem.read64 (a + 0#64) at lo
  rw [BitVec.add_zero] at lo
  change t.mem.read64 (a + 8#64) = s.mem.read64 (a + 8#64) at hi
  dsimp only
  rw [lo, hi]

theorem fetched_retirement_link : RetirementLinkExpected := by
  intro base target s Granted readOnly ready pc memory linked eligibleBefore nonalias grants callee
  obtain ⟨entry, before, setup, alive, dest, stack, packed, link, state, request, agree, _⟩ :=
    fetched_retirement_setup base target s ready pc memory linked
  obtain ⟨connWord, packetWord, modeWord⟩ := retirement_request_values s
  have conn : retirementConnection entry = reg s 19#5 := by
    simpa only [retirementConnection, packed, state, request] using connWord
  have packet : retirementPacket entry = reg s 0#5 := by
    simpa only [retirementPacket, packed, state, request] using packetWord
  have mode : retirementMode entry = 1#64 := by
    simpa only [retirementMode, packed, request] using modeWord
  let view := retirementView entry
  have memView : view.mem = recordGoneMemory s := packed
  have recordView : reg view 0#5 = reg s 0#5 := packet
  have connectionView : reg view 19#5 = reg s 19#5 := conn
  have sameReg (r : BitVec 5) (lo : 20 ≤ r.toNat) (hi : r.toNat ≤ 29) :
      reg view r = reg s r := by
    have different (p : BitVec 5) (n : p.toNat < 20 ∨ 29 < p.toNat) : r ≠ p := by
      intro eq; subst p; omega
    have start := agree r (different 0#5 (by decide)) (different 1#5 (by decide))
      (different 9#5 (by decide)) (different 10#5 (by decide)) (different 30#5 (by decide))
    simpa [view, retirementView, reg, Arm64.State.readReg64, Arm64.State.writeReg64,
      RegFile.read, RegFile.write, different 0#5 (by decide), different 19#5 (by decide),
      different 31#5 (by decide)] using start
  have coverage : removalAck view = removalAck s :=
    sameAck s view (fun r lo hi => sameReg r lo (by omega)) (fun i hi j => by
      rw [memView]
      exact request_preserves_word _ _ (nonalias.ranges i hi j))
  have infoView : Portable.removalInfo view = Portable.removalInfo s := by
    unfold Portable.removalInfo
    rw [recordView, memView, request_preserves_word _ _ nonalias.info]
  have numberView : view.mem.read64 (reg view 0#5) = s.mem.read64 (reg s 0#5) := by
    rw [recordView, memView, request_preserves_word _ _ nonalias.number]
  have eligible : eligibleRetirement view := by
    unfold eligibleRetirement
    rw [infoView, numberView, coverage, connectionView, sameReg 26#5 (by decide) (by decide)]
    exact eligibleBefore
  have allowed := grants entry dest stack packed state request conn packet
  obtain ⟨ret, inner, run, continuation, restored, accounted, readonly, branchCode⟩ :=
    callee entry alive dest link mode eligible allowed
  let final := ret.setPC (addr base 0x11c)
  have branch := one restored.1 continuation branchCode (i := .b (-208#64))
    (by decide +kernel) (t := final) (by
      change ret.setPC (ret.pc + -208#64) = _
      rw [continuation]
      have back : addr base 0x1ec + -208#64 = addr base 0x11c := by
        simp [addr, BitVec.add_assoc]
      rw [back])
  have recovered : retirementReturn (retirementView entry) final := restored
  refine ⟨entry, final, _, appendFetched setup (appendFetched run branch), packed, conn, packet, mode,
    rfl, recovered, ?_, ?_, ?_, readonly⟩
  · change retirementAccounting view ret at accounted
    unfold retirementAccounting Portable.retireBytes Portable.retireElicit at *
    rw [connectionView, sameReg 26#5 (by decide) (by decide), infoView, memView] at accounted
    dsimp only at accounted
    rw [ request_preserves_word _ _ nonalias.flight, request_preserves_word _ _ nonalias.eliciting] at accounted
    exact accounted
  · exact (sameAck view final (fun r lo hi => recovered.2.2.1 r (by omega) (by omega))
      recovered.2.2.2.1).trans coverage
  · have bit := Portable.retired_keeps_batch_mark view final recovered
    rwa [recordView, infoView] at bit

end Quic.OnAck.ARM64.Rebound
