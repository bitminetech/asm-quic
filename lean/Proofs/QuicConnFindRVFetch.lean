import Proofs.QuicConnFindRVDecode

namespace Quic.ConnFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Profile)
open Registered
open Quic.StreamFind.RISCV64 (Encoding decode encodingBytes)
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private def encodingMatches (row : Nat × Encoding × instruction) : Bool :=
  let low := half row.1
  match row.2.1 with
  | .compressed expected => isRVC low && (low == expected)
  | .full expected => !isRVC low && ((BitVec.append (half (row.1 + 2)) low : BitVec 32) == expected)

private theorem linked_encodings : instructionSites.all encodingMatches = true := by decide +kernel

theorem fetch_site (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.start s)
    {row : Nat × Encoding × instruction} (member : row ∈ instructionSites)
    (atPC : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 row.1))
    (aligned : Sail.BitVec.access (c.p.pc + BitVec.ofNat 64 row.1) 0 = 0#1) :
    fetchOpcode.run s = .ok (some ((encodingBytes row.2.1).length, row.2.2)) s := by
  have site : (row.1, (encodingBytes row.2.1).length) ∈ sites .linuxRV := by
    rw [← instruction_extents]
    exact List.mem_map.mpr ⟨row, member, rfl⟩
  obtain ⟨wordScope, lowScope, upperScope⟩ := c.codeScope _ _ site
  have fetched := fetch_from_initial_frame c.platform frame _ _ _ wordScope lowScope upperScope
    (c.code _ _ site) c.misa atPC aligned
  have misa : s.regs.get? .misa = some 0x800000000014112d#64 := by
    rw [← frame.1 .misa (by simp [ScratchRegister])]
    exact c.misa
  have decoded := instruction_decodes s (zca_of_frame frame c.misa)
    (landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege) misa row member
  have same := List.all_eq_true.mp linked_encodings row member
  rcases row with ⟨n, enc, instr⟩
  cases enc with
  | compressed expected =>
    simp only [encodingMatches, Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨short, bytes⟩ := same
    rw [if_pos short, bytes] at fetched
    simp only [decode] at decoded
    simp [fetchOpcode, run_map, fetched, decoded, encodingBytes]
  | full expected =>
    simp only [encodingMatches, Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨long, bytes⟩ := same
    have no : isRVC (half n) ≠ true := by intro yes; simp [yes] at long
    change (half (n + 2) +++ half n) = expected at bytes
    rw [if_neg no, bytes] at fetched
    simp only [decode] at decoded
    simp [fetchOpcode, run_map, fetched, decoded, encodingBytes]

theorem fetchedAt (c : Context) {s t u : RAMMachine}
    {events : List Registered.TraceEvent} {event : Registered.TraceEvent}
    (frame : ProtectedFrame c.footprint c.p.start s)
    {row : Nat × Encoding × instruction} (member : row ∈ instructionSites)
    (atPC : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 row.1))
    (notReturn : c.p.pc + BitVec.ofNat 64 row.1 ≠ c.p.target)
    (aligned : Sail.BitVec.access (c.p.pc + BitVec.ofNat 64 row.1) 0 = 0#1)
    (seen : observe s (c.p.pc + BitVec.ofNat 64 row.1) row.2.2 = event)
    (effect : (retireDecoded executeSite (encodingBytes row.2.1).length row.2.2).run s =
      .ok true t) (tail : Fetched c.p.target t events u) :
    Fetched c.p.target s (event :: events) u := by
  rw [← seen]
  exact .next atPC notReturn (fetch_site c frame member atPC aligned) effect tail

theorem fetched_unique {target : Word} {s a b : RAMMachine} {left right : List Registered.TraceEvent}
    (ha : Fetched target s left a) (hb : Fetched target s right b) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done s pc =>
    cases hb with
    | done => exact ⟨rfl, rfl⟩
    | next pc' separate =>
      exact (separate (Option.some.inj (pc'.symm.trans pc))).elim
  | next pc separate instr step _ ih =>
    cases hb with
    | done _ pc' => exact (separate (Option.some.inj (pc.symm.trans pc'))).elim
    | next pc' _ instr' step' tail =>
      cases Option.some.inj (pc.symm.trans pc')
      obtain ⟨sameInstruction, _⟩ := EStateM.Result.ok.inj (instr.symm.trans instr')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj sameInstruction)
      obtain ⟨_, rfl⟩ := EStateM.Result.ok.inj (step.symm.trans step')
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

end Quic.ConnFind.RISCV64
