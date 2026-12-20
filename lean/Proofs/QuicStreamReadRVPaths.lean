import Models.RISCV64Resident
import Proofs.QuicStreamReadRVInstructions

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

def RegistersAndRAMOnly (a b : RAMMachine) : Prop :=
  {b with regs := a.regs, mem := a.mem} = a

theorem RegistersAndRAMOnly.refl (m : RAMMachine) : RegistersAndRAMOnly m m := by
  cases m
  rfl

theorem RegistersAndRAMOnly.trans {a b c : RAMMachine}
    (ab : RegistersAndRAMOnly a b) (bc : RegistersAndRAMOnly b c) : RegistersAndRAMOnly a c := by
  have h := congrArg (fun x : RAMMachine => {x with regs := a.regs, mem := a.mem}) bc
  exact h.trans ab

structure Stable (s : Guest) (m : RAMMachine) : Prop where
  framed : Framed s m
  model : RegistersAndRAMOnly s.machine m
  resident : RetainsRAM s.machine m
  present : (s.machine.regs.get? .x10).isSome → (m.regs.get? .x10).isSome

theorem Stable.initial (s : Guest) : Stable s s.machine :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, RegistersAndRAMOnly.refl _, fun _ hi => hi, fun hi => hi⟩

theorem Stable.advance {s : Guest} {m : RAMMachine} (state : Stable s m)
    (b : Word) (i n : Nat) (out : Register) (value : RegisterType out) (sc : ScratchRegister out) :
    Stable s (advance b m i n out value) :=
  ⟨afterValue state.framed out value sc, state.model, state.resident, by
    intro hi
    by_cases same : Register.x10 = out
    · subst out
      rw [advanceRead _ (by decide)]
      rfl
    · rw [advanceKeep _ (by decide) (by decide) same]
      exact state.present hi⟩

theorem Stable.jump {s : Guest} {m : RAMMachine} (state : Stable s m) (b : Word) (i : Nat) :
    Stable s (jump b m i) :=
  ⟨jumpFrame state.framed i, state.model, state.resident, by
    intro hi
    unfold Quic.StreamRead.RISCV64.jump retired
    rw [read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)]
    exact state.present hi⟩

theorem Stable.patch {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    {m : RAMMachine} (state : Stable s m) (loc : Word) (byte : Byte)
    (dst : (destinationRegion (key l s)).Contains loc) : Stable s (patchRAM m (s.physicalAt loc) byte) :=
  ⟨afterByteWrite h state.framed byte dst, state.model, by
    intro i hi
    by_cases same : i = (s.physicalAt loc).toNat
    · rw [same, patchRAM_at]
      rfl
    · rw [patchRAM_outside _ _ _ _ same]
      exact state.resident i hi, state.present⟩

theorem scopeWord {k : Public} (g : Geometry .linuxRV k) {r : Region}
    (loan : r ∈ dataLoans .linuxRV k) (aligned : r.base.toNat % 8 = 0) {offset : Nat}
    (off : offset % 8 = 0) (fit : offset + 8 ≤ r.size) : ReadScope k (address r.base offset) 8 :=
  ⟨Or.inl ⟨rfl, data_mod8 _ _ aligned off⟩, r, loan,
    address_within _ (g.validReads _ (List.mem_cons_of_mem _ loan)) _ _ (by decide) fit⟩

theorem scopeByte {k : Public} (g : Geometry .linuxRV k) {r : Region}
    (loan : r ∈ dataLoans .linuxRV k) {offset : Nat} (fit : offset + 1 ≤ r.size) :
    ReadScope k (address r.base offset) 1 :=
  ⟨Or.inr rfl, r, loan, address_within _ (g.validReads _ (List.mem_cons_of_mem _ loan)) _ _ (by decide) fit⟩

theorem mappedWidthOne (s : Guest) (m : RAMMachine) (a : Word) :
    mappedBytes (view s m) a 1 = liveByte s m a := by
  simp [mappedBytes, view]

theorem mappedWordStable {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    {m : RAMMachine} (fr : Framed s m) {a : Word} (scope : ReadScope (key l s) a 8) :
    mappedBytes (view s m) a 8 = read64 s a := by
  have aux (n : Nat) : ∀ off, off + n ≤ 8 →
      mappedBytes (view s m) (address a off) n =
        mappedBytes (view s s.machine) (address a off) n := by
    induction n with
    | zero => intro off _; rfl
    | succ n ih =>
      intro off bound
      have held : s.footprint (s.physicalAt (address a off)).toNat :=
        h.protectedRead a 8 scope off (by omega)
      have same : liveByte s m (address a off) = liveByte s s.machine (address a off) :=
        liveByte_stable fr held
      cases n with
      | zero => exact same
      | succ n =>
        change mappedBytes (view s m) (address a off) (n+2) = mappedBytes (view s s.machine) (address a off) (n+2)
        simp only [mappedBytes, view]
        have tail := ih (off+1) (by omega)
        simp only [view] at tail
        rw [show address a off + 1#64 = address a (off+1) from address_add _ _ _, tail, same]
  simpa [read64] using aux 8 0 (by decide)

theorem advancePC (base : Word) (m : RAMMachine) (i n : Nat) (r : Register) (v : RegisterType r) :
    At base (advance base m i n r v) (i+n) :=
  read_put _ _ _

theorem jumpPC (base : Word) (m : RAMMachine) (i : Nat) : At base (jump base m i) i :=
  read_put _ _ _

theorem reg_known {m : RAMMachine} {r : Register} [Inhabited (RegisterType r)]
    (known : (m.regs.get? r).isSome) : m.regs.get? r = some (reg m r) := by
  unfold reg
  cases eq : m.regs.get? r with
  | none => simp [eq] at known
  | some v => rfl

theorem statusRet {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    (info : Stable s m) (i : Nat) (pc : At l.actualEntry m i)
    (which : i = 180 ∨ i = 184 ∨ i = 188) :
    ∃ t, Executes l.actualEntry [plain l.actualEntry i 2, plain l.actualEntry (i+2) 2] m t ∧
      Stable s t ∧ t.mem = m.mem ∧ t.regs.get? .PC = some (continuation l) ∧
      reg t .x10 = if i = 180 then 2#64 else if i = 184 then 1#64 else 0#64 := by
  have close (start : Nat) (v : Word)
      (first : Executes l.actualEntry [plain l.actualEntry start 2] m (advance l.actualEntry m start 2 .x10 v))
      (ret : start+2 ∈ offsets)
      (dec : decodedAt (start+2) = (2, .JALR (0,rvReg 1,rvReg 0))) :
      ∃ t, Executes l.actualEntry [plain l.actualEntry start 2, plain l.actualEntry (start+2) 2] m t ∧
        Stable s t ∧ t.mem = m.mem ∧ t.regs.get? .PC = some (continuation l) ∧ reg t .x10 = v := by
    let mid := advance l.actualEntry m start 2 .x10 v
    have stable := info.advance l.actualEntry start 2 .x10 v (by simp [ScratchRegister])
    have tail := retStep e stable.framed ret dec (advancePC _ _ _ _ _ _)
    let t := retired (put mid .nextPC (continuation l)) (continuation l)
    have fr : Framed s t := frame_trans
      (frame_trans stable.framed (frame_put _ mid .nextPC (continuation l) (by simp [ScratchRegister])))
      (frame_put _ _ .PC (continuation l) (by simp [ScratchRegister]))
    refine ⟨t, append first tail, ⟨fr, stable.model, stable.resident, by
          intro hi
          unfold t retired
          rw [read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC),
            read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)]
          exact stable.present hi⟩, rfl, read_put _ _ _, ?_⟩
    unfold reg t retired
    rw [read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC), advanceRead _ (by decide)]
    rfl
  rcases which with rfl | rfl | rfl
  · simpa using close 180 2 (site180 e info.framed pc) (by decide) rfl
  · simpa using close 184 1 (site184 e info.framed pc) (by decide) rfl
  · simpa using close 188 0 (site188 e info.framed pc) (by decide) rfl

end Quic.StreamRead.RISCV64
