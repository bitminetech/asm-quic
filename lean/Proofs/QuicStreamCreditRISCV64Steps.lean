import Proofs.QuicStreamCreditRISCV64

noncomputable section
namespace Quic.StreamCredit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def Frame (s : Guest) (m : RAMMachine) : Prop :=
  ProtectedFrame s.footprint s.machine m ∧
  s.machine.regs.get? .x11 = m.regs.get? .x11 ∧ s.machine.regs.get? .x12 = m.regs.get? .x12

def Frame.afterPut {s : Guest} {m : RAMMachine} (fr : Frame s m) (rg : Register)
    (v : RegisterType rg) (scratch : ScratchRegister rg) (h11 : Register.x11 ≠ rg)
    (h12 : Register.x12 ≠ rg) : Frame s (put m rg v) :=
  ⟨frame_trans fr.1 (frame_put s.footprint m rg v scratch),
    fr.2.1.trans (read_put_other _ _ _ _ h11).symm,
    fr.2.2.trans (read_put_other _ _ _ _ h12).symm⟩

def Frame.pc {s : Guest} {m : RAMMachine} (fr : Frame s m) (pc : Baseline.Address) :
    Frame s (put m .PC pc) := fr.afterPut _ _ (by simp [ScratchRegister]) (by decide) (by decide)

def Frame.next {s : Guest} {m : RAMMachine} (fr : Frame s m) (pc : Baseline.Address) :
    Frame s (put m .nextPC pc) := fr.afterPut _ _ (by simp [ScratchRegister]) (by decide) (by decide)

theorem append {a b c : RAMMachine} {es fs : List Access}
    (left : Executes es a b) (right : Executes fs b c) : Executes (es ++ fs) a c := by
  induction left with
  | stop => exact right
  | next here step _ ih => exact .next here step (ih right)

theorem address_add (b : Baseline.Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem pc_mod4 {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (i : Nat) :
    (address l.actualEntry i).toNat % 4 = i % 4 := by
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, e.entryAligned, Nat.zero_add,
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.mod_mod]

theorem lowbit (a : Baseline.Address) (even : a.toNat % 2 = 0) : Sail.BitVec.access a 0 = 0#1 := by
  change BitVec.ofBool (a.getLsbD 0) = 0#1
  simp [BitVec.getLsbD, Nat.testBit_zero, even]

theorem pc_even {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (i : Nat)
    (even : i % 2 = 0) : Sail.BitVec.access (address l.actualEntry i) 0 = 0#1 := by
  apply lowbit
  have m := congrArg (· % 2) (pc_mod4 e i)
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), even] using m

def fetchWidth (i n : Nat) : Nat := if i % 4 = 0 then 4 else n
def plain (b : Baseline.Address) (i n : Nat) : Access := ⟨address b i, fetchWidth i n, none, none⟩
def readAt (b : Baseline.Address) (i n : Nat) (p : Baseline.Address) : Access :=
  ⟨address b i, fetchWidth i n, some (p, 8), none⟩
def writeAt (b : Baseline.Address) (i n : Nat) (p : Baseline.Address) : Access :=
  ⟨address b i, fetchWidth i n, none, some (p, 8)⟩

def staged (b : Baseline.Address) (m : RAMMachine) (i n : Nat) : RAMMachine :=
  put m .nextPC (address b (i+n))

def retired (q : RAMMachine) (pc : Baseline.Address) : RAMMachine := put q .PC pc

theorem step_one {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m q : RAMMachine} (fr : Frame s m) (i n : Nat) (site : i ∈ sites)
    (even : i % 2 = 0) (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (ins : instruction) (dec : decodedAt i = (n,ins))
    (next : Baseline.Address) (event : Access) (eventPC : event.pc = address l.actualEntry i)
    (obs : (observed (fetchWidth i n) ins).run m = .ok event m)
    (effect : (scalar ins).run (staged l.actualEntry m i n) = .ok (.Retire_Success ()) q)
    (atNext : q.regs.get? .nextPC = some next) :
    Executes [event] m (retired q next) := by
  have decoded := decode_fetched e fr.1 i site pc (pc_even e i even)
  rw [dec] at decoded
  have actualPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
  have ret : (retireDecoded scalar n ins).run m = .ok true (retired q next) := by
    apply retire_decoded scalar n ins _ next pc _ atNext
    simpa only [staged, address_add] using effect
  simp only [fetchWidth] at obs
  have step : fetchedStep.run m = .ok (some event) (retired q next) := by
    simp only [fetchedStep, run_bind, decoded, actualPC, pc_mod4 e i, obs, ret,
      if_true, run_pure]
  exact .next (eventPC.symm ▸ pc) step (.stop _)

theorem step_value {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : Frame s m) (i n : Nat) (site : i ∈ sites)
    (even : i % 2 = 0) (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (ins : instruction) (dec : decodedAt i = (n,ins))
    (rg : Register) (v : RegisterType rg) (notNext : Register.nextPC ≠ rg)
    (obs : (observed (fetchWidth i n) ins).run m = .ok (plain l.actualEntry i n) m)
    (effect : (scalar ins).run (staged l.actualEntry m i n) =
      .ok (.Retire_Success ()) (put (staged l.actualEntry m i n) rg v)) :
    Executes [plain l.actualEntry i n] m
      (retired (put (staged l.actualEntry m i n) rg v) (address l.actualEntry (i+n))) :=
  step_one e fr i n site even pc ins dec _ _ rfl obs effect
    ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))

theorem read_staged {b : Baseline.Address} {m : RAMMachine} {i n} {rg : Register} {v : RegisterType rg}
    (h : m.regs.get? rg = some v) (away : rg ≠ .nextPC) :
    (staged b m i n).regs.get? rg = some v :=
  (read_put_other _ _ _ _ away).trans h

theorem data_mod8 (b : Baseline.Address) (i : Nat) (align : b.toNat % 8 = 0) (off : i % 8 = 0) :
    (address b i).toNat % 8 = 0 := by
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, align,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), off]

theorem readAligned {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (a : Baseline.Address) (which : a ∈ readAddresses s.buffers) : a.toNat % 8 = 0 := by
  simp only [readAddresses, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact data_mod8 _ _ e.geometry.configAligned (by decide)
          | exact data_mod8 _ _ e.geometry.connectionAligned (by decide)
          | exact data_mod8 _ _ e.geometry.streamAligned (by decide)

theorem writeInRead (b : Buffers) (p : Baseline.Address) (h : p ∈ writeAddresses b) :
    p ∈ readAddresses b := by
  simp only [writeAddresses, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [readAddresses]

end Quic.StreamCredit.RISCV64
