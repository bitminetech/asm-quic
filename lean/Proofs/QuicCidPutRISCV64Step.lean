import Expected.QuicCidPutRISCV64
import Proofs.QuicCidPutRISCV64Decode
import Proofs.RISCV64WordRAM
import Proofs.QuicCidPutContract

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Quic.CidPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Copy (address)
open Quic.Copy.RISCV64 (scalar fetchDecode fetchedStep ReadGrant)
open Quic.Put24.Contract (Load)

def setPCs (s : RAMMachine) (pc : Address) : RAMMachine := put (put s .nextPC pc) .PC pc

def setRegPC (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r) : RAMMachine :=
  put (put (put s .nextPC pc) r v) .PC pc

theorem addressPC (base : Address) (off increment : Nat) :
    address base off + BitVec.ofNat 64 increment = address base (off + increment) :=
  addressOf base off increment

theorem offsetAt (base : Address) (off : Nat) (small : off < 2^64) :
    (address base off - base).toNat = off := by
  have h : address base off - base = BitVec.ofNat 64 off := by unfold address; bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem evenAt {l : Load .linuxRV} {s : Input} (h : Entry l s) (off : Nat) (even : off % 2 = 0) :
    Sail.BitVec.access (address l.actualEntry off) 0 = 0#1 := by
  have baseEven : l.actualEntry.toNat % 2 = 0 := by have := h.entryAlign; omega
  have modEq : (address l.actualEntry off).toNat % 2 = 0 := by
    rw [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  change BitVec.ofBool ((address l.actualEntry off).getLsbD 0) = 0#1
  simp [BitVec.getLsbD, Nat.testBit_zero, modEq]

theorem stagedOverwrite (s : RAMMachine) (next target : Address) :
    put (put s .nextPC next) .nextPC target = put s .nextPC target := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro r
  by_cases h : Register.nextPC = r <;> simp [h, Std.ExtDHashMap.get?_insert]

theorem stablePut {s : Input} {now : RAMMachine} (h : Stable s now)
    (r : Register) (v : RegisterType r)
    (allowed : r = .PC ∨ r = .nextPC ∨ r = .x10 ∨ r = .x12 ∨ r = .x13 ∨ r = .x15) :
    Stable s (put now r v) := by
  refine ⟨?_, h.2⟩
  intro reg hPC hNext h10 h12 h13 h15
  have diff : r ≠ reg := by
    rcases allowed with eq | eq | eq | eq | eq | eq <;> subst r <;> exact Ne.symm (by assumption)
  rw [read_put_other _ _ _ _ (Ne.symm diff)]
  exact h.1 reg hPC hNext h10 h12 h13 h15

theorem stablePC {s : Input} {now : RAMMachine} (h : Stable s now) (pc : Address) :
    Stable s (setPCs now pc) :=
  stablePut (stablePut h .nextPC _ (by decide)) .PC _ (by decide)

theorem stableRegPC {s : Input} {now : RAMMachine} (h : Stable s now) (pc : Address)
    (r : Register) (v : RegisterType r)
    (allowed : r = .PC ∨ r = .nextPC ∨ r = .x10 ∨ r = .x12 ∨ r = .x13 ∨ r = .x15) :
    Stable s (setRegPC now pc r v) :=
  stablePut (stablePut (stablePut h .nextPC _ (by decide)) r v allowed) .PC _ (by decide)

theorem executeAt {l : Load .linuxRV} {s : Input} (h : Entry l s)
    {now effect : RAMMachine} {off width : Nat} {inst : instruction}
    (stable : Stable s now) (atPC : now.regs.get? .PC = some (address l.actualEntry off))
    (member : off ∈ sites) (decoded : expandedAt off = some (width, inst))
    (step : (scalar inst).run (put now .nextPC (address l.actualEntry (off + width))) =
      .ok (.Retire_Success ()) effect)
    {target : Address} (next : effect.regs.get? .nextPC = some target)
    {observed : Contract.Access}
    (obs : observe (key l s) (address l.actualEntry off) inst now = some observed) :
    Executes (key l s) [observed] now (put effect .PC target) := by
  have fetched := decodedFetch s.map now _ off member atPC
    (evenAt h off (fetchExtent off member).1)
    (h.compressed now stable) (h.landingPadsDisabled now stable) (h.fetch now off stable member)
  rw [decoded] at fetched
  refine Executes.step atPC fetched obs ?_ (.stop _)
  unfold fetchedStep
  rw [run_bind, fetched]
  have pc : (get_arch_pc ()).run now = .ok (address l.actualEntry off) now :=
    run_read now .PC _ atPC
  simp only [retireDecoded, run_bind, pc, run_next_pc, addressPC, step, run_tick _ _ next, run_pure]

theorem followedBy {p : Contract.Public} {first rest : List Contract.Access} {s t u : RAMMachine}
    (a : Executes p first s t) (b : Executes p rest t u) :
    Executes p (first ++ rest) s u := by
  induction a with
  | stop => exact b
  | step pc fetched observed run _ ih => exact .step pc fetched observed run (ih b)

theorem wordRead {map : LinuxMapping} {s : RAMMachine} {a : Address}
    (r : regidx) (pointer : (rX_bits r).run s = .ok a s)
    (grant : ReadGrant map s a 8) (aligned : a.toNat % 8 = 0) :
    (vmem_read r 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes map a 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := grant.mstatus
  obtain ⟨mode, atMode⟩ := grant.translationMode
  have eq : a + (0 : Address) = a := BitVec.add_zero _
  have hit := registerWordRead (mapping := map) (off := (0 : Address)) r pointer
    (by rw [eq]; exact grant.unmasked) status mode atStatus mprv grant.user atMode
    (by rw [eq]; exact grant.granted) (by rw [eq]; exact aligned)
  rwa [eq] at hit

theorem byteRead {map : LinuxMapping} {s : RAMMachine} {a : Address}
    (r : regidx) (pointer : (rX_bits r).run s = .ok a s) (grant : ReadGrant map s a 1) :
    (vmem_read r 0 1 (.Load .Data) false false false).run s = .ok (.Ok (mappedBytes map a 1)) s := by
  obtain ⟨status, atStatus, mprv⟩ := grant.mstatus
  obtain ⟨mode, atMode⟩ := grant.translationMode
  have eq : a + (0 : Address) = a := BitVec.add_zero _
  have hit := registerWidth1Read (mapping := map) r (off := (0 : Address)) pointer
    (by rw [eq]; exact grant.unmasked) status mode atStatus mprv grant.user atMode
    (by rw [eq]; exact grant.granted) (by omega)
  rwa [eq] at hit

theorem loadWordEffect (s : RAMMachine) (src dst : regidx) (word : Address) (t : RAMMachine)
    (read : (vmem_read src 0 8 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (written : (wX_bits dst word).run s = .ok () t) :
    (execute_LOAD 0 src dst false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false word = word from BitVec.signExtend_eq word, written]
  rfl

theorem loadByteEffect (s : RAMMachine) (src dst : regidx) (byte : BitVec 8) (t : RAMMachine)
    (read : (vmem_read src 0 1 (.Load .Data) false false false).run s = .ok (.Ok byte) s)
    (written : (wX_bits dst (byte.zeroExtend 64)).run s = .ok () t) :
    (execute_LOAD 0 src dst true 1).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value true byte = byte.zeroExtend 64 from rfl, written]
  rfl

theorem storeWordEffect (s : RAMMachine) (src dst : regidx) (off : BitVec 12) (word a physical : Address)
    (atDst : (rX_bits dst).run s = .ok a s) (atData : (rX_bits src).run s = .ok word s)
    (grant : OrdinaryWordWrite s (a + sign_extend (m := 64) off) physical)
    (aligned : (a + sign_extend (m := 64) off).toNat % 8 = 0) :
    (execute_STORE off src dst 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  have unmasked := grant.unmasked
  have writable := virtualWordWrite grant aligned word
  have write : (vmem_write dst (sign_extend (m := 64) off) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
    simp only [EStateM.run] at atDst unmasked writable
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, atDst, unmasked, writable,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  simp only [execute_STORE, run_bind, run_pure, width, atData]
  erw [low, write]
  rfl

theorem storeByteEffect (s : RAMMachine) (src dst : regidx) (word a physical : Address)
    (atDst : (rX_bits dst).run s = .ok a s) (atData : (rX_bits src).run s = .ok word s)
    (grant : OrdinaryByteWrite s a physical) :
    (execute_STORE 0 src dst 1).run s = .ok (.Retire_Success ()) (patchRAM s physical (word.truncate 8)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) =
      word.truncate 8 := rfl
  have eq : a + (0 : Address) = a := BitVec.add_zero _
  have write := registerByteWrite dst (off := (0 : Address)) (physical := physical) atDst
    (by rw [eq]; exact grant) (word.truncate 8)
  simp only [execute_STORE, run_bind, run_pure, width, atData]
  erw [low, write]
  rfl

end Quic.CidPut.RISCV64
