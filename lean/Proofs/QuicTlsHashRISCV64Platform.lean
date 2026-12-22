import Proofs.RISCV64Resident
import Expected.QuicTlsHashRISCV64Platform
import Proofs.AsmCrypto.RISCV64.SailFullCall
import Proofs.QuicTlsHashRISCV64Trace
import Proofs.QuicTlsHashReference

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {q : Scope} {p : Placement} {m : Machine} {s : CPU}

def Mirror (p : Placement) (m : Machine) (v : Crypto.RISCV64.Memory) : Prop :=
  ∀ a, (view p m).byteAt a = v.read8 a

theorem Mirror.read {v : Crypto.RISCV64.Memory} (h : Mirror p m v) (a : Addr) (n : Nat) :
    mappedBytes (view p m) a n = readValue v a n := by
  match n with
  | 0 => rfl
  | 1 => exact h a
  | n+2 =>
    rw [mappedBytes,readValue,Mirror.read h _ (n+1),h]; rfl

theorem Resident.trans {u v : Machine} (f : Resident m u) (g : Resident u v) : Resident m v :=
  ⟨f.toIntegerFrame.trans g.toIntegerFrame,f.retains.trans g.retains⟩

theorem changeRAM (u : Machine) (a : Addr) (v : BitVec 8) : Resident u (patchRAM u a v) :=
  ⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,RetainsRAM.patchByte _ _ _⟩

theorem patch_frame (P : Platform q) (v : Crypto.RISCV64.Memory) (m : Machine)
    (same : Mirror q.mapping m v) (xs : List (Nat × BitVec 8))
    (allowed : ∀ e ∈ xs, q.write (BitVec.ofNat 64 e.1)) :
    Mirror q.mapping (patchBytes q.mapping m xs) (writeByteList v xs) ∧
    Resident m (patchBytes q.mapping m xs) ∧ (patchBytes q.mapping m xs).regs = m.regs ∧
    ∀ i, (∀ e ∈ xs, (q.mapping.physical (BitVec.ofNat 64 e.1)).toNat ≠ i) →
      (patchBytes q.mapping m xs).mem[i]? = m.mem[i]? := by
  induction xs generalizing v m with
  | nil => exact ⟨same,⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩,.refl _⟩,rfl,fun _ _ => rfl⟩
  | cons e xs ih =>
    let a := BitVec.ofNat 64 e.1
    let u := patchRAM m (q.mapping.physical a) e.2
    have next : Mirror q.mapping u (v.write8 a e.2) := by
      intro b
      by_cases eq : a = b
      · rw [← eq]; simp [view,u,patchRAM,Std.ExtHashMap.getElem?_insert,Arm64.Memory.read8,Arm64.Memory.write8]
      have diff : (q.mapping.physical a).toNat ≠ (q.mapping.physical b).toNat :=
        fun h => eq (P.injective a b (allowed _ List.mem_cons_self) (BitVec.eq_of_toNat_eq h))
      simpa [view,u,patchRAM,Std.ExtHashMap.getElem?_insert,diff,Ne.symm diff,Arm64.Memory.read8,Arm64.Memory.write8,
        Ne.symm eq] using same b
    obtain ⟨mir,sys,regs,outside⟩ := ih _ _ next (fun _ h => allowed _ (List.mem_cons_of_mem _ h))
    refine ⟨mir,(changeRAM m _ _).trans sys,regs,?_⟩
    intro i hi
    change (patchBytes q.mapping u xs).mem[i]? = _
    rw [outside i (fun _ h => hi _ (List.mem_cons_of_mem _ h))]
    have ne : (q.mapping.physical a).toNat ≠ i := hi _ List.mem_cons_self
    simp [u,patchRAM,Std.ExtHashMap.getElem?_insert,ne]

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, Functions.not])


theorem transform (m : Machine) (v : CPU) (base : Crypto.RISCV64.Reg)
    (offset : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (regs : RegistersAgree m v)
    (addr : (Quic.RVPlatform.transform_effective_address (.Virtaddr (v.reg base + offset)) access).run m =
      .ok (.Virtaddr (v.reg base + offset)) m) :
    (Quic.RVPlatform.get_transformed_data_addr (.Regidx base) offset access n).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (v.reg base + offset))) m := by
  have read := run_readGpr m v regs base
  simp only [EStateM.run] at read addr
  simp [Quic.RVPlatform.get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, addr]

theorem virtualRead (pr : Profile m) (h : Mirror p m s.mem) (a : Addr) (n : Nat)
    (positive : 0 < n) (geometry : ScalarDataRAM m a n)
    (ram : OrdinaryRead (view p m) m a n (.Load .Data)) :
    (Quic.RVPlatform.vmem_read_addr (.Virtaddr a) n (.Load .Data) false false false).run m =
      .ok (.Ok (readValue s.mem a n)) m := by
  obtain ⟨phys,addr,data⟩ := ram.mapped
  rw [h.read] at data
  have read : (Quic.RVPlatform.translate_and_read_value (.Virtaddr a) n (.Load .Data) false false false).run m =
      .ok (.Ok (.Physaddr phys,readValue s.mem a n)) m := by
    simp only [EStateM.run] at addr data
    simp [Quic.RVPlatform.translate_and_read_value, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      addr, data]
  obtain ⟨status,hStatus,hMprv⟩ := pr.status
  obtain ⟨mode,selected⟩ := pr.translation
  have page := geometry.singlePage
  have alignment := geometry.aligned
  simp only [EStateM.run] at page read selected
  simpState [Quic.RVPlatform.vmem_read_addr, hStatus, hMprv, pr.user, selected, page, alignment, read,
    sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]
  rw [show (8 * (n : Int) - 1).toNat + 1 = 8 * n by omega]
  simp

private theorem storeSlice (n : Nat) (v : BitVec (8 * n)) (positive : 0 < n) :
    (Sail.BitVec.extractLsb v (8 * (n : Int) - 1).toNat 0).setWidth (8 * n) = v := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]
  rw [show (8 * (n : Int) - 1).toNat - 0 + 1 = 8 * n by omega]
  simp


theorem virtualWrite (pr : Profile m) (a : Addr) (n : Nat) (v : BitVec (8*n))
    (positive : 0 < n) (geometry : ScalarDataRAM m a n) (ram : Grant p m a n) :
    (Quic.RVPlatform.vmem_write_addr (.Virtaddr a) n v (.Store .Data) false false false).run m =
      .ok (.Ok true) (patchBytes p m (storeBytes a v)) := by
  obtain ⟨status,hStatus,hMprv⟩ := pr.status
  obtain ⟨mode,selected⟩ := pr.translation
  have page := geometry.singlePage
  have alignment := geometry.aligned
  have addr := ram.trans
  have ea := ram.permit
  have write := ram.data v
  simp only [EStateM.run] at page addr ea write selected
  simpState [Quic.RVPlatform.vmem_write_addr, hStatus, hMprv, pr.user, selected, page, alignment, addr, ea, write,
    sys_misaligned_order_decreasing, bits_of_virtaddr, is_store_conditional,
    PreSail.assert, storeSlice n v positive]

end Quic.TlsHash.RISCV64.Native
