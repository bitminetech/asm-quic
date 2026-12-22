import Proofs.QuicTlsHashRISCV64Platform

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {q : Scope} {p : Placement} {m : Machine} {s : CPU}

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, Functions.not])


private theorem width_positive (w : Width) : 0 < w.bytes := by cases w <;> decide

private theorem extend_readValue (m : Memory) (a : Addr) (w : Width) :
    extend_value (w == .byte) (readValue m a w.bytes) = w.load m a := by
  cases w <;> simp [Width.load, Width.bytes, extend_value, readValue_one, readValue_four,
    readValue_eight, zero_extend, sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend]

private theorem writeByteList_storeWidth (m : Memory) (a : Addr) (v : Addr) (w : Width) :
    writeByteList m (storeBytes (n := w.bytes) a (v.setWidth (8 * w.bytes))) = w.store m a v := by
  cases w <;> simp [Width.store, Width.bytes, writeByteList_store_one,
    writeByteList_store_four, writeByteList_store_eight]

private theorem extractWord (v : Addr) (w : Width) :
    (Sail.BitVec.extractLsb v (((w.bytes : Int) * 8) - 1).toNat 0).setWidth (8 * w.bytes) =
      v.setWidth (8 * w.bytes) := by
  cases w <;> simp [Width.bytes, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.setWidth_eq_extractLsb']


structure Match (q : Scope) (m : Machine) (s : CPU) : Prop where
  regs : RegistersAgree m s
  mirror : Mirror q.mapping m s.mem
  live : q.live m

def Frame (q : Scope) (m u : Machine) : Prop :=
  Resident m u ∧ ∀ i, (∀ a, q.write a → (q.mapping.physical a).toNat ≠ i) → u.mem[i]? = m.mem[i]?

theorem Frame.trans {u v : Machine} (a : Frame q m u) (b : Frame q u v) : Frame q m v :=
  ⟨a.1.trans b.1, fun i h => (b.2 i h).trans (a.2 i h)⟩

theorem Frame.live {u : Machine} (P : Platform q) (same : Frame q m u) (start : q.live m) : q.live u :=
  ⟨start.1.trans same.1, fun i h => (same.2 i (fun a w eq => P.writable a w (eq.symm ▸ h))).trans (start.2 i h)⟩

theorem Match.next (v : Match q m s) (pc : Addr) : Match q (setNextPC m pc) s :=
  ⟨v.regs.next pc,v.mirror,⟨v.live.1.trans ⟨IntegerFrame.setNextPC m pc,fun _ h => h⟩,v.live.2⟩⟩

theorem effectLoad (P : Platform q) (v : Match q m s) (base dst : Crypto.RISCV64.Reg)
    (imm : BitVec 12) (w : Width) :
    let a := s.reg base + imm.signExtend 64
    a.toNat % w.bytes = 0 → Span q.read a w.bytes →
    (Quic.RVPlatform.execute_LOAD imm (.Regidx base) (.Regidx dst) (w == .byte) w.bytes).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (w.load s.mem a)) := by
  intro a aligned allowed
  obtain ⟨ram,unmasked⟩ := P.load _ v.live _ w aligned allowed
  have pr := P.profile m v.live
  have adr := transform m s base (imm.signExtend 64) w.bytes (.Load .Data) v.regs unmasked
  have val := virtualRead pr v.mirror a w.bytes (width_positive w)
    (scalarDataRAM_of_aligned m a w pr.mask aligned) ram
  let unsigned := w == .byte
  have read :
      (Quic.RVPlatform.vmem_read (.Regidx base) (imm.signExtend 64) w.bytes (.Load .Data) false false false).run m =
        .ok (.Ok (readValue s.mem a w.bytes)) m := by
    simp only [EStateM.run, a] at adr val
    simpState [Quic.RVPlatform.vmem_read, adr, val]
    rfl
  have wr := run_writeGpr m dst (extend_value unsigned (readValue s.mem a w.bytes))
  simp only [EStateM.run] at read wr
  have widthCheck : w.bytes ≤ Functions.xlen_bytes := by cases w <;> decide
  rw [← extend_readValue s.mem a w]
  simp [Quic.RVPlatform.execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, read, unsigned, wr,
    RETIRE_SUCCESS]


theorem effectStore (P : Platform q) (h : Match q m s) (base src : Crypto.RISCV64.Reg)
    (imm : BitVec 12) (w : Width) :
    let a := s.reg base + imm.signExtend 64
    a.toNat % w.bytes = 0 → Span q.write a w.bytes →
    ∃ m', (Quic.RVPlatform.execute_STORE imm (.Regidx src) (.Regidx base) w.bytes).run m =
      .ok (.Retire_Success ()) m' ∧ m'.regs = m.regs ∧ Frame q m m' ∧
      Mirror q.mapping m' (w.store s.mem a (s.reg src)) := by
  intro a aligned allowed
  obtain ⟨ram,unmasked⟩ := P.store _ h.live _ w aligned allowed
  have pr := P.profile m h.live
  let v := (s.reg src).setWidth (8*w.bytes)
  have adr := transform m s base (imm.signExtend 64) w.bytes (.Store .Data) h.regs unmasked
  have val := virtualWrite pr a w.bytes v (width_positive w)
    (scalarDataRAM_of_aligned m a w pr.mask aligned) ram
  have write :
      (Quic.RVPlatform.vmem_write (.Regidx base) (imm.signExtend 64) w.bytes v (.Store .Data) false false false).run m =
        .ok (.Ok true) (patchBytes q.mapping m (storeBytes a v)) := by
    simp only [EStateM.run, a] at adr val
    simpState [Quic.RVPlatform.vmem_write, adr, val]
    rfl
  have cells : ∀ e ∈ storeBytes a v, q.write (BitVec.ofNat 64 e.1) := by
    intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    change q.write (BitVec.ofNat 64 (a.toNat + i.val))
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact allowed _ i.isLt
  obtain ⟨mir,frame,regs,other⟩ := patch_frame P _ _ h.mirror _ cells
  refine ⟨_,?_,regs,⟨frame,fun i hi => other i (fun e he => hi _ (cells e he))⟩,?_⟩
  · have rd := run_readGpr m s h.regs src
    simp only [EStateM.run] at write rd
    have widthCheck : w.bytes ≤ Functions.xlen_bytes := by cases w <;> decide
    simp [Quic.RVPlatform.execute_STORE, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.assert, widthCheck, sign_extend, Sail.BitVec.signExtend, rd, write,
      extractWord (s.reg src) w, v, RETIRE_SUCCESS]
  · rw [← writeByteList_storeWidth];exact mir

end Quic.TlsHash.RISCV64.Native
