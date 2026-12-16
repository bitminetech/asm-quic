import Proofs.RISCV64ResidentWord
import Proofs.QuicDerSigGetRISCV64Memory

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_zero address_add region)
open Quic.DerIntGet.RISCV64 (r reg advance setPCs Assignment GPR Resolved
  operandIndex rvOperand branchTest)
open Quic.Put24.Contract (Load)

def ByteFrame (g : Invocation) (writable : Address → Prop) (s t : RAMMachine) : Prop :=
  ∀ a, ¬ writable a → liveByte g t a = liveByte g s a

theorem ByteFrame.trans {g} {writable : Address → Prop} {s t u : RAMMachine}
    (before : ByteFrame g writable s t) (after : ByteFrame g writable t u) :
    ByteFrame g writable s u := fun a outside => (after a outside).trans (before a outside)

theorem ByteFrame.mono {g} {writable allowed : Address → Prop} {s t : RAMMachine}
    (h : ByteFrame g writable s t) (incl : ∀ a, writable a → allowed a) :
    ByteFrame g allowed s t := fun a outside => h a (fun w => outside (incl a w))

theorem physicalOutside {l g s a v} (h : Loaded l g)
    (contiguous : ∀ i < 8, g.physicalAt (address a i) = address (g.physicalAt a) i)
    (valid : (region a 8).Valid) (writable : ∀ i < 8, Writable (key l g) g.extents (address a i)) :
    ByteFrame g (region a 8).Contains s (patchWord s (g.physicalAt a) v) := by
  intro q outside
  unfold liveByte
  rw [patchWord_outside]
  intro i hi eq
  have same : g.physicalAt q = g.physicalAt (address a i) := by
    rw [contiguous i hi]
    exact BitVec.eq_of_toNat_eq eq
  have hit := Quic.DerIntGet.contains_of_index _ valid hi
  rw [h.writableNoSynonym _ (writable i hi) _ same.symm] at hit
  exact outside hit

theorem patchWordRead {g s a v}
    (contiguous : ∀ i < 8, g.physicalAt (address a i) = address (g.physicalAt a) i) :
    liveWord g (patchWord s (g.physicalAt a) v) a = v := by
  let t := patchWord s (g.physicalAt a) v
  have read (i : Nat) (hi : i < 8) :
      liveByte g t (address a i) = (v >>> (8 * i)).setWidth 8 := by
    unfold liveByte t
    rw [contiguous i hi]
    exact congrArg (fun o => Option.getD o 0) (patchWord_byte s _ v i hi)
  change mappedBytes (view g t) a 8 = v
  conv => lhs; arg 2; rw [← address_zero a]
  have nextAddr (i : Nat) : address a i + 1#64 = address a (i+1) := nextAddress _ _ _
  simp only [mappedBytes, view, nextAddr]
  rw [read 0 (by decide), read 1 (by decide), read 2 (by decide), read 3 (by decide),
    read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem wordCongr {g s t a} (agree : ∀ i < 8, liveByte g s (address a i) = liveByte g t (address a i)) :
    liveWord g s a = liveWord g t a :=
  Quic.DerIntGet.RISCV64.mappedAgreement _ agree

structure Stage (l : Load .linuxRV) (g : Invocation) (s : RAMMachine)
    (i : Nat) (f : Assignment) (link : Address) : Prop where
  pc : s.regs.get? .PC = some (address l.actualEntry i)
  regs : Resolved s f
  frame : Active g s
  lr : s.regs.get? .x1 = some link

theorem initialStage {l g} (h : Loaded l g) :
    Stage l g g.machine 0 (Quic.DerIntGet.RISCV64.entryRegs (calleeGuest l g g.machine))
      (Quic.DerIntGet.callReturn l) := by
  let s := calleeGuest l g g.machine
  refine ⟨by simpa only [address_zero] using h.pc, ?_, activeStart h, h.link⟩
  intro r
  have member : r.register ∈ [Register.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16] := by
    cases r <;> decide
  have present := h.registers _ member
  unfold Quic.DerIntGet.RISCV64.entryRegs
  change g.machine.regs.get? r.register = some (Eq.mp r.type.symm
    (((g.machine.regs.get? r.register).map (fun v => Eq.mp r.type v)).getD 0))
  generalize eq : g.machine.regs.get? r.register = val at present ⊢
  cases val with
  | none => contradiction
  | some v => cases r <;> rfl

theorem Stage.keep {l g m i f link} (h : Stage l g m i f link) (q : GPR) :
    m.regs.get? q.register = some (q.type.symm ▸ f q) := h.regs q

theorem GPR.writeEffect (q : GPR) (s : RAMMachine) (v : Address) :
    (wX_bits (r q.bits) v).run s = .ok () (put s q.register (q.type.symm ▸ v)) := by cases q <;> rfl

theorem GPR.writable (q : GPR) : ScratchRegister q.register ∨ q.register = .x1 ∨ q.register = .x2 := by
  cases q <;> simp [GPR.register, ScratchRegister]

theorem Active.advance {g : Invocation} {s : RAMMachine} (h : Active g s)
    (q : Register) (v : RegisterType q) (next : Address)
    (owns : ScratchRegister q ∨ q = .x1 ∨ q = .x2) : Active g (advance s q v next) :=
  (((h.update .nextPC next (by simp [ScratchRegister])).update q v owns).update .PC next
    (by simp [ScratchRegister]))

theorem Stage.advance {l g s i f link} (h : Stage l g s i f link) (q : GPR) (v : Address) :
    Stage l g (q.write s v (address l.actualEntry (i+4))) (i+4) (f.set q v) link := by
  refine ⟨read_put _ _ _, h.regs.write _ _ _, h.frame.advance _ _ _ (GPR.writable q), ?_⟩
  unfold GPR.write Quic.DerIntGet.RISCV64.advance
  rw [read_put_other _ .PC .x1 _ (by decide),
    read_put_other _ q.register .x1 _ (by cases q <;> decide),
    read_put_other _ .nextPC .x1 _ (by decide)]
  exact h.lr

theorem Stage.setPCs {l g s i f link} (h : Stage l g s i f link) (j : Nat) :
    Stage l g (Quic.DerIntGet.RISCV64.setPCs s (address l.actualEntry j)) j f link := by
  exact ⟨read_put _ _ _, h.regs.setPCs _,
    (h.frame.update .nextPC _ (by simp [ScratchRegister])).update .PC _ (by simp [ScratchRegister]),
    (read_put_other _ .PC .x1 _ (by decide)).trans ((read_put_other _ .nextPC .x1 _ (by decide)).trans h.lr)⟩

theorem operandRead {s f} (resolved : Resolved s f) (src : Option GPR) :
    (rX_bits (r (operandIndex src))).run s = .ok (rvOperand f src) s := by
  cases src with
  | none => rfl
  | some src => exact resolved.at src

theorem Stage.add {l g s i f link} (a : Stage l g s i f link) (h : Loaded l g)
    (dst : GPR) (src : Option GPR) (imm : BitVec 12)
    (site : i ∈ offsetsRISCV64)
    (enc : expandedAt i = some (4, .ITYPE (imm, r (operandIndex src), r dst.bits, .ADDI))) :
    let value := rvOperand f src + sign_extend (m := 64) imm
    let t := dst.write s value (address l.actualEntry (i+4))
    Executes [event l.actualEntry i] s t ∧ Stage l g t (i+4) (f.set dst value) link ∧ t.mem = s.mem :=
  ⟨stepAdd h a.frame.frame site enc a.pc (rvOperand f src) dst.type
    (by cases dst <;> decide) (fun pc => operandRead (a.regs.stage pc) src) (GPR.writeEffect dst),
    a.advance dst _, rfl⟩

theorem Stage.branch {l g s i f link dest imm test} (a : Stage l g s i f link) (h : Loaded l g)
    (lhs rhs : Option GPR)
    (enc : BranchAt i dest imm (operandIndex rhs) (operandIndex lhs) test) :
    let target := if branchTest test (rvOperand f lhs) (rvOperand f rhs) then dest else i+4
    let t := Quic.DerIntGet.RISCV64.setPCs s (address l.actualEntry target)
    Executes [event l.actualEntry i] s t ∧ Stage l g t target f link ∧ t.mem = s.mem := by
  dsimp only
  rw [show address l.actualEntry
       (if branchTest test (rvOperand f lhs) (rvOperand f rhs) then dest else i+4) =
       (if branchTest test (rvOperand f lhs) (rvOperand f rhs) then address l.actualEntry dest
        else address l.actualEntry (i+4)) from by split <;> rfl]
  have run := stepBranch h enc a.frame.frame a.pc _ _
    (fun pc => operandRead (a.regs.stage pc) lhs) (fun pc => operandRead (a.regs.stage pc) rhs)
  exact ⟨run, by split <;> exact a.setPCs _, rfl⟩

theorem Stage.load {l g s i f link} (a : Stage l g s i f link) (h : Loaded l g)
    (dst src : GPR) (imm : BitVec 12) (ptr : Address)
    (site : i ∈ offsetsRISCV64) (enc : expandedAt i = some (4, .LOAD (imm, r src.bits, r dst.bits, false, 8)))
    (ea : f src + sign_extend (m := 64) imm = ptr)
    (grant : ∀ u, CallFrame g u → MappedRead g u ptr 8) (aligned : ptr.toNat % 8 = 0) :
    let value := liveWord g s ptr
    let t := dst.write s value (address l.actualEntry (i+4))
    Executes [readAt l.actualEntry i ptr 8] s t ∧ Stage l g t (i+4) (f.set dst value) link ∧ t.mem = s.mem :=
  ⟨stepLoadWord h a.frame.frame site enc a.pc (f src) ptr ea (a.regs.at src) (fun pc => (a.regs.stage pc).at src)
    dst.type (by cases dst <;> decide) (GPR.writeEffect dst) grant aligned a.frame.x1 a.frame.x2,
    a.advance dst _, rfl⟩

theorem Stage.input {l g s i f link imm dst reg} (a : Stage l g s i f link) (h : Loaded l g)
    (site : InputAt i imm dst reg) (j : Nat) (hi : j < g.extents.input)
    (ea : f .x10 + sign_extend (m := 64) imm = address (key l g).input j) :
    let ptr := address (key l g).input j
    let v := (liveByte g g.machine ptr).zeroExtend 64
    let t := GPR.x6.write s v (address l.actualEntry (i+4))
    Executes [readAt l.actualEntry i ptr 1] s t ∧ Stage l g t (i+4) (f.set .x6 v) link ∧ t.mem = s.mem := by
  cases site <;> exact ⟨stepInput h hi (by constructor) rfl a.frame a.pc _ (a.regs .x10) ea,
    a.advance _ _, rfl⟩

theorem Stage.store {l g s i f link} (a : Stage l g s i f link) (h : Loaded l g)
    (src : BitVec 5) (dst : GPR) (imm : BitVec 12) (ptr value : Address)
    (site : i ∈ offsetsRISCV64) (enc : expandedAt i = some (4, .STORE (imm, r src, r dst.bits, 8)))
    (ea : f dst + sign_extend (m := 64) imm = ptr)
    (val : ∀ next, (rX_bits (r src)).run (put s .nextPC next) = .ok value (put s .nextPC next))
    (grant : ∀ u, CallFrame g u → OrdinaryWordWrite u ptr (g.physicalAt ptr))
    (aligned : ptr.toNat % 8 = 0)
    (contiguous : ∀ j < 8, g.physicalAt (address ptr j) = address (g.physicalAt ptr) j)
    (valid : (region ptr 8).Valid)
    (writable : ∀ j < 8, Writable (key l g) g.extents (address ptr j)) :
    let t := put (patchWord (put s .nextPC (address l.actualEntry (i+4))) (g.physicalAt ptr) value)
      .PC (address l.actualEntry (i+4))
    Executes [writeAt l.actualEntry i ptr 8] s t ∧ Stage l g t (i+4) f link ∧
      ByteFrame g (region ptr 8).Contains s t ∧ liveWord g t ptr = value := by
  dsimp only
  let next := address l.actualEntry (i+4)
  let staged := put s .nextPC next
  let patched := patchWord staged (g.physicalAt ptr) value
  have pre := a.frame.update .nextPC next (by simp [ScratchRegister])
  have outside (j : Nat) (hj : j < 8) : ¬ g.footprint (address (g.physicalAt ptr) j).toNat := by
    rw [← contiguous j hj]
    exact h.writableUnprotected _ (writable j hj)
  have patch := resident_patchWord g.footprint staged (g.physicalAt ptr) value outside
  have live : Active g patched :=
    ⟨pre.frame.transport (fun q hq _ _ => patch.1 q hq) patch.2 patch.retains pre.x1 pre.x2, pre.x1, pre.x2, pre.aux⟩
  have regs : Resolved (put patched .PC next) f := (a.regs.stage next).pc _ _
    (by intro r; cases r <;> decide)
  have linkSame : (put patched .PC next).regs.get? .x1 = some link :=
    (read_put_other _ .PC .x1 _ (by decide)).trans ((read_put_other _ .nextPC .x1 _ (by decide)).trans a.lr)
  exact ⟨stepStoreWord h a.frame.frame site enc a.pc _ _ _ ea (a.regs.at dst)
      (fun pc => (a.regs.stage pc).at dst) val grant aligned a.frame.x1 a.frame.x2,
    ⟨read_put _ _ _, regs, live.update .PC next (by simp [ScratchRegister]), linkSame⟩,
    physicalOutside h contiguous valid writable, patchWordRead contiguous⟩

end Quic.DerSigGet.RISCV64
