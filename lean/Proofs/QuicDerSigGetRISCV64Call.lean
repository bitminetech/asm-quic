import Expected.QuicDerSigGetRISCV64Baseline
import Proofs.QuicDerSigGetRISCV64Decode
import Proofs.QuicDerSigGetLinked

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

noncomputable section
namespace Quic.DerSigGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.DerIntGet (Access address address_add callReturn)
open Quic.DerIntGet.RISCV64 (r reg fetchedStep fetchDecode observed scalar)
open Quic.Put24.Contract (Load)

def callState (s : RAMMachine) (dest link : Address) : RAMMachine :=
  put (put (put s .nextPC dest) .x1 link) .PC dest

private theorem replaceNext (s : RAMMachine) (old target : Address) :
    put (put s .nextPC old) .nextPC target = put s .nextPC target := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro r
  by_cases h : Register.nextPC = r <;> simp [h, Std.ExtDHashMap.get?_insert]

private theorem advanceCallEffect (s : RAMMachine) (pc link : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some link)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (r 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + sign_extend (m := 64) offset)) .x1 link) := by
  have writeLink (m : RAMMachine) : (wX_bits (r 1) link).run m = .ok () (put m .x1 link) := rfl
  have next : (get_next_pc ()).run s = .ok link s := run_read s .nextPC link atNext
  simp only [execute_JAL, run_bind, run_pure, next, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, writeLink]

theorem callStep {l inner : Load .linuxRV} {g : Invocation} {s : RAMMachine} {site : Nat}
    (h : Loaded l g) (nested : Nested l inner site) (frame : CallFrame g s)
    (valid : site = 124 ∨ site = 160) (pc : s.regs.get? .PC = some (address l.actualEntry site)) :
    Executes [⟨address l.actualEntry site, none, none⟩] s (callState s inner.actualEntry (callReturn inner)) := by
  let base := l.actualEntry
  let imm : BitVec 21 := if site = 124 then -380 else -416
  let branch := instruction.JAL (imm, r 1)
  let resume := address base (site + 4)
  let staged := put s .nextPC resume
  have ret : callReturn inner = resume := by
    rw [callReturn, nested.2.2.2.2, address_add]
    rfl
  have target : inner.actualEntry = base - 256 := by
    rw [nested.2.2.2.1, actualIntegerDistance h.linked]
    rfl
  have arch (q : Register) (notScratch : ¬ScratchRegister q)
      (apart1 : q ≠ .x1) (apart2 : q ≠ .x2) : s.regs.get? q = g.machine.regs.get? q := by
    have same := (frame.1 q notScratch).symm
    rw [read_put_other _ _ _ _ apart2, read_put_other _ _ _ _ apart1] at same
    exact same
  have misa : s.regs.get? .misa = some 0x800000000014112d#64 :=
    (arch .misa (by simp [ScratchRegister]) (by decide) (by decide)).trans h.misa
  have supervisor : s.regs.get? .senvcfg = some 0#64 :=
    (arch .senvcfg (by simp [ScratchRegister]) (by decide) (by decide)).trans h.supervisor
  have config : s.regs.get? .menvcfg = some 0#64 :=
    (arch .menvcfg (by simp [ScratchRegister]) (by decide) (by decide)).trans h.machineConfig
  have mode : s.regs.get? .cur_privilege = some .User :=
    (arch .cur_privilege (by simp [ScratchRegister]) (by decide) (by decide)).trans h.mode
  have compressed := zca_enabled s misa
  have disabled := landing_pads_disabled s mode (user_landing_disabled s misa supervisor config)
  have siteMem : site ∈ offsetsRISCV64 := by rcases valid with rfl | rfl <;> decide
  have expected : expandedAt site = some (4, branch) := by rcases valid with rfl | rfl <;> rfl
  have siteAligned : Sail.BitVec.access (address base site) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have baseAligned := h.entryAligned
    rcases valid with rfl | rfl <;> simp [base, address, BitVec.toNat_add] <;> omega
  have jumpAligned : Sail.BitVec.access inner.actualEntry 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have baseAligned := h.entryAligned
    rw [target]
    simp [base, BitVec.toNat_sub]
    omega
  have jump : address base site + sign_extend (m := 64) imm = inner.actualEntry := by
    rw [target]
    rcases valid with rfl | rfl
    · change base + 124#64 + (-380 : Address) = base - 256
      bv_omega
    · change base + 160#64 + (-416 : Address) = base - 256
      bv_omega
  have fetched := fetch_decode (view g s) s (address base site) site siteMem pc siteAligned
    compressed disabled misa (h.wrapperFetch s frame site siteMem)
  rw [expected] at fetched
  have seen : (observed branch).run s = .ok ⟨address base site, none, none⟩ s := by
    have archPC : (get_arch_pc ()).run s = .ok (address base site) s := run_read s .PC _ pc
    simp only [branch, observed, run_bind, run_pure, archPC]
  have effect := advanceCallEffect staged (address base site) resume imm
    ((read_put_other s .nextPC .PC resume (by decide)).trans pc)
    (read_put _ _ _) (jump.symm ▸ jumpAligned) (zca_after_nextPC s resume misa)
  rw [jump, replaceNext] at effect
  let after := put (put s .nextPC inner.actualEntry) .x1 resume
  have next : after.regs.get? .nextPC = some inner.actualEntry :=
    (read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _)
  have effect' : (scalar branch).run (put s .nextPC (address base site + BitVec.ofNat 64 4)) =
      .ok (.Retire_Success ()) after := by
    change (scalar branch).run (put s .nextPC (address (address base site) 4)) = _
    rw [address_add]
    exact effect
  have retire := retire_decoded scalar 4 branch (address base site) inner.actualEntry pc effect' next
  have one : fetchedStep.run s = .ok (some ⟨address base site, none, none⟩)
      (callState s inner.actualEntry (callReturn inner)) := by
    rw [ret]
    simp only [fetchedStep, run_bind, fetched, seen, retire, ↓reduceIte, run_pure]
    rfl
  exact .next pc one (.stop _)

end Quic.DerSigGet.RISCV64
