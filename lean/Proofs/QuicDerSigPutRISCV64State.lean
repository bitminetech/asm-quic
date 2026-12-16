import Proofs.RISCV64ResidentWord
import Proofs.QuicDerSigPutRISCV64Memory
import Proofs.QuicDerSigPutGeometry

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address address_add address_nat contains_address region)
open Quic.DerIntPut.RISCV64 (Guest r reg view liveByte advance byteStore wordStore)

def AuxFrame (s t : RAMMachine) : Prop :=
  { t with regs := s.regs, mem := s.mem } = s

theorem AuxFrame.trans {s t u : RAMMachine} (h : AuxFrame s t) (k : AuxFrame t u) :
    AuxFrame s u := by
  unfold AuxFrame at h k ⊢
  exact (congrArg (fun m : RAMMachine => {m with regs := s.regs, mem := s.mem}) k).trans h

structure Active (g : Guest) (t : RAMMachine) : Prop where
  frame : CallFrame g t
  x1 : (t.regs.get? .x1).isSome
  x2 : (t.regs.get? .x2).isSome
  aux : AuxFrame g.machine t

theorem activeStart {l g} (h : Loaded l g) : Active g g.machine := by
  obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp (h.registers .x2 (by simp))
  exact ⟨CallFrame.start g _ sp h.link hsp, by rw [h.link]; rfl, by rw [hsp]; rfl, by cases g.machine; rfl⟩

theorem Active.update {g : Guest} {t : RAMMachine} (h : Active g t)
    (q : Register) (val : RegisterType q) (owns : ScratchRegister q ∨ q = .x1 ∨ q = .x2) :
    Active g (put t q val) := by
  refine ⟨owns.elim (fun hs => h.frame.scratch q val hs h.x1 h.x2)
    (fun hs => h.frame.bookkeeping q val hs h.x1 h.x2), ?_, ?_, h.aux⟩
  · by_cases eq : q = .x1
    · subst q; rw [read_put]; rfl
    · rw [read_put_other _ _ _ _ (Ne.symm eq)]; exact h.x1
  · by_cases eq : q = .x2
    · subst q; rw [read_put]; rfl
    · rw [read_put_other _ _ _ _ (Ne.symm eq)]; exact h.x2

theorem Active.advance {g : Guest} {t : RAMMachine} (h : Active g t)
    (q : Register) (val : RegisterType q) (next : Address)
    (owns : ScratchRegister q ∨ q = .x1 ∨ q = .x2) :
    Active g (advance t q val next) :=
  (((h.update .nextPC next (by simp [ScratchRegister])).update q val owns).update .PC next
    (by simp [ScratchRegister]))

theorem Active.patch {g : Guest} {t u : RAMMachine} (h : Active g t)
    (f : ResidentFrame g.footprint t u) (aux : AuxFrame t u) :
    Active g u :=
  have x1 : (u.regs.get? .x1).isSome := by
    rw [← f.1 .x1 (by simp [ScratchRegister])]; exact h.x1
  have x2 : (u.regs.get? .x2).isSome := by
    rw [← f.1 .x2 (by simp [ScratchRegister])]; exact h.x2
  ⟨h.frame.transport (fun q hq _ _ => f.1 q hq) f.2 f.retains x1 x2, x1, x2, h.aux.trans aux⟩

theorem stackWordAligned {l g} (h : Loaded l g) (i : Nat) (inside : i < 6) :
    (address ((key l g).stackBase .linuxRV) (8 * i)).toNat % 8 = 0 := by
  rw [address_nat h.geometry.stackValid (show 8 * i < 48 by omega), stackBaseNat h.geometry]
  have a := h.stackAligned
  have b := h.geometry.stackNonWrapping
  change 48 ≤ (key l g).sp.toNat at b
  change ((key l g).sp.toNat - 48 + 8 * i) % 8 = 0
  omega

theorem stackBaseAligned {l g} (h : Loaded l g) : ((key l g).stackBase .linuxRV).toNat % 16 = 0 := by
  rw [stackBaseNat h.geometry]
  have a := h.stackAligned
  have b := h.geometry.stackNonWrapping
  change 48 ≤ (key l g).sp.toNat at b
  change ((key l g).sp.toNat - 48) % 16 = 0
  omega

theorem stackWordByte {l g} (h : Loaded l g) (i : Nat) (inside : i < 6) (j : Nat) (hj : j < 8) :
    ((key l g).stackWritable .linuxRV).Contains
      (address (address ((key l g).stackBase .linuxRV) (8 * i)) j) := by
  rw [address_add]
  exact contains_address h.geometry.stackValid (show 8 * i + j < 48 by omega)

theorem Active.stackWrite {l g t} (entry : Loaded l g) (h : Active g t)
    (i : Nat) (inside : i < 6) (v next : Address) :
    Active g (wordStore g t (address ((key l g).stackBase .linuxRV) (8 * i)) v next) := by
  let a := address ((key l g).stackBase .linuxRV) (8 * i)
  have pre := h.update .nextPC next (by simp [ScratchRegister])
  have separates (j : Nat) (hj : j < 8) : ¬ g.footprint (address (g.physicalAt a) j).toNat := by
    rw [← entry.physicalWord a (.inr ⟨i, inside, rfl⟩) j hj]
    exact entry.writableUnprotected _ (.inr (.inr (stackWordByte entry i inside j hj)))
  have pat := pre.patch (resident_patchWord _ _ (g.physicalAt a) v separates) rfl
  exact pat.update .PC next (by simp [ScratchRegister])

theorem Active.outputByte {l g t} (entry : Loaded l g) (h : Active g t) (i : Nat) (inside : i < 72)
    (v : BitVec 8) (next : Address) :
    Active g (byteStore g t (address (key l g).dst i) v next) := by
  let a := address (key l g).dst i
  have pre := h.update .nextPC next (by simp [ScratchRegister])
  have se := entry.writableUnprotected a (.inl (contains_address entry.geometry.valuesValid.2.1 inside))
  have pat := pre.patch (resident_patch _ _ (g.physicalAt a) v se) rfl
  exact pat.update .PC next (by simp [ScratchRegister])

theorem Active.lengthWrite {l g t} (entry : Loaded l g) (h : Active g t) (v next : Address) :
    Active g (wordStore g t (key l g).written v next) := by
  let a := (key l g).written
  have pre := h.update .nextPC next (by simp [ScratchRegister])
  have separates (j : Nat) (hj : j < 8) : ¬ g.footprint (address (g.physicalAt a) j).toNat := by
    rw [← entry.physicalWord a (.inl rfl) j hj]
    exact entry.writableUnprotected _ (.inr (.inl (contains_address entry.geometry.valuesValid.2.2 hj)))
  have pat := pre.patch (resident_patchWord _ _ (g.physicalAt a) v separates) rfl
  exact pat.update .PC next (by simp [ScratchRegister])

theorem liveOfFrame {g : Guest} {s t : RAMMachine}
    (h : ∀ i, g.footprint i → s.mem[i]? = t.mem[i]?) (a : Address)
    (inside : g.footprint (g.physicalAt a).toNat) :
    liveByte g t a = liveByte g s a := by
  unfold liveByte
  rw [← h _ inside]

theorem activeView {g t : Guest} (same : t = { g with machine := t.machine }) (m : RAMMachine) :
    view t m = view g m := by
  have eq := congrArg (fun t : Guest => view t m) same
  exact eq

theorem activeReg {m : RAMMachine} (q : Register) [Inhabited (RegisterType q)]
    (h : (m.regs.get? q).isSome) : m.regs.get? q = some (reg m q) := by
  unfold reg
  cases hq : m.regs.get? q <;> simp_all

end Quic.DerSigPut.RISCV64
